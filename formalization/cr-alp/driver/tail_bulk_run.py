"""Compile one bounded wave on one already replayed upstream closure."""
import contextlib
import io
import json
import os
import re
import subprocess
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from tail_bulk_plan import DIGEST, canonical
from tail_bulk_render import render, select
from tail_bulk_verify import END, inventory, resume, verify_chunk
from tail_fifteen_mode_coverage_audit import AXIOMS, sha

if not __debug__:
    raise RuntimeError("assertions required")


def declarations(body, log, names):
    assert not re.search(r"\b(?:sorry|admit|sorryAx|axiom|native_decide)\b",body)
    assert re.findall(r"(?m)^#print axioms ([\w.]+)$",body) == names
    assert not re.search(r"(?mi)^.*(?:error:|sorryAx|uses .sorry.)",log)
    hits = re.findall(r"(?m)^'([\w.]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",log)
    assert [x[0] for x in hits] == names, hits
    result = {}
    for name, raw in hits:
        values = [v.strip() for v in raw.split(",") if v.strip()]
        assert set(values) <= AXIOMS and len(values) == len(set(values))
        result[name] = sorted(values)
    return result


def compile_chunk(key):
    temp = Path(os.environ["RUNNER_TEMP"])
    out = Path.cwd()/"cralp"
    s = int(key[1])
    path = temp/f"tail-plan{s}.json"
    plan = json.loads(path.read_bytes())
    assert canonical(plan) == path.read_bytes()
    batch = select(plan,key)
    rows = []
    for stage,j,name,names in inventory(batch):
        src = out/(name+".lean")
        obj = src.with_suffix(".olean")
        assert not src.exists() and not obj.exists()
        with contextlib.redirect_stdout(io.StringIO()):
            row = render(path,plan,key,stage,j,temp,out)
        assert row["module"] == name and sha(src) == row["source_sha256"]
        for dep,digest in row["dependencies"].items():
            assert sha(out/(dep+".lean")) == digest and (out/(dep+".olean")).is_file()
        body = src.read_text()
        assert re.findall(r"(?m)^#print axioms ([\w.]+)$",body) == names
        assert not re.search(r"\b(?:sorry|admit|sorryAx|axiom|native_decide)\b",body)
        log = subprocess.run(["/usr/bin/time","-f","WALL=%e RSS_KB=%M","timeout","30m",
                              "lake","env","lean","-R","cralp","-o",str(obj.relative_to(Path.cwd())),
                              str(src.relative_to(Path.cwd()))],stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT,text=True)
        print(name,log.stdout,sep="\n",flush=True)
        log.check_returncode()
        assert obj.is_file() and sha(src) == row["source_sha256"]
        row.update(names=names,axioms=declarations(body,log.stdout,names))
        rows.append(row)
    chunk = dict(id=key,modes=batch["modes"],plan_sha256=DIGEST[s],rows=rows,
                 marker="PASS_DR006A22_"+key+"_NO_ADMISSION")
    verify_chunk(plan,chunk)
    return chunk


def preflight(root, wave):
    assert re.fullmatch("[a-f0-9]{64}",wave["checkpoint_sha256"])
    assert sha(root/"bulk-checkpoints"/(wave["checkpoint_sha256"]+".json")) == wave["checkpoint_sha256"]
    checkpoint = json.loads((root/"bulk-checkpoints"/(wave["checkpoint_sha256"]+".json")).read_bytes())
    done, queue = resume(root,checkpoint)
    keys = wave["batches"]
    assert 1 <= len(keys) <= 8 and keys == queue[:len(keys)] and len(set(keys)) == len(keys)
    if not checkpoint["receipts"]:
        assert keys == ["S1-overlap-001"]
    assert type(wave["workers"]) is int and 1 <= wave["workers"] <= len(keys)
    assert wave["CR_ALP_admitted"] is False
    assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"  # retries require a new durable request
    failures = wave["confirmed_transient_failures"]
    assert type(wave["retries"]) is int and wave["retries"] == len(failures) <= 3
    seen = set()
    for index, digest in enumerate(failures):
        assert re.fullmatch("[a-f0-9]{64}",digest)
        file = root/"bulk-attempts"/(digest+".json")
        assert sha(file) == digest
        record = json.loads(file.read_bytes())
        assert record["checkpoint_sha256"] == wave["checkpoint_sha256"]
        assert record["batches"] == keys and record["retries"] == index
        assert record["conclusion"] == "failure" and record["confirmed_transient"] is True
        assert record["run_id"] not in seen and record["run_id"] > 0 and record["evidence"]
        seen.add(record["run_id"])
    return keys


if __name__ == "__main__":
    root, request = map(Path,sys.argv[1:])
    wave = json.loads(request.read_bytes())
    keys = preflight(root,wave)
    with ProcessPoolExecutor(max_workers=wave["workers"]) as pool:
        chunks = list(pool.map(compile_chunk,keys))
    for chunk in chunks:
        for row in chunk["rows"]:
            print("BULK_ROW",chunk["id"],json.dumps(row,sort_keys=True))
        print(chunk["marker"])
    report = dict(run_id=int(os.environ["GITHUB_RUN_ID"]),head_sha=os.environ["GITHUB_SHA"],
                  request_sha256=sha(request),checkpoint_sha256=wave["checkpoint_sha256"],
                  chunks=chunks,CR_ALP_admitted=False)
    dest = Path(os.environ["RUNNER_TEMP"])/"bulk-candidate.json"
    with dest.open("x") as stream:
        print(json.dumps(report,sort_keys=True,separators=(",",":")),file=stream)
    print("BULK_CANDIDATE_SHA256",sha(dest))
    print(END)
