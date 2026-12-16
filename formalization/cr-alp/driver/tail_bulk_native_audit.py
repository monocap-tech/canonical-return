"""Reconstruct a candidate from external GitHub job output. Never grant coverage.

Arguments: custody root, request, full job log, run ID, commit SHA, new output.
Require independent successful job and artifact checks before permanent custody.
"""
import hashlib
import json
import re
import sys
from pathlib import Path

from tail_bulk_verify import DIGEST, END, checked, frozen_plan, resume, select, sha, verify_chunk

if not __debug__:
    raise RuntimeError("assertions required")


def reconstruct(root, request, log, run, head):
    assert run > 0 and re.fullmatch("[0-9a-f]{40}", head)
    wave = json.loads(request.read_bytes())
    digest = wave["checkpoint_sha256"]
    assert re.fullmatch("[0-9a-f]{64}", digest)
    checkpoint = checked(root/"bulk-checkpoints"/(digest+".json"), digest)
    _, queue = resume(root, checkpoint)
    keys = wave["batches"]
    assert 1 <= wave["workers"] <= len(keys) <= 8 and keys == queue[:len(keys)]
    assert wave["CR_ALP_admitted"] is False
    assert checkpoint["receipts"] or keys == ["S1-overlap-001"]
    assert run not in [item["run_id"] for item in checkpoint["receipts"]]
    lines = [re.sub(r"^\d{4}-\d\d-\d\dT[\d:.]+Z ", "", line)
             for line in log.splitlines()]
    start = "PASS_DR006A22_FIFTEEN_MODE_COVERAGE_NO_ADMISSION"
    assert lines.count(start) == lines.count(END) == 1
    body = lines[lines.index(start)+1:lines.index(END)]
    assert not any(re.search(r"##\[error\]|error:|\b(?:sorryAx|sorry|admit)\b", x)
                   for x in body if "\x1b" not in x)
    native, modules, times = {}, [], []
    stream = []
    for line in body:
        if line.startswith(("BULK_ROW ", "PASS_DR006A22_", "BULK_CANDIDATE_SHA256 ")):
            stream.append(line)
        if re.fullmatch(r"S[12]Tail\w+", line):
            modules.append(line)
        if re.fullmatch(r"WALL=[0-9.]+ RSS_KB=[1-9]\d*", line):
            times.append(line)
        if line.startswith("'CRALP.Driver."):
            match = re.fullmatch(r"'([\w.]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line)
            assert match and match[1] not in native, line
            native[match[1]] = sorted(v.strip() for v in (match[2] or "").split(",") if v.strip())
    chunks, expected, sources, names = [], {}, set(), []
    it = iter(stream)
    for key in keys:
        sector = int(key[1])
        plan = frozen_plan(sector, root)
        batch = select(plan, key)
        rows = []
        marker = "PASS_DR006A22_"+key+"_NO_ADMISSION"
        for line in it:
            if line == marker:
                break
            prefix = "BULK_ROW "+key+" "
            assert line.startswith(prefix)
            row = json.loads(line[len(prefix):])
            assert line == prefix+json.dumps(row, sort_keys=True)
            assert row["source_sha256"] not in sources
            sources.add(row["source_sha256"])
            names.append(row["module"])
            assert not expected.keys() & row["axioms"].keys()
            expected.update(row["axioms"])
            rows.append(row)
        else:
            raise ValueError("missing chunk marker")
        chunk = dict(id=key, modes=batch["modes"], plan_sha256=DIGEST[sector],
                     rows=rows, marker=marker)
        verify_chunk(plan, chunk)
        chunks.append(chunk)
    assert native == expected and sorted(names) == sorted(modules)
    assert len(times) == len(set(names)) == len(names)
    report = dict(run_id=run, head_sha=head, request_sha256=sha(request),
                  checkpoint_sha256=digest, chunks=chunks, CR_ALP_admitted=False)
    data = (json.dumps(report, sort_keys=True, separators=(",", ":"))+"\n").encode()
    checksum = hashlib.sha256(data).hexdigest()
    assert list(it) == ["BULK_CANDIDATE_SHA256 "+checksum]
    # GNU time writes stderr. GitHub may deliver it amid buffered stdout rows.
    first = lines.index(start) + 1
    stop = next((i for i in range(lines.index(END)+1, len(lines))
                 if lines[i].startswith("##[group]")), len(lines))
    pos, = [i for i in range(first, stop) if lines[i].startswith("WAVE_WALL=")]
    assert any(x.startswith("BULK_ROW ") for x in lines[first:pos])
    measurement = lines[pos]
    assert re.fullmatch(r"WAVE_WALL=[0-9]+(?:\.[0-9]+)? MAX_RSS_KB=[1-9]\d*", measurement)
    return data, dict(candidate_sha256=checksum, sources=len(names),
                      declarations=len(expected), measurement=measurement)


if __name__ == "__main__":
    root, request, log, run, head, output = sys.argv[1:]
    data, summary = reconstruct(Path(root), Path(request), Path(log).read_text(),
                                int(run), head)
    with Path(output).open("xb") as dest:
        dest.write(data)
    print(json.dumps(summary, sort_keys=True))
