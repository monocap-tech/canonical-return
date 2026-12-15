"""Replay an append-only series of externally checked native receipts."""
import json
import re
import sys
from pathlib import Path

from tail_boundary_audit import verify as boundary
from tail_bulk_plan import DIGEST, frozen_plan, pending
from tail_bulk_render import program, select
from tail_fifteen_mode_coverage_audit import AXIOMS, LOW, TYPED, TRIAL, STAGES, sha

if not __debug__:
    raise RuntimeError("assertions required")

OFF_SUFFIX = dict(freq=("Check", "Boxes", "Entries"), low=("Ok", "Sound"),
                  corr=("Check", "Bank", "Contract", "Sound"),
                  q=("Length", "Check", "Bank", "Contract", "AbsSound", "KapSound",
                     "CSound", "Link", "Sound"))
EDGES = dict(weight=[], freq=["Trial"], low=["Typed", "LowPhysical"],
             corr=["Typed", "LowPhysical", "low"], pole=["low"],
             response=["Typed", "LowPhysical", "Trial", "low", "pole", "corr"],
             q=["Typed", "LowPhysical", "Trial", "low"],
             residual=["Trial", "low", "pole", "response", "q"],
             prefix=["weight", "residual"], gram=["weight", "response"])
OFF_EDGES = dict(low=["LowPhysical", "freq"], corr=EDGES["corr"]+["freq"],
                 pole=["freq"], q=EDGES["q"]+["freq"])
END = "PASS_DR006A22_BULK_WAVE_NO_ADMISSION"


def inventory(batch):
    sector, region, num = batch["id"].split("-")
    off = region == "off_bank"
    weight = sector+"TailBatch"+("OffBank" if off else "Overlap")+num
    yield "weight", None, weight, [f"CRALP.Driver.{weight}Weight{j}{x}"
                                   for j in batch["modes"] for x in ("Ok","Sound")]
    for stage in (["freq"] if off else []) + list(STAGES):
        stem = "Freq" if stage == "freq" else STAGES[stage][4]
        suffix = OFF_SUFFIX[stage] if off and stage in OFF_SUFFIX else STAGES[stage][5]
        for j in batch["modes"]:
            name = sector+("Tail" if off else "TailOverlap")+stem+str(j)
            yield stage, j, name, ["CRALP.Driver."+name+x for x in suffix]


def verify_chunk(plan, chunk):
    batch = select(plan, chunk["id"])
    s = plan["sector"]
    assert chunk["plan_sha256"] == DIGEST[int(s)] and chunk["modes"] == batch["modes"]
    assert chunk["marker"] == "PASS_DR006A22_"+batch["id"]+"_NO_ADMISSION"
    seen = {}
    values = {"S"+s+k:v[s] for k,v in (("Typed",TYPED),("Trial",TRIAL),("LowPhysical",LOW))}
    for (stage,j,name,names), row in zip(inventory(batch), chunk["rows"], strict=True):
        assert (row["stage"],row["frequency"],row["module"]) == (stage,j,name)
        assert row["input_sha256"] == plan["input_sha256"]
        for key,value in program(batch,stage,j)[1].items():
            assert row[key] == value
        assert row["names"] == names and set(row["axioms"]) == set(names)
        for decl, axioms in row["axioms"].items():
            assert axioms == sorted(set(axioms)) and set(axioms) <= AXIOMS
            if stage == "weight" and decl.endswith("Ok"):
                assert not axioms
        edges = EDGES[stage]
        if batch["kind"] == "off_bank":
            edges = OFF_EDGES.get(stage,edges)
        deps = ["S"+s+d if d[0].isupper() else seen[d,None if d=="weight" else j] for d in edges]
        assert row["dependencies"] == {d:values[d] for d in deps}
        digest = row["source_sha256"]
        assert re.fullmatch("[a-f0-9]{64}",digest) and digest not in values.values()
        assert name not in values
        values[name] = digest
        seen[stage,j] = name


def checked(path, digest):
    assert sha(path) == digest
    return json.loads(path.read_bytes())


def resume(root, checkpoint):
    # The initial audit and subsequent native job attestations are saved only
    # after independent inspection of GitHub logs and exact receipt readback.
    base = checked(root/"DR006A22-boundary-run-49650591110"/"receipts.json",
                   checkpoint["boundary_sha256"])
    sectors = boundary(root,base)
    audit = checked(root/"DR006A22-eighteen-mode-coverage"/"receipts.json",
                    checkpoint["audit_sha256"])
    assert audit["conclusion"] == "success" and audit["CR_ALP_admitted"] is False
    assert audit["terminal_marker"] == "PASS_DR006A22_EIGHTEEN_MODE_COVERAGE_NO_ADMISSION"
    assert audit["sectors"] == sectors and audit["boundary_sha256"] == checkpoint["boundary_sha256"]
    plans = {s:frozen_plan(s,root) for s in (1,2)}
    done = {r["sector"]:list(r["verified_frequencies"]) for r in sectors}
    runs = set()
    for entry in checkpoint["receipts"]:
        run = entry["run_id"]
        assert type(run) is int and run > 0 and run not in runs
        runs.add(run)
        record = checked(root/f"DR006A22-bulk-run-{run}"/"receipts.json",entry["sha256"])
        assert record["run_id"] == run and record["conclusion"] == "success"
        assert record["terminal_marker"] == END and record["CR_ALP_admitted"] is False
        assert record["independently_verified"] is True and record["job_id"] > 0
        assert 1 <= len(record["chunks"]) <= 8
        for chunk in record["chunks"]:
            s = int(chunk["id"][1])
            assert chunk["id"] in [b["id"] for b in pending(plans[s],done[s])]
            verify_chunk(plans[s],chunk)
            done[s].extend(chunk["modes"])
    queue = []
    for s,plan in plans.items():
        remaining = pending(plan,done[s])
        if not remaining:
            assert len(done[s]) == 980+s and set(done[s]) == set(range(88-s,2049,2))
        queue.extend(remaining)
    queue.sort(key=lambda b:(b["kind"]!="overlap",b["id"][-3:],b["id"][1]))
    return done, [b["id"] for b in queue]


if __name__ == "__main__":
    root, checkpoint = map(Path,sys.argv[1:])
    done, queue = resume(root,json.loads(checkpoint.read_bytes()))
    print(json.dumps(dict(checkpoint_sha256=sha(checkpoint),verified=done,pending=queue,
                          CR_ALP_admitted=False),sort_keys=True))
    if not queue:
        print("PASS_DR006A22_EXACT_PLAN_EQUALITY_NO_ADMISSION")
