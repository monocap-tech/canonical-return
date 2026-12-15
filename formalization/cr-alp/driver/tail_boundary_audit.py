"""Independent receipt audit for the last six frequencies of overlap batch 000."""
import json
import re
import sys
from pathlib import Path

from tail_bulk_plan import frozen_plan, pending
from tail_fifteen_mode_coverage_audit import (
    AXIOMS, DEPENDENCIES, LOW, PINS, STAGES, TRIAL, TYPED, WEIGHT_PATH, audit, sha,
)

if not __debug__:
    raise RuntimeError("assertions required")

BASE = "DR006A22-fifteen-mode-coverage-run-49650307749"
BASE_HASH = "f84150a7e54eeba8c759d74cb507a0d5a2623d0148d9d23fbf1ccb94b7537ea8"
GRAM_HASH = "7d59f93601a16a1cc16ebc7b69ebd0c4de79a770817f4e44aa00bca13cca6bfc"
MARKERS = ["PASS_DR006A22_BOUNDARY_WEIGHT_REPLAY_NO_ADMISSION"] + [
    spec[2].replace("BATCH3", "BOUNDARY") for spec in STAGES.values()]
COUNTS = dict(low="low_pairs", corr="correction_coefficients",
              response="response_coefficients", q="q_correction_coefficients",
              residual="residual_coefficients", prefix="weighted_prefix_terms",
              gram="gram_modes")


def verify(root, record):
    prior = root / BASE / "receipts.json"
    assert sha(prior) == BASE_HASH
    assert sha(root / STAGES["gram"][0] / "receipts.json") == GRAM_HASH
    assert record["head_sha"] == "a31a796fb50067a343d8a133a60ce9b57891a7d8"
    assert record["workflow_blob"] == "95b127a04958e99fa58a322b061fcd4fda2b49e8"
    assert record["selector_blob"] == "eda9145e92feef41f0fcce9b5fdffb6a11f8c9a1"
    assert (record["run_id"], record["job_id"]) == (49650591110, 152921980742)
    assert record["conclusion"] == "success" and record["CR_ALP_admitted"] is False
    assert record["terminal_markers"] == MARKERS
    weights = json.loads((root / WEIGHT_PATH / "receipts.json").read_bytes())
    assert record["weights"] == [x for x in weights["batches"] if x["kind"] == "overlap"]
    rows = record["receipts"]
    assert len(rows) == len({r["name"] for r in rows}) == 216
    by_name = {r["name"]: r for r in rows}
    results, sources = [], set()
    for s in ("1", "2"):
        plan = frozen_plan(int(s), root)
        base = audit(plan, root)
        assert base == json.loads(prior.read_bytes())["sectors"][int(s)-1]
        weight, = [x for x in record["weights"] if x["sector"] == int(s)]
        assert weight["modes"] == plan["batches"][0]["modes"]
        modes = weight["modes"][13:]
        assert modes == ([115, 117, 119] if s == "1" else [114, 116, 118])
        for j in modes:
            hashes = {}
            for stage, (_, _, _, status, stem, suffixes) in STAGES.items():
                for suffix in suffixes:
                    name = f"CRALP.Driver.S{s}TailOverlap{stem}{j}{suffix}"
                    r = by_name.pop(name)
                    assert (str(r["sector"]), r["frequency"]) == (s, j)
                    assert r["status"] == status.replace("BATCH3", "BOUNDARY")
                    assert r["input_sha256"] == plan["input_sha256"]
                    assert r["generator_sha256"] == PINS[stage][2]
                    assert r["CR_ALP_admitted"] is False
                    assert r["axioms"] == sorted(set(r["axioms"])) and set(r["axioms"]) <= AXIOMS
                    digest = r["source_sha256"]
                    assert re.fullmatch("[0-9a-f]{64}", digest)
                    assert hashes.setdefault(stage, digest) == digest
                    if stage in ("low", "corr", "response", "q"):
                        assert r["typed_sha256"] == TYPED[s] and r["lowphysical_sha256"] == LOW[s]
                    if stage in ("response", "q", "residual"):
                        assert r["trial_sha256"] == TRIAL[s]
                    if stage in ("prefix", "gram"):
                        assert r["weight_sha256"] == weight["source_sha256"]
                    for key, dep in DEPENDENCIES.get(stage, {}).items():
                        assert r[key] == hashes[dep]
                    if stage in COUNTS:
                        count = plan["low_count"] if stage in ("low", "corr", "response") else 1
                        assert r[COUNTS[stage]] == count
            sources.update(hashes.values())
        done = base["verified_frequencies"] + modes
        todo = pending(plan, done)
        assert len(done) == 18 and len(todo) == len(plan["batches"])-1
        results.append(dict(sector=int(s), verified_modes=18, verified_frequencies=done,
                            tail_modes=plan["tail_count"], pending_modes=plan["tail_count"]-18,
                            input_sha256=plan["input_sha256"], CR_ALP_admitted=False))
    assert not by_name and len(sources) == 48
    return results


if __name__ == "__main__":
    root, receipt = map(Path, sys.argv[1:])
    sectors = verify(root, json.loads(receipt.read_bytes()))
    print(json.dumps(dict(sectors=sectors, boundary_sha256=sha(receipt),
                          baseline_sha256=BASE_HASH, CR_ALP_admitted=False), sort_keys=True))
    print("PASS_DR006A22_EIGHTEEN_MODE_COVERAGE_NO_ADMISSION")
