#!/usr/bin/env python3
"""Audit the disjoint DR006-A2.2 tail plan against native pilot custody.

This checks coverage and receipt identities; it does not enclose pending modes.
"""
import argparse
import hashlib
import json
from pathlib import Path

AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
RECORDS = {
    "off_bank": {
        "prefix": ("DR006A22-weighted-prefix-run-47458297167", 47458297167, "PASS_OFF_BANK_WEIGHTED_PREFIX_TERM"),
        "gram": ("DR006A22-gram-run-47461027179", 47461027179, "PASS_OFF_BANK_ONE_MODE_GRAM"),
    },
    "overlap": {
        "prefix": ("DR006A22-overlap-weighted-prefix-run-47541968361", 47541968361, "PASS_OVERLAP_WEIGHTED_PREFIX_TERM"),
        "gram": ("DR006A22-overlap-gram-run-47541968361", 47541968361, "PASS_OVERLAP_ONE_MODE_GRAM"),
    },
}
OBLIGATIONS = ["inverse_weight", "response_row", "trial_residual"]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def audit(plan, root):
    s = int(plan["sector"])
    assert s in (1, 2)
    n = plan["low_count"]
    assert n == (43 if s == 1 else 42)
    tail = list(range(2*n+s, 2049, 2))
    overlap = [j for j in tail if j <= 850]
    off_bank = [j for j in tail if j > 850]
    pilot = {"overlap": overlap[0], "off_bank": off_bank[0]}
    assert plan["status"] == "PLAN_ONLY" and plan["CR_ALP_admitted"] is False
    assert plan["limit_exclusive"] == 2049 and plan["chunk_size"] == 16
    assert plan["tail_count"] == len(tail)
    assert plan["overlap_count"] == len(overlap)
    assert plan["off_bank_count"] == len(off_bank) == 599
    assert plan["pilot_modes"] == pilot
    assert plan["response_coefficients_required"] == len(tail)*n
    assert plan["residual_coefficients_required"] == len(tail)
    assert plan["inverse_weights_required"] == len(tail)
    all_batches = plan["pilot_batches"] + plan["batches"]
    assert len(plan["pilot_batches"]) == 2
    assert len(plan["batches"]) == 62
    all_modes = [j for b in all_batches for j in b["modes"]]
    assert len(all_modes) == len(set(all_modes)) == len(tail)
    assert sorted(all_modes) == tail
    for batch in all_batches:
        assert batch["kind"] in pilot
        assert batch["obligations"] == OBLIGATIONS
        assert 1 <= len(batch["modes"]) <= 16
        assert all((j in overlap if batch["kind"] == "overlap" else j in off_bank) for j in batch["modes"])
    assert {b["kind"]: b["modes"] for b in plan["pilot_batches"]} == {k: [j] for k, j in pilot.items()}
    assert plan["remaining_count"] == len(tail)-2

    hashes = {}
    declarations = []
    for kind, freq in pilot.items():
        for attachment, (folder, run, status) in RECORDS[kind].items():
            path = root / folder / "receipts.json"
            record = json.loads(path.read_text())
            hashes[f"{kind}_{attachment}"] = sha(path)
            assert record["run_id"] == run and record["conclusion"] == "success"
            assert record["CR_ALP_admitted"] is False
            receipts = [r for r in record["receipts"] if int(r["sector"]) == s]
            suffixes = ["Sound"] if attachment == "prefix" else ["Vector", "Sound"]
            stem = f"S{s}Tail{'Overlap' if kind == 'overlap' else ''}"
            stem += "WeightedPrefix" if attachment == "prefix" else "Gram"
            assert [r["name"] for r in receipts] == [f"CRALP.Driver.{stem}{freq}{x}" for x in suffixes]
            for receipt in receipts:
                assert receipt["status"] == status
                assert receipt["frequency"] == freq
                assert receipt["input_sha256"] == plan["input_sha256"]
                assert receipt["CR_ALP_admitted"] is False
                assert set(receipt["axioms"]) <= AXIOMS
                declarations.append(receipt["name"])
    assert len(declarations) == 6
    return {
        "status": "PASS_PILOT_RECEIPT_COVERAGE_ONLY",
        "sector": s,
        "input_sha256": plan["input_sha256"],
        "tail_modes": len(tail),
        "verified_pilot_modes": 2,
        "pending_modes": len(tail)-2,
        "pilot_declarations": declarations,
        "receipt_sha256": hashes,
        "CR_ALP_admitted": False,
    }


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("sector1_plan", type=Path)
    ap.add_argument("sector2_plan", type=Path)
    ap.add_argument("custody_root", type=Path)
    args = ap.parse_args()
    for s, path in enumerate((args.sector1_plan, args.sector2_plan), 1):
        result = audit(json.loads(path.read_text()), args.custody_root)
        assert result["sector"] == s
        print(json.dumps(result, sort_keys=True))
    print("PASS_DR006A22_PILOT_COVERAGE_NO_ADMISSION")
