#!/usr/bin/env python3
"""Audit the third DR006-A2.2 tail mode against permanent native receipts.

The frozen 16-mode plan remains unchanged. This checks custody and coverage,
not the coefficients of any pending mode.
"""
import argparse
import hashlib
import json
from pathlib import Path

from tail_coverage_audit import AXIOMS, audit as pilot_audit

STAGES = {
    "low": ("DR006A22-next-overlap-low-run-47575147956", 47575147956,
        "PASS_DR006A22_NEXT_BANK_TAIL_LOW_NO_ADMISSION", "PASS_NEXT_BANK_TAIL_OVERLAP_LOW",
        ("Boxes", "Entries", "Ok", "Sound")),
    "corr": ("DR006A22-next-overlap-corr-run-47596141929", 47596141929,
        "PASS_DR006A22_NEXT_BANK_TAIL_CORRECTION_NO_ADMISSION", "PASS_NEXT_BANK_TAIL_OVERLAP_CORRECTION",
        ("Perm", "Diagonal", "Check", "Bank", "Contract", "AbsSound", "Sound")),
    "pole": ("DR006A22-next-overlap-pole-run-47606251941", 47606251941,
        "PASS_DR006A22_NEXT_BANK_TAIL_POLE_NO_ADMISSION", "PASS_NEXT_BANK_TAIL_OVERLAP_POLE",
        ("CmOk", "CmSound", "ResponseSound")),
    "response": ("DR006A22-next-overlap-response-run-47618617679", 47618617679,
        "PASS_DR006A22_NEXT_BANK_TAIL_RESPONSE_NO_ADMISSION", "PASS_NEXT_BANK_TAIL_OVERLAP_RESPONSE",
        ("Qcol", "Tail", "BmPos", "PvSound", "CorrSound", "Sound")),
    "q": ("DR006A22-next-overlap-q-run-47656897280", 47656897280,
        "PASS_DR006A22_NEXT_BANK_TAIL_Q_NO_ADMISSION", "PASS_NEXT_BANK_TAIL_OVERLAP_Q_SCALAR",
        ("Length", "Perm", "Diagonal", "Check", "Bank", "Contract", "AbsSound", "KapSound", "CSound", "Link", "Sound")),
    "residual": ("DR006A22-next-overlap-residual-run-47672700879", 47672700879,
        "PASS_DR006A22_NEXT_BANK_TAIL_RESIDUALS_NO_ADMISSION", "PASS_NEXT_BANK_TAIL_OVERLAP_TRIAL_RESIDUAL",
        ("XfpSound", "Sound")),
    "prefix": ("DR006A22-next-overlap-weighted-prefix-run-47685563133", 47685563133,
        "PASS_DR006A22_NEXT_OVERLAP_WEIGHTED_PREFIX_NO_ADMISSION", "PASS_NEXT_OVERLAP_WEIGHTED_PREFIX_TERM",
        ("Sound",)),
    "gram": ("DR006A22-next-overlap-gram-run-47688395598", 47688395598,
        "PASS_DR006A22_NEXT_OVERLAP_GRAM_PILOT_NO_ADMISSION", "PASS_NEXT_OVERLAP_ONE_MODE_GRAM",
        ("Vector", "Sound")),
}
STEMS = {"low": "Low", "corr": "Corr", "pole": "Pole", "response": "Response",
         "q": "Q", "residual": "Residual", "prefix": "WeightedPrefix", "gram": "Gram"}
DEPENDENCIES = {
    "corr": {"overlaplow_sha256": "low"},
    "pole": {"overlaplow_sha256": "low"},
    "response": {"tailoverlaplow_sha256": "low", "tailoverlappole_sha256": "pole",
                 "tailoverlapcorr_sha256": "corr"},
    "q": {"overlaplow_sha256": "low"},
    "residual": {"tailoverlaplow_sha256": "low", "tailoverlappole_sha256": "pole",
                 "tailoverlapresponse_sha256": "response", "tailoverlapq_sha256": "q"},
    "prefix": {"residual_sha256": "residual"},
    "gram": {"response_sha256": "response"},
}
BATCH = ("DR006A22-weight-batches-run-47565142751", 47565142751)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def audit(plan, root):
    base = pilot_audit(plan, root)
    s = base["sector"]
    n = plan["low_count"]
    j = 2*n+s+2
    assert j == (89 if s == 1 else 88)
    assert j in plan["batches"][0]["modes"]
    assert plan["batches"][0]["kind"] == "overlap"
    assert j not in {plan["pilot_modes"]["overlap"], plan["pilot_modes"]["off_bank"]}
    assert base["verified_pilot_modes"] == 2
    records, hashes, sources, names = {}, {}, {}, []
    for stage, (folder, run, marker, status, suffixes) in STAGES.items():
        path = root / folder / "receipts.json"
        record = json.loads(path.read_text())
        assert record["run_id"] == run and record["conclusion"] == "success"
        assert record["terminal_marker"] == marker and record["CR_ALP_admitted"] is False
        assert record["frequencies"] == [89, 88]
        rows = [r for r in record["receipts"] if int(r["sector"]) == s]
        expected = [f"CRALP.Driver.S{s}TailOverlap{STEMS[stage]}{j}{suffix}" for suffix in suffixes]
        assert [r["name"] for r in rows] == expected
        assert len(rows) == len(suffixes)
        assert len({r["source_sha256"] for r in rows}) == 1
        sources[stage] = rows[0]["source_sha256"]
        for row in rows:
            assert row["status"] == status and row["frequency"] == j
            assert row["input_sha256"] == plan["input_sha256"]
            assert row["CR_ALP_admitted"] is False and set(row["axioms"]) <= AXIOMS
            names.append(row["name"])
        records[stage] = rows
        hashes[stage] = sha(path)
    for stage, deps in DEPENDENCIES.items():
        for key, earlier in deps.items():
            assert records[stage][0][key] == sources[earlier], (stage, key)
    assert records["low"][0]["low_pairs"] == n
    assert records["corr"][0]["correction_coefficients"] == n
    assert records["response"][0]["response_coefficients"] == n
    assert records["q"][0]["q_correction_coefficients"] == 1
    assert records["residual"][0]["residual_coefficients"] == 1
    assert records["prefix"][0]["weighted_prefix_terms"] == 1
    assert records["gram"][0]["gram_modes"] == 1
    batch_path = root / BATCH[0] / "receipts.json"
    batch = json.loads(batch_path.read_text())
    assert batch["run_id"] == BATCH[1] and batch["conclusion"] == "success"
    assert batch["CR_ALP_admitted"] is False
    overlap = [b for b in batch["batches"] if b["sector"] == s and b["kind"] == "overlap"]
    assert len(overlap) == 1 and j in overlap[0]["modes"]
    weight_source = overlap[0]["source_sha256"]
    assert records["prefix"][0]["weight_sha256"] == weight_source
    assert records["gram"][0]["weight_sha256"] == weight_source
    for suffix in ("Ok", "Sound"):
        name = f"CRALP.Driver.S{s}TailBatchOverlap000Weight{j}{suffix}"
        assert name in overlap[0]["names"]
        assert set(overlap[0]["axioms"][name]) <= AXIOMS
    hashes["weight_batch"] = sha(batch_path)
    assert len(names) == 36
    assert len(set(names + base["pilot_declarations"])) == len(names)+6
    return {
        "status": "PASS_THREE_MODE_RECEIPT_COVERAGE_ONLY",
        "sector": s, "input_sha256": plan["input_sha256"],
        "tail_modes": base["tail_modes"],
        "verified_modes": 3, "pending_modes": base["tail_modes"]-3,
        "verified_frequencies": [plan["pilot_modes"]["overlap"],
                                 plan["pilot_modes"]["off_bank"], j],
        "second_overlap_declarations": names,
        "receipt_sha256": hashes, "CR_ALP_admitted": False,
    }


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("sector1_plan", type=Path)
    ap.add_argument("sector2_plan", type=Path)
    ap.add_argument("custody_root", type=Path)
    a = ap.parse_args()
    for sector, path in enumerate((a.sector1_plan, a.sector2_plan), 1):
        result = audit(json.loads(path.read_text()), a.custody_root)
        assert result["sector"] == sector
        print(json.dumps(result, sort_keys=True))
    print("PASS_DR006A22_THREE_MODE_COVERAGE_NO_ADMISSION")
