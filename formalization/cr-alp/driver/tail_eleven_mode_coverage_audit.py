#!/usr/bin/env python3
"""Audit eleven complete DR006-A2.2 tail modes per sector from permanent receipts."""
import argparse
import hashlib
import json
from pathlib import Path

from tail_seven_mode_coverage_audit import AXIOMS, audit as seven_mode_audit

STAGES = {
    "low": ("DR006A22-batch2-overlap-low-run-47977473000", 47977473000,
            "PASS_DR006A22_BATCH2_OVERLAP_LOW_NO_ADMISSION", "PASS_BATCH2_OVERLAP_LOW",
            "Low", ("Boxes", "Entries", "Ok", "Sound")),
    "corr": ("DR006A22-batch2-overlap-corr-run-47986076364", 47986076364,
             "PASS_DR006A22_BATCH2_OVERLAP_CORRECTION_NO_ADMISSION", "PASS_BATCH2_OVERLAP_CORRECTION",
             "Corr", ("Perm", "Diagonal", "Check", "Bank", "Contract", "AbsSound", "Sound")),
    "pole": ("DR006A22-batch2-overlap-pole-run-47986687522", 47986687522,
             "PASS_DR006A22_BATCH2_OVERLAP_POLE_NO_ADMISSION", "PASS_BATCH2_OVERLAP_POLE",
             "Pole", ("CmOk", "CmSound", "ResponseSound")),
    "response": ("DR006A22-batch2-overlap-response-run-48012825453", 48012825453,
                 "PASS_DR006A22_BATCH2_OVERLAP_RESPONSE_NO_ADMISSION", "PASS_BATCH2_OVERLAP_RESPONSE",
                 "Response", ("Qcol", "Tail", "BmPos", "PvSound", "CorrSound", "Sound")),
    "q": ("DR006A22-batch2-overlap-q-run-48185225572", 48185225572,
          "PASS_DR006A22_BATCH2_OVERLAP_Q_NO_ADMISSION", "PASS_BATCH2_OVERLAP_Q_SCALAR",
          "Q", ("Length", "Perm", "Diagonal", "Check", "Bank", "Contract", "AbsSound",
                "KapSound", "CSound", "Link", "Sound")),
    "residual": ("DR006A22-batch2-overlap-residual-run-48203271810", 48203271810,
                 "PASS_DR006A22_BATCH2_OVERLAP_RESIDUALS_NO_ADMISSION",
                 "PASS_BATCH2_OVERLAP_TRIAL_RESIDUAL", "Residual", ("XfpSound", "Sound")),
    "prefix": ("DR006A22-batch2-overlap-weighted-prefix-run-48214531611", 48214531611,
               "PASS_DR006A22_BATCH2_OVERLAP_WEIGHTED_PREFIX_NO_ADMISSION",
               "PASS_BATCH2_OVERLAP_WEIGHTED_PREFIX_TERM", "WeightedPrefix", ("Sound",)),
    "gram": ("DR006A22-batch2-overlap-gram-run-48238137866", 48238137866,
             "PASS_DR006A22_BATCH2_OVERLAP_GRAM_NO_ADMISSION",
             "PASS_BATCH2_OVERLAP_ONE_MODE_GRAM", "Gram", ("Vector", "Sound")),
}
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
WEIGHT_PATH = "DR006A22-weight-batches-run-47565142751"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def audit(plan, root):
    base = seven_mode_audit(plan, root)
    s, n = base["sector"], plan["low_count"]
    assert base["verified_modes"] == 7
    frequencies = [2*n+s+2*k for k in range(6, 10)]
    assert frequencies == ([99, 101, 103, 105] if s == 1 else [98, 100, 102, 104])
    assert all(j in plan["batches"][0]["modes"] for j in frequencies)
    assert plan["batches"][0]["kind"] == "overlap"
    expected_frequency_map = {"sector1": [99, 101, 103, 105], "sector2": [98, 100, 102, 104]}
    records, hashes = {}, {}
    for stage, (folder, run, marker, status, stem, suffixes) in STAGES.items():
        path = root / folder / "receipts.json"
        record = json.loads(path.read_text())
        assert record["run_id"] == run and record["conclusion"] == "success"
        assert record["terminal_marker"] == marker and record["CR_ALP_admitted"] is False
        assert record["frequencies"] == expected_frequency_map
        rows = [r for r in record["receipts"] if int(r["sector"]) == s]
        expected = [(j, f"CRALP.Driver.S{s}TailOverlap{stem}{j}{suffix}")
                    for j in frequencies for suffix in suffixes]
        assert [(r["frequency"], r["name"]) for r in rows] == expected, stage
        assert len(record["receipts"]) == 2*len(expected)
        for row in rows:
            assert row["status"] == status and row["input_sha256"] == plan["input_sha256"]
            assert row["CR_ALP_admitted"] is False and set(row["axioms"]) <= AXIOMS
        records[stage] = {j: [r for r in rows if r["frequency"] == j] for j in frequencies}
        for j in frequencies:
            assert len({r["source_sha256"] for r in records[stage][j]}) == 1
        hashes[stage] = sha(path)
    batch_path = root / WEIGHT_PATH / "receipts.json"
    batch = json.loads(batch_path.read_text())
    assert batch["run_id"] == 47565142751 and batch["conclusion"] == "success"
    assert batch["CR_ALP_admitted"] is False
    overlap, = [b for b in batch["batches"] if b["sector"] == s and b["kind"] == "overlap"]
    assert all(j in overlap["modes"] for j in frequencies)
    for j in frequencies:
        for stage, deps in DEPENDENCIES.items():
            row = records[stage][j][0]
            for key, earlier in deps.items():
                assert row[key] == records[earlier][j][0]["source_sha256"], (stage, j, key)
        for stage in ("prefix", "gram"):
            assert records[stage][j][0]["weight_sha256"] == overlap["source_sha256"]
        for suffix in ("Ok", "Sound"):
            name = f"CRALP.Driver.S{s}TailBatchOverlap000Weight{j}{suffix}"
            assert name in overlap["names"] and set(overlap["axioms"][name]) <= AXIOMS
        assert records["low"][j][0]["low_pairs"] == n
        assert records["corr"][j][0]["correction_coefficients"] == n
        assert records["response"][j][0]["response_coefficients"] == n
        assert records["q"][j][0]["q_correction_coefficients"] == 1
        assert records["residual"][j][0]["residual_coefficients"] == 1
        assert records["prefix"][j][0]["weighted_prefix_terms"] == 1
        assert records["gram"][j][0]["gram_modes"] == 1
    hashes["weight_batch"] = sha(batch_path)
    names = [r["name"] for stage in STAGES for j in frequencies for r in records[stage][j]]
    assert len(names) == 144 and len(set(names)) == 144
    assert not set(names).intersection(base["additional_declarations"])
    return {"status": "PASS_ELEVEN_MODE_RECEIPT_COVERAGE_ONLY", "sector": s,
            "input_sha256": plan["input_sha256"], "tail_modes": base["tail_modes"],
            "verified_modes": 11, "pending_modes": base["tail_modes"]-11,
            "verified_frequencies": base["verified_frequencies"]+frequencies,
            "additional_declarations": names, "receipt_sha256": hashes,
            "CR_ALP_admitted": False}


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
    print("PASS_DR006A22_ELEVEN_MODE_COVERAGE_NO_ADMISSION")
