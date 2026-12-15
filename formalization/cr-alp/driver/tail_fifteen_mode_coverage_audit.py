#!/usr/bin/env python3
"""Audit fifteen complete DR006-A2.2 tail modes per sector from permanent receipts."""
import argparse
import hashlib
import json
from pathlib import Path

from tail_eleven_mode_coverage_audit import AXIOMS, audit as eleven_mode_audit

if not __debug__:
    raise RuntimeError("Optimized Python disables receipt checks")

TYPED = {'1': '567ad50ae2ed417f8cbcd0a62e6a4e867f7bd1d5097a0164725252035094a2c0', '2': '851b100af1b90fcdd41822322d064d5d977225d8c6fb94a60e996e25d3188966'}
LOW = {'1': '11cee933f262a75b8186bed1425ec4093dcad57aedcfdcb85374a57a8dd2bb50', '2': 'e5b1c5d250e72368264c5d73118a8b2e68b8f438e0d2d6b280e2a1bb5fe1c787'}
TRIAL = {'1': 'c9600bedf9870c3e7a31a3dc1f0d9164fe077874837b310bb80d1a040d66522c', '2': 'cf98e33aace7533f7412eeb3d9d95585eef98e6c988f3676cf749ca8ce998172'}

# Source commit, generator blob, generator SHA-256, prior receipt SHA-256.
PINS = {
    'low': ('f9bdca0bae3410087ecc6ee83be1f272619a955a', 'a7899ef9cd56191e8d812283014fbda5c36b8989', '1e0dea909fe42adf2c012818638d6a454280f6f19400230f990347377d7b0b2f', '2d081606ff1d501360e1cefaa71a9b24fd6446c233125836202a0e10fadccde2'),
    'corr': ('1ffb5200b51f0faae809397decd7b2f09de5ac5e', 'a78fbe0f2e73d961e4426327d4902324307d552c', '571e902a35f58bb54ad8fc5f53dc1103cd624ff56fcbfca61a14903dcef0c91e', 'c6a832d76ba28e2e0785d0142665d990dfbccb7fd4fd635b142ead38bc6ec196'),
    'pole': ('32b5219e3fde6b1a4ee78fc376d2b4a17b49e648', '0553c394028337b879ea7bffdfef1b4c7bbb5986', 'd5a8f0b471487c0cf63f201f5414199dda3f1bcf22b849d0857918c05dbd3546', '226868dd8add72520494128ef899f893210de24be7f422e6cb85c08d10596f3b'),
    'response': ('8d5f931a85392310d372106e1dd391aafad00655', '4773cf804687955ae1113305f914bf0f77ca2f3d', 'f5e0947b47ba4301da5649d5dc213236f8c2d180de21549043913ac340075969', '36ffa25d63e4688293b9560a786344ecb84d871a770dd30a8b2dfbdbce53934b'),
    'q': ('17fd9f212b9a1553a60b6090f66349340bafba30', '32684538d68a71e1403174c3e3d422c0fe446ac9', 'ec9af180a438eec6eda9c805ad5e4c8959dbfff42808d2c875c23960d2aecb69', '56aa83b79c5101beb4e58a09e27c641909b69ffb3576f579c6c9bb5200f85f38'),
    'residual': ('ff6a478906d0e5a6dd1e14d5cc4b882a72619833', '21ccdbba6fb68ef2135bb2bb06e5d8c008054b73', '8d9d738644b9c41359b6fb666460f90e10673f1b3a1a0218caa8411559bc2e28', '14b4f62d51e5e8a6121c49597a36a992ab6547756b5bb6a94ac425e7276376d1'),
    'prefix': ('6466549cb8e5b12ef47c11cc3f7b74b26170e43f', '7730286b6af5b3ae2a3def9ae2455fdf0dabb3b6', '332fa954bbda7b3f6f0c45387762f7a06f99e17003e09a27709246a6955ab84a', 'b4516da89f46c159338cb3539705243c84039673808c4cab73743b6304e89c3c'),
    'gram': ('c56b7f1c3b012ae50fa4856505fcc23886a38533', '0bb05e9cacf20123f7939b38a853871a099ec5c3', 'c2cd1658cfd16d663d4693e881ec28cb49be6b39b1784e0bcb791689f015c0a7', None),
}

STAGES = {
    "low": ("DR006A22-batch3-overlap-low-run-48933093922", 48933093922,
            "PASS_DR006A22_BATCH3_OVERLAP_LOW_NO_ADMISSION", "PASS_BATCH3_OVERLAP_LOW",
            "Low", ("Boxes", "Entries", "Ok", "Sound")),
    "corr": ("DR006A22-batch3-overlap-corr-run-48994985125", 48994985125,
             "PASS_DR006A22_BATCH3_OVERLAP_CORRECTION_NO_ADMISSION", "PASS_BATCH3_OVERLAP_CORRECTION",
             "Corr", ("Perm", "Diagonal", "Check", "Bank", "Contract", "AbsSound", "Sound")),
    "pole": ("DR006A22-batch3-overlap-pole-run-48997897571", 48997897571,
             "PASS_DR006A22_BATCH3_OVERLAP_POLE_NO_ADMISSION", "PASS_BATCH3_OVERLAP_POLE",
             "Pole", ("CmOk", "CmSound", "ResponseSound")),
    "response": ("DR006A22-batch3-overlap-response-run-49076868948", 49076868948,
                 "PASS_DR006A22_BATCH3_OVERLAP_RESPONSE_NO_ADMISSION", "PASS_BATCH3_OVERLAP_RESPONSE",
                 "Response", ("Qcol", "Tail", "BmPos", "PvSound", "CorrSound", "Sound")),
    "q": ("DR006A22-batch3-overlap-q-run-49128174201", 49128174201,
          "PASS_DR006A22_BATCH3_OVERLAP_Q_NO_ADMISSION", "PASS_BATCH3_OVERLAP_Q_SCALAR",
          "Q", ("Length", "Perm", "Diagonal", "Check", "Bank", "Contract", "AbsSound",
                "KapSound", "CSound", "Link", "Sound")),
    "residual": ("DR006A22-batch3-overlap-residual-run-49281881057", 49281881057,
                 "PASS_DR006A22_BATCH3_OVERLAP_RESIDUALS_NO_ADMISSION",
                 "PASS_BATCH3_OVERLAP_TRIAL_RESIDUAL", "Residual", ("XfpSound", "Sound")),
    "prefix": ("DR006A22-batch3-overlap-weighted-prefix-run-49499059793", 49499059793,
               "PASS_DR006A22_BATCH3_OVERLAP_WEIGHTED_PREFIX_NO_ADMISSION",
               "PASS_BATCH3_OVERLAP_WEIGHTED_PREFIX_TERM", "WeightedPrefix", ("Sound",)),
    "gram": ("DR006A22-batch3-overlap-gram-run-49637123705", 49637123705,
             "PASS_DR006A22_BATCH3_OVERLAP_GRAM_NO_ADMISSION",
             "PASS_BATCH3_OVERLAP_ONE_MODE_GRAM", "Gram", ("Vector", "Sound")),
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
    base = eleven_mode_audit(plan, root)
    s, n = base["sector"], plan["low_count"]
    prior = root / "DR006A22-eleven-mode-coverage-run-48928091527" / "receipts.json"
    assert sha(prior) == "0813b840261066a47d929f759c7e970276157ec54fb4f4851558b0aab1faa988"
    assert base == json.loads(prior.read_text())["sectors"][s-1]
    assert base["verified_modes"] == 11
    frequencies = [2*n+s+2*k for k in range(10, 14)]
    assert frequencies == ([107, 109, 111, 113] if s == 1 else [106, 108, 110, 112])
    assert all(j in plan["batches"][0]["modes"] for j in frequencies)
    assert plan["batches"][0]["kind"] == "overlap"
    expected_frequency_map = {"sector1": [107, 109, 111, 113], "sector2": [106, 108, 110, 112]}
    records, hashes = {}, {}
    for stage, (folder, run, marker, status, stem, suffixes) in STAGES.items():
        path = root / folder / "receipts.json"
        record = json.loads(path.read_text())
        head, blob, generator, receipt = PINS[stage]
        assert record["head_sha"] == head and record["generator_blob"] == blob
        assert receipt is None or sha(path) == receipt
        if stage == "gram":
            assert record["job_id"] == 152873737694
            assert record["workflow_blob"] == "40fbbcacbc5b70c1a41c47b844064f831e8aa2f2"
        assert record["run_id"] == run and record["conclusion"] == "success"
        assert record["terminal_marker"] == marker and record["CR_ALP_admitted"] is False
        assert record["frequencies"] == expected_frequency_map
        rows = [r for r in record["receipts"] if int(r["sector"]) == s]
        expected = [(j, f"CRALP.Driver.S{s}TailOverlap{stem}{j}{suffix}")
                    for j in frequencies for suffix in suffixes]
        assert [(r["frequency"], r["name"]) for r in rows] == expected, stage
        assert len(record["receipts"]) == 2*len(expected)
        for row in rows:
            assert row["generator_sha256"] == generator
            assert len(bytes.fromhex(row["source_sha256"])) == 32
            if stage in ("low", "corr", "response", "q"):
                assert row["typed_sha256"] == TYPED[str(s)]
                assert row["lowphysical_sha256"] == LOW[str(s)]
            if stage in ("response", "q", "residual"):
                assert row["trial_sha256"] == TRIAL[str(s)]
            assert row["status"] == status and row["input_sha256"] == plan["input_sha256"]
            assert row["CR_ALP_admitted"] is False and set(row["axioms"]) <= AXIOMS
        records[stage] = {j: [r for r in rows if r["frequency"] == j] for j in frequencies}
        for j in frequencies:
            assert len({r["source_sha256"] for r in records[stage][j]}) == 1
        hashes[stage] = sha(path)
    batch_path = root / WEIGHT_PATH / "receipts.json"
    assert sha(batch_path) == "57b466fb62519826142d6ed5d67c1d709acee44f85bff49d73bf9802e4f1a309"
    batch = json.loads(batch_path.read_text())
    assert batch["run_id"] == 47565142751 and batch["conclusion"] == "success"
    assert batch["CR_ALP_admitted"] is False
    overlap, = [b for b in batch["batches"] if b["sector"] == s and b["kind"] == "overlap"]
    assert overlap["modes"] == plan["batches"][0]["modes"]
    assert overlap["input_sha256"] == plan["input_sha256"]
    assert base["verified_frequencies"][2:] + frequencies == overlap["modes"][:13]
    assert len(set(base["verified_frequencies"] + frequencies)) == 15
    for j in frequencies:
        for stage, deps in DEPENDENCIES.items():
            for row in records[stage][j]:
                for key, earlier in deps.items():
                    assert row[key] == records[earlier][j][0]["source_sha256"], (stage, j, key)
        for stage in ("prefix", "gram"):
            assert all(r["weight_sha256"] == overlap["source_sha256"] for r in records[stage][j])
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
    return {"status": "PASS_FIFTEEN_MODE_RECEIPT_COVERAGE_ONLY", "sector": s,
            "input_sha256": plan["input_sha256"], "tail_modes": base["tail_modes"],
            "verified_modes": 15, "pending_modes": base["tail_modes"]-15,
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
    print("PASS_DR006A22_FIFTEEN_MODE_COVERAGE_NO_ADMISSION")
