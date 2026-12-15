#!/usr/bin/env python3
"""DR006-A2.2: weighted prefix terms for third four bank-tail overlap modes per sector.

The emitted theorem requires native compilation and an axiom audit.
"""
import argparse
import json
from pathlib import Path

from driver_gen import load
from polerow_gen import sha, PINS

WEIGHT = {
    "1": "a449d4333772ed20a8f9205924682e01f24467987ad158b4ef86543d7b3ce43a",
    "2": "57d3416b7e3a95efede450f60460a588f59a18205f8f6ff14a17ce519a1f1993",
}
RESIDUAL = {
    "1": {
        "107": "04c41e47790f93d21bf80e227d060ffb88f68055df56506e03993e56f6511791",
        "109": "5afa1cbeade666442ded5c1872983ca3137e3fa3fa641dc77f3ad1e10a98e447",
        "111": "bee85ffa4bc4f4477079fb1a70fa45cc17edcb2b8cdc001260be96dad8d0adb3",
        "113": "55d041c9c0d8274edabbbf3c1a30c3dcd6f6883a728c8870030489fc72d251b8"
    },
    "2": {
        "106": "c23be4a80ab3be14ee9dda313ebf148041bcb4e777e982e9550ff916b6f0f980",
        "108": "48b49f946a4fdab1056ce09e0559806b8fd6c232b659e54123e69b6786fb0141",
        "110": "143c97a0eb5a4c50ae404d9e65ff39fde5d8500b3c1b447a9bca6a20690d51e9",
        "112": "dcbcc89dbd3a2afff154fd880af9e8b23c50724ab546371a99abb2eb9788ded9"
    }
}


def generate_one(source, weights, residuals, out, j):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    s, n = int(sector), len(low)
    assert low == list(range(s, 2*n+s, 2))
    assert bank == list(range(2*n+s, 851, 2))
    assert j in [2*n+s+2*k for k in range(10, 14)] and bank[(j-(2*n+s))//2] == j
    p, F = f"S{s}", "evenFrame" if s == 1 else "oddFrame"
    wmod = f"{p}TailBatchOverlap000"
    w, r = f"{wmod}Weight{j}", f"{p}TailOverlapResidual{j}"
    assert sha(weights / f"{wmod}.lean") == WEIGHT[sector]
    assert sha(residuals / f"{r}.lean") == RESIDUAL[sector][str(j)]
    name = f"{p}TailOverlapWeightedPrefix{j}"
    er = f"(eent {F} {p}TailOverlapQ{j}Real {p}trialdReal ({p}trialmuReal ⟨0, by decide⟩) {j})"
    lines = [
        f"import {wmod}", f"import {r}", "import SumSound",
        "set_option maxRecDepth 200000", "set_option maxHeartbeats 0",
        "namespace CRALP.Driver",
        "open CRALP.Pilot CRALP.Freq CRALP.Block CRALP.Rows CRALP.Reduce CRALP.Checks",
        f"def {name} : Box := prefixBox [({w}, {r}E)]",
        f"theorem {name}Sound : Encl {name} ((wt {j})⁻¹ * {er} ^ 2) := by",
        f"  have h := encl_add encl_zero (encl_mul (encl_mul {w}Sound {r}Sound) {r}Sound)",
        f"  simpa [{name}, prefixBox, dotBB, forceB_eq, sq, mul_assoc] using h",
        "end CRALP.Driver",
        f"#print axioms CRALP.Driver.{name}Sound",
    ]
    out.mkdir(parents=True, exist_ok=True)
    dest = out / f"{name}.lean"
    if dest.exists():
        raise FileExistsError(dest)
    dest.write_text("\n".join(lines) + "\n")
    print(json.dumps(dict(sector=sector, frequency=j, input_sha256=digest,
        weight_sha256=WEIGHT[sector], residual_sha256=RESIDUAL[sector][str(j)],
        source_sha256=sha(dest), weighted_prefix_terms=1,
        CR_ALP_admitted=False, status="SOURCE_ONLY"), sort_keys=True))


def generate(source, weights, residuals, out):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    start = 2*len(low)+int(sector)
    assert bank == list(range(start, 851, 2))
    for k in range(10, 14):
        generate_one(source, weights, residuals, out, start+2*k)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    for arg in ("source", "weights", "residuals", "out"):
        ap.add_argument(arg, type=Path)
    a = ap.parse_args()
    generate(a.source, a.weights, a.residuals, a.out)
