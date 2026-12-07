#!/usr/bin/env python3
"""DR006-A2.2: weighted prefix terms for four pending bank-tail overlap modes per sector.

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
        "91": "0f678d33f5aee77806bafd011c93f4212a9c7c7dd34f2feb3fe7086bb00695d1",
        "93": "6999db02f4534e27caffbd316ff1479dfee7a0523405f3964af898c969763ba6",
        "95": "f64de721f757a3c96c28807a309eeca4c90808e0b9c6165d3f590f09a38f1f78",
        "97": "3ea9d4f21039d0ed3a42e16a5d50e35665b88ade0a46d98a2193adc2b3b54246"
    },
    "2": {
        "90": "81660d8324e046850600f9a29eeafe74eae91819e4355a026b5f37f1fc661885",
        "92": "330974084e72534aa7342313d5e6f4c67f115c8bb07ecdd478f7c1f85944ca48",
        "94": "d4121657ed6774b95c1c8fff433cef3758518e047371577e23560e6ca5c8eae6",
        "96": "9dd2a67ac19620a5aa56e843df91c790e3cfa6c15668c4acd952fcd3308e710e"
    }
}


def generate_one(source, weights, residuals, out, j):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    s, n = int(sector), len(low)
    assert low == list(range(s, 2*n+s, 2))
    assert bank == list(range(2*n+s, 851, 2))
    assert j in [2*n+s+2*k for k in range(2, 6)] and bank[(j-(2*n+s))//2] == j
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
    for k in range(2, 6):
        generate_one(source, weights, residuals, out, start+2*k)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    for arg in ("source", "weights", "residuals", "out"):
        ap.add_argument(arg, type=Path)
    a = ap.parse_args()
    generate(a.source, a.weights, a.residuals, a.out)
