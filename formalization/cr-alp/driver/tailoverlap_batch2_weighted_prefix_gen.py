#!/usr/bin/env python3
"""DR006-A2.2: weighted prefix terms for next four bank-tail overlap modes per sector.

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
        "99": "40afb736a9829b3e36f629761ef872edda85734d2f73263a2ea954475ecbf63c",
        "101": "8d85c58c8613a4b5e13be1dd957c380c20d32c06b45f15b3b6315cdfea4de4aa",
        "103": "c08878e389621b6268707781f87118e4ac42a43e58c53a104e09412c1adeaa82",
        "105": "0b17403f4bb65360a919b38211b51a8d2a488151eb04c8a4cba027c285f13cca"
    },
    "2": {
        "98": "f1ed627536c53184e826ab541c58af656cc891be9aa05ba0852f86b4780ec348",
        "100": "66f96640791b4542cbcc2e32d7c34ac86f90254e1809bc0a4c41520c56a624f2",
        "102": "5dc0c2ea0484dee44e8b1b97deac106a2eefe918df4b670a0067f2745669f3d5",
        "104": "0c146f753f662272b31af767ecdfb1620b613e44181e4a43a7ff0b9889447b01"
    }
}


def generate_one(source, weights, residuals, out, j):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    s, n = int(sector), len(low)
    assert low == list(range(s, 2*n+s, 2))
    assert bank == list(range(2*n+s, 851, 2))
    assert j in [2*n+s+2*k for k in range(6, 10)] and bank[(j-(2*n+s))//2] == j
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
    for k in range(6, 10):
        generate_one(source, weights, residuals, out, start+2*k)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    for arg in ("source", "weights", "residuals", "out"):
        ap.add_argument(arg, type=Path)
    a = ap.parse_args()
    generate(a.source, a.weights, a.residuals, a.out)
