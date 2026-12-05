#!/usr/bin/env python3
"""DR006-A2.2: one original weighted prefix term at each overlapping bank-tail pilot frequency.

The emitted theorem requires native compilation and an axiom audit.
"""
import argparse
import json
from pathlib import Path

from driver_gen import load
from polerow_gen import sha, PINS

WEIGHT = {
    "1": "fa3c972ef440ac46b54e512b05db29fff385d0c989358808e22ad009f6747549",
    "2": "0d988aa96302b15ec948264a5fbb97295d846eba866ce9a8a6bd79947d84ae2a",
}
RESIDUAL = {
    "1": "20237abb1e053e92a68f65e049b94a72b76e74aef6ce499a85d3325406e48f81",
    "2": "191f4ce25235010bedb21fe75560000ad5b55f4bf0a5594a9bd51ba40735b843",
}


def generate(source, weights, residuals, out):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    s, n = int(sector), len(low)
    j = 2*n+s
    assert low == list(range(s, 2*n+s, 2))
    assert bank == list(range(2*n+s, 851, 2)) and j == bank[0]
    p, F = f"S{s}", "evenFrame" if s == 1 else "oddFrame"
    w, r = f"{p}TailOverlapWeight{j}", f"{p}TailOverlapResidual{j}"
    assert sha(weights / f"{w}.lean") == WEIGHT[sector]
    assert sha(residuals / f"{r}.lean") == RESIDUAL[sector]
    name = f"{p}TailOverlapWeightedPrefix{j}"
    er = f"(eent {F} {p}TailOverlapQ{j}Real {p}trialdReal ({p}trialmuReal ⟨0, by decide⟩) {j})"
    lines = [
        f"import {w}", f"import {r}", "import SumSound",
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
        weight_sha256=WEIGHT[sector], residual_sha256=RESIDUAL[sector],
        source_sha256=sha(dest), weighted_prefix_terms=1,
        CR_ALP_admitted=False, status="SOURCE_ONLY"), sort_keys=True))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    for arg in ("source", "weights", "residuals", "out"):
        ap.add_argument(arg, type=Path)
    a = ap.parse_args()
    generate(a.source, a.weights, a.residuals, a.out)
