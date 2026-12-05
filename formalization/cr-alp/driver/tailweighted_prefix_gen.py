#!/usr/bin/env python3
"""DR006-A2.2: one original weighted prefix term at each off-bank pilot frequency.

The emitted theorem requires native compilation and an axiom audit.
"""
import argparse
import json
from pathlib import Path

from driver_gen import load
from polerow_gen import sha, PINS

WEIGHT = {
    "1": "300c21285ba1b4db7f5e9cf4def1c38474390efe2ca20a2b75f476943028654c",
    "2": "ca42a37bed3963396a0303dae34db73c3f9539c082c72b989c6cba99eb43185c",
}
RESIDUAL = {
    "1": "0ede43dacf017d2f91a4911aadda2d51f9a5bcf8419b836958e264303bf60f3c",
    "2": "d5b970773d26dd74e2505e10674532b5425d527dc82e7eed0b8c3ff6fa8fde14",
}


def generate(source, weights, residuals, out):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    s, n = int(sector), len(low)
    j = 850+s
    assert low == list(range(s, 2*n+s, 2))
    assert bank == list(range(2*n+s, 851, 2)) and j not in bank
    p, F = f"S{s}", "evenFrame" if s == 1 else "oddFrame"
    w, r = f"{p}TailWeight{j}", f"{p}TailResidual{j}"
    assert sha(weights / f"{w}.lean") == WEIGHT[sector]
    assert sha(residuals / f"{r}.lean") == RESIDUAL[sector]
    name = f"{p}TailWeightedPrefix{j}"
    er = f"(eent {F} {p}TailQ{j}Real {p}trialdReal ({p}trialmuReal ⟨0, by decide⟩) {j})"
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
