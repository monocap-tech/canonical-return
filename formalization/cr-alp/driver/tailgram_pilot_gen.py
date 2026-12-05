#!/usr/bin/env python3
"""DR006-A2.2: one original off-bank Gram outer-product attachment per sector.

Generated Lean is a candidate until native compilation and axiom audit.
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
RESPONSE = {
    "1": "f48005e1bb52748685aa102693c70e003e424044912e8d12bd485b3cad4c9adc",
    "2": "8d63c2872a1f949c344f22cccbbfe2e3037975143d9824c3046b73b08dd2e2c6",
}


def generate(source: Path, weights: Path, responses: Path, out: Path):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    s, n = int(sector), len(low)
    j = 850 + s
    assert low == list(range(s, 2*n+s, 2))
    assert bank == list(range(2*n+s, 851, 2)) and j not in bank
    p, frame = f"S{s}", "evenFrame" if s == 1 else "oddFrame"
    w, r = f"{p}TailWeight{j}", f"{p}TailResponse{j}"
    assert sha(weights / f"{w}.lean") == WEIGHT[sector]
    assert sha(responses / f"{r}.lean") == RESPONSE[sector]
    name = f"{p}TailGram{j}"
    lines = [
        f"import {w}", f"import {r}", "import SumSound",
        "set_option maxRecDepth 200000", "set_option maxHeartbeats 0",
        "namespace CRALP.Driver",
        "open CRALP.Pilot CRALP.Freq CRALP.Rows CRALP.Reduce CRALP.Checks",
        f"noncomputable def {name}Real (k : ℕ) : ℝ :=",
        f"  if h : k < {frame}.n then zent {frame} {r}Q {p}triallamReal {j} ⟨k, h⟩ else 0",
        f"theorem {name}Vector : VEncl {frame}.n {r}Z {name}Real := by",
        "  constructor",
        f"  · unfold {r}Z",
        "    rw [zRow_map]",
        "    simp",
        "  · intro k hk",
        f"    simpa [{name}Real, dif_pos hk] using {r}Sound ⟨k, hk⟩",
        f"def {name} : List (List Box) := gramBox {frame}.n [({w}, {r}Z)]",
        f"theorem {name}Sound : MEncl {frame}.n {frame}.n {name}",
        f"    (fun i k => 0 + ((wt {j})⁻¹ * {name}Real i) * {name}Real k) := by",
        f"  have h := menc_addOuter (menc_zmat {frame}.n {frame}.n)",
        f"    (venc_smul {w}Sound {name}Vector) {name}Vector",
        f"  simpa [{name}, gramBox, sumOuter, addOuter_eq] using h",
        "end CRALP.Driver",
        f"#print axioms CRALP.Driver.{name}Vector",
        f"#print axioms CRALP.Driver.{name}Sound",
    ]
    out.mkdir(parents=True, exist_ok=True)
    dest = out / f"{name}.lean"
    if dest.exists():
        raise FileExistsError(dest)
    dest.write_text("\n".join(lines) + "\n")
    print(json.dumps(dict(sector=sector, frequency=j, input_sha256=digest,
        weight_sha256=WEIGHT[sector], response_sha256=RESPONSE[sector],
        source_sha256=sha(dest), gram_modes=1, CR_ALP_admitted=False,
        status="SOURCE_ONLY"), sort_keys=True))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    for arg in ("source", "weights", "responses", "out"):
        ap.add_argument(arg, type=Path)
    a = ap.parse_args()
    generate(a.source, a.weights, a.responses, a.out)
