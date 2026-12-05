#!/usr/bin/env python3
"""DR006-A2.2: one original overlapping bank-tail Gram outer-product attachment per sector.

Generated Lean is a candidate until native compilation and axiom audit.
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
RESPONSE = {
    "1": "2ce339e0a183ffcda9fd5244c1fedfcc063f78b6889647868ab1d28482a13003",
    "2": "9e587df177eb63d89924ae9e5c1d10cf8bb58e51b0a10233e119487f9a2260e6",
}


def generate(source: Path, weights: Path, responses: Path, out: Path):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    s, n = int(sector), len(low)
    j = 2*n+s
    assert low == list(range(s, 2*n+s, 2))
    assert bank == list(range(2*n+s, 851, 2)) and j == bank[0]
    p, frame = f"S{s}", "evenFrame" if s == 1 else "oddFrame"
    w, r = f"{p}TailOverlapWeight{j}", f"{p}TailOverlapResponse{j}"
    assert sha(weights / f"{w}.lean") == WEIGHT[sector]
    assert sha(responses / f"{r}.lean") == RESPONSE[sector]
    name = f"{p}TailOverlapGram{j}"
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
