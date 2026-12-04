#!/usr/bin/env python3
"""DR006-A2.2: original off-bank trial residual coefficients at 851/852.

Generated source is a candidate until native kernel compilation and axiom audit.
"""
import argparse
import json
from pathlib import Path

from driver_gen import load
from polerow_gen import sha, PINS

TRIAL = {
    "1": "c9600bedf9870c3e7a31a3dc1f0d9164fe077874837b310bb80d1a040d66522c",
    "2": "cf98e33aace7533f7412eeb3d9d95585eef98e6c988f3676cf749ca8ce998172",
}
TAILLOW = {
    "1": "e2d4bf88ea0e3ef7f43f1c398e0915fb9981a07dc52afd188d9d56b3fc8940fc",
    "2": "b9b31305531d045f3293056c5d1b22d6f742a53f9f9253ad6af4bb9e0333fba1",
}
TAILPOLE = {
    "1": "328ecb934dbf7fd01c575fc482d1a351f6ff86a1d27f9b06e32aab48fd7b4e43",
    "2": "d03bc073fb8f69ff06842dc5e5a636f2b853c49f7986015c40381ecfa3069e6c",
}
TAILRESPONSE = {
    "1": "f48005e1bb52748685aa102693c70e003e424044912e8d12bd485b3cad4c9adc",
    "2": "8d63c2872a1f949c344f22cccbbfe2e3037975143d9824c3046b73b08dd2e2c6",
}
TAILQ = {
    "1": "03fb04a1147e7d97065ac710bea853db0f20217c8122d5d5a3ec18bb9c12364b",
    "2": "f769cf26c2f06614da1142a758c40213bc5b467542c7b9063835b14b3b397f3d",
}


def generate(source, trial, taillow, tailpole, tailresponse, tailq, out):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    s, n, j = int(sector), len(low), 850+int(sector)
    assert low == list(range(s, 2*n+s, 2))
    assert bank == list(range(2*n+s, 851, 2)) and j not in bank
    p, F = f"S{s}", "evenFrame" if s == 1 else "oddFrame"
    e, side = "true" if s == 1 else "false", "even" if s == 1 else "odd"
    pins = [(trial, f"{p}Trial.lean", TRIAL[sector]),
            (taillow, f"{p}TailLow{j}.lean", TAILLOW[sector]),
            (tailpole, f"{p}TailPole{j}.lean", TAILPOLE[sector]),
            (tailresponse, f"{p}TailResponse{j}.lean", TAILRESPONSE[sector]),
            (tailq, f"{p}TailQ{j}.lean", TAILQ[sector])]
    for root, file, expected in pins:
        assert sha(root / file) == expected, (file, sha(root / file))
    name = f"{p}TailResidual{j}"
    mu = f"({p}trialmuReal ⟨0, by decide⟩)"
    d = f"(fun i => {p}trialdBox.getD i.val ⟨0, 0⟩)"
    rl = f"(fun i => ({p}TailLow{j}Pair i).1)"
    L = [
        f"import {p}Trial", f"import {p}TailLow{j}",
        f"import {p}TailPole{j}", f"import {p}TailResponse{j}", f"import {p}TailQ{j}",
        "set_option maxRecDepth 200000", "set_option maxHeartbeats 0",
        "namespace CRALP.Driver",
        "open CRALP.Pilot CRALP.Freq CRALP.Short CRALP.Rows CRALP.Block CRALP.Assemble CRALP.Checks",
        f"def {name}Xfp : Box := gdiv",
        f"  (gsub (ofQ 1 1) (dotBB ((List.finRange {F}.n).map {d})",
        f"    ((List.finRange {F}.n).map (lowMom {F})) ⟨0, 0⟩)) (bmB {e})",
        f"theorem {name}XfpSound : Encl {name}Xfp (xfp {F} {p}trialdReal) := by",
        f"  have one : Encl (ofQ 1 1) (1:ℝ) := by",
        f"    simpa using (CRALP.Freq.encl_ofQ 1 (by norm_num : (0:ℤ) < 1))",
        f"  have dot := dot_fin {d} (lowMom {F}) {p}trialdReal (cl {F})",
        f"    {p}trialdSound (lowMom_sound {F} {side}LowOk)",
        f"  have h := encl_divP (encl_sub one dot) (CRALP.Freq.encl_bm {e})",
        f"    {p}TailResponse{j}BmPos",
        f"  have he : {F}.even = {e} := rfl",
        f"  simpa only [{name}Xfp, xfp, he] using h",
        f"def {name}E : Box := eVal ((List.finRange {F}.n).map {d})",
        f"  ((List.finRange {F}.n).map {rl}) {name}Xfp",
        f"  {p}TailPole{j}Response ({p}TailQ{j}C.getD 0 ⟨0, 0⟩)",
        f"  ({p}trialmuBox.getD 0 ⟨0, 0⟩) {p}TailPole{j}Cm",
        f"theorem {name}Sound : Encl {name}E",
        f"    (eent {F} {p}TailQ{j}Real {p}trialdReal {mu} {j}) := by",
        f"  exact eVal_sound {F} {p}TailQ{j}Real {p}trialdReal {mu}",
        f"    {j} {p}TailResponse{j}Tail {d} {rl}",
        f"    {p}trialdSound (fun i => ({p}TailLow{j}Sound i).2)",
        f"    {name}XfpSound {p}TailPole{j}ResponseSound {p}TailQ{j}Sound",
        f"    ({p}trialmuSound ⟨0, by decide⟩) {p}TailPole{j}CmSound",
        "end CRALP.Driver",
        f"#print axioms CRALP.Driver.{name}XfpSound",
        f"#print axioms CRALP.Driver.{name}Sound",
    ]
    out.mkdir(parents=True, exist_ok=True)
    dest=out / f"{name}.lean"
    if dest.exists(): raise FileExistsError(dest)
    dest.write_text("\n".join(L)+"\n")
    print(json.dumps(dict(sector=sector, frequency=j, input_sha256=digest,
      trial_sha256=TRIAL[sector], taillow_sha256=TAILLOW[sector],
      tailpole_sha256=TAILPOLE[sector], tailresponse_sha256=TAILRESPONSE[sector],
      tailq_sha256=TAILQ[sector], source_sha256=sha(dest),
      response_coefficients=0, residual_coefficients=1,
      CR_ALP_admitted=False, status="SOURCE_ONLY"),sort_keys=True))


if __name__ == "__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for arg in ("source", "trial", "taillow", "tailpole", "tailresponse", "tailq", "out"):
        ap.add_argument(arg,type=Path)
    a=ap.parse_args()
    generate(a.source,a.trial,a.taillow,a.tailpole,a.tailresponse,a.tailq,a.out)
