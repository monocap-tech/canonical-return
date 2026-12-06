#!/usr/bin/env python3
"""DR006-A2.2: original second bank-tail overlap trial residual coefficients at 89/88.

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
    "1": "842cbe1993b5a3706648c1c0547d695e1422c4f254f405b7a512a958e16cf6ae",
    "2": "ca5118868131d2277c9dbd3acc8411e54b1fc845cad3c3aa8a081f107f16210a",
}
TAILPOLE = {
    "1": "90bd3ab2f517818ea71a04341bc5106bef7af0dde487a9b1204be6beea33ce47",
    "2": "2e5581d5cbcf7057c37371793a74391deb87e04b73e7dbd4340fc148dbd8b150",
}
TAILRESPONSE = {
    "1": "aaed5d68f80e931c89710762c2b54f03954b640dc72bd02e6e5dfbec54c82ff3",
    "2": "b605e8dddb3e02f798ad0d71fec78c51f647df41186a124f82718547341bf3bf",
}
TAILQ = {
    "1": "5d4cc8f96bfea940b8b239401f104c73532a9a83bef1c901032a82f6303550a9",
    "2": "3a4331e9d1cbf359181f69931885d25630cb782c63cf2604eac30c2a4ef9d9f5",
}


def generate(source, trial, taillow, tailpole, tailresponse, tailq, out):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    s, n, j = int(sector), len(low), 2*len(low)+int(sector)+2
    assert low == list(range(s, 2*n+s, 2))
    assert bank == list(range(j-2, 851, 2)) and bank[1] == j
    p, F = f"S{s}", "evenFrame" if s == 1 else "oddFrame"
    e, side = "true" if s == 1 else "false", "even" if s == 1 else "odd"
    pins = [(trial, f"{p}Trial.lean", TRIAL[sector]),
            (taillow, f"{p}TailOverlapLow{j}.lean", TAILLOW[sector]),
            (tailpole, f"{p}TailOverlapPole{j}.lean", TAILPOLE[sector]),
            (tailresponse, f"{p}TailOverlapResponse{j}.lean", TAILRESPONSE[sector]),
            (tailq, f"{p}TailOverlapQ{j}.lean", TAILQ[sector])]
    for root, file, expected in pins:
        assert sha(root / file) == expected, (file, sha(root / file))
    name = f"{p}TailOverlapResidual{j}"
    mu = f"({p}trialmuReal ⟨0, by decide⟩)"
    d = f"(fun i => {p}trialdBox.getD i.val ⟨0, 0⟩)"
    rl = f"(fun i => ({p}TailOverlapLow{j}Pair i).1)"
    L = [
        f"import {p}Trial", f"import {p}TailOverlapLow{j}",
        f"import {p}TailOverlapPole{j}", f"import {p}TailOverlapResponse{j}", f"import {p}TailOverlapQ{j}",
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
        f"    {p}TailOverlapResponse{j}BmPos",
        f"  have he : {F}.even = {e} := rfl",
        f"  simpa only [{name}Xfp, xfp, he] using h",
        f"def {name}E : Box := eVal ((List.finRange {F}.n).map {d})",
        f"  ((List.finRange {F}.n).map {rl}) {name}Xfp",
        f"  {p}TailOverlapPole{j}Response ({p}TailOverlapQ{j}C.getD 0 ⟨0, 0⟩)",
        f"  ({p}trialmuBox.getD 0 ⟨0, 0⟩) {p}TailOverlapPole{j}Cm",
        f"theorem {name}Sound : Encl {name}E",
        f"    (eent {F} {p}TailOverlapQ{j}Real {p}trialdReal {mu} {j}) := by",
        f"  exact eVal_sound {F} {p}TailOverlapQ{j}Real {p}trialdReal {mu}",
        f"    {j} {p}TailOverlapResponse{j}Tail {d} {rl}",
        f"    {p}trialdSound (fun i => ({p}TailOverlapLow{j}Sound i).2)",
        f"    {name}XfpSound {p}TailOverlapPole{j}ResponseSound {p}TailOverlapQ{j}Sound",
        f"    ({p}trialmuSound ⟨0, by decide⟩) {p}TailOverlapPole{j}CmSound",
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
