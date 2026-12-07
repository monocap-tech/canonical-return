#!/usr/bin/env python3
"""DR006-A2.2: original trial residual coefficients for four pending bank-tail overlap modes per sector.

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
    "1": {
        "91": "d221a4e41bf2bb2333175cc4b70b6054452ece08c44e0cac355eff1fd54c10b7",
        "93": "808840950765c88d6a3b6a5000f894c1f4b0428279667494767b9e87a2d68c0d",
        "95": "e841229ac46ebac632be19fc4826e3443d656be9e301d177c2b855f9c97039e3",
        "97": "9ffdb5b89692791916873f28ae6e0a92bee9c96368999ca8b068cf8eb569285e"
    },
    "2": {
        "90": "c392d38141992f31d43022da3f28a59709bf190a21416615ff0c5497142b8c0b",
        "92": "a69a8cc27c46d3ddd25c91ddbfee26ec19f0a3c4a21b1b1eccfdfcdfa03014db",
        "94": "67535d66a19a44604b6138c7b8efba236f07fadfa8e4bed08e709b32ed6de072",
        "96": "8302b042df63cc470b18efb7b008f368b0edb6aa2223d2a18c6d65d6739745ba"
    }
}
TAILPOLE = {
    "1": {
        "91": "77169900790bafc0dfcfc82afba5372438c357f12af4f73c56c41748c39e7110",
        "93": "35b7754ae669cfa11ae139c94134df58c4421b5c3cd73009979cf7f3d542d465",
        "95": "81b04a8c291b1518efc51b38008571a3cddcecf33b9b24295f27e6290ef11820",
        "97": "1104173d6d58e40dba0d591ee4f3bd5c207b1ad755010a602e49cedc7c1919d7"
    },
    "2": {
        "90": "d845b66514d4851a1ef7de2c169f5030177f54b4d32b852b566f2007d3f61b23",
        "92": "43cead63128b838bf4955d203e0af79f501d3402fb5776c76aba81158fb55437",
        "94": "23f2fe84325b7b71a62dc711220e96f2c50235229594ccf5033188ebc6eca298",
        "96": "8e10a3ea6c1b4c6cd8535e81bc78842f5bccdb7fa7a679013862e099f49d53d3"
    }
}
TAILRESPONSE = {
    "1": {
        "91": "7579e540401e28be803c0d4c2b91319c4500bba63c435ac045ebe97221b0d2ab",
        "93": "84ad57d0318e0978715175ac0e4f87b001546b5460f74321871532726e99f001",
        "95": "2c077b0d7c471bc3bba15a6721117573b1f14d5799e00a0b66c6709ea7bf03f1",
        "97": "ee6e7698b5d9aaeac13910264774ec36ae041175b4a6530fbd227517de081c5b"
    },
    "2": {
        "90": "bff80e0b1e5f185a863ec9daae386391d1d6f59654ff4760c489816be91a2917",
        "92": "16e572aa3e7b0ae3e1dceda4f513240c23272b1c46ec5b335b585751cc2f42fa",
        "94": "e9205b9d2df528d2390a7d73ee6d45511965a86670a367adf75da7070b1b1076",
        "96": "eb020d80bbb8d85efa6909ec862d9018c903c68d6579eaf569a5075b0d2fdb8f"
    }
}
TAILQ = {
    "1": {
        "91": "cc2ad0be8b97364815928ab0a479827b05b1df1f86caddb8525ac1a32da4e8ef",
        "93": "482448cb45b588e563257a06d6077006e96e207d9bdf5beb18f91e4f1bbb8e1d",
        "95": "2b93496adeed136d813dab29d2159b3f79aeb61d524208df174adacff78c046b",
        "97": "fc15beed93ae3956a26454628737b4423f33a1e54dc25206cf395e18868e55ef"
    },
    "2": {
        "90": "ac81a6ea6d1d18c517ee1159d9bae0bfc78be3ed0a0b4b6ac573ab66c0f4f9bb",
        "92": "ea977cdef27d8c1177fe9b085d7949033520223dac712c6aad6d1438fe29461b",
        "94": "208aaf3dde3cbc5068fee723c5a21baab10a07c40796ded0f9da0746e38a9d02",
        "96": "be163a36cf1e1bad9209c72289455a4d2c34fb0c0bdce10a0a67b367445b93d9"
    }
}


def generate_one(source, trial, taillow, tailpole, tailresponse, tailq, out, j):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    s, n = int(sector), len(low)
    assert low == list(range(s, 2*n+s, 2))
    assert bank == list(range(2*n+s, 851, 2))
    assert j in [2*n+s+2*k for k in range(2, 6)] and bank[(j-(2*n+s))//2] == j
    p, F = f"S{s}", "evenFrame" if s == 1 else "oddFrame"
    e, side = "true" if s == 1 else "false", "even" if s == 1 else "odd"
    pins = [(trial, f"{p}Trial.lean", TRIAL[sector]),
            (taillow, f"{p}TailOverlapLow{j}.lean", TAILLOW[sector][str(j)]),
            (tailpole, f"{p}TailOverlapPole{j}.lean", TAILPOLE[sector][str(j)]),
            (tailresponse, f"{p}TailOverlapResponse{j}.lean", TAILRESPONSE[sector][str(j)]),
            (tailq, f"{p}TailOverlapQ{j}.lean", TAILQ[sector][str(j)])]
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
      trial_sha256=TRIAL[sector], taillow_sha256=TAILLOW[sector][str(j)],
      tailpole_sha256=TAILPOLE[sector][str(j)], tailresponse_sha256=TAILRESPONSE[sector][str(j)],
      tailq_sha256=TAILQ[sector][str(j)], source_sha256=sha(dest),
      response_coefficients=0, residual_coefficients=1,
      CR_ALP_admitted=False, status="SOURCE_ONLY"),sort_keys=True))


def generate(source, trial, taillow, tailpole, tailresponse, tailq, out):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    start = 2*len(low)+int(sector)
    assert bank == list(range(start, 851, 2))
    for k in range(2, 6):
        generate_one(source, trial, taillow, tailpole, tailresponse, tailq, out, start+2*k)


if __name__ == "__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for arg in ("source", "trial", "taillow", "tailpole", "tailresponse", "tailq", "out"):
        ap.add_argument(arg,type=Path)
    a=ap.parse_args()
    generate(a.source,a.trial,a.taillow,a.tailpole,a.tailresponse,a.tailq,a.out)
