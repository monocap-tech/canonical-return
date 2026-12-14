#!/usr/bin/env python3
"""DR006-A2.2: original trial residual coefficients for third four bank-tail overlap modes per sector.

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
        "107": "27d87827193d3127f61a3422c4560c6d25f0f52f6f685fb3217790131fd97705",
        "109": "5d965f05c9e0b28a0e8fc395ef2c88441ed00b26758ddca5bea02df051cd6230",
        "111": "8bb026af6744012268cace7389203e174c8191f1916ed59b06651c49837ad295",
        "113": "05d5f30cae218270579bae7185ba6c65b5f2811bfb7e95b9c94aeffa5604530f"
    },
    "2": {
        "106": "27d209f6172e245163df549ed19dbc9626935bba2ecc0ad5322f13bda945a510",
        "108": "edcfe8bd54a12453d8a727db5f79c6392c52264d8f66ed1184131f6b6489ab62",
        "110": "8177131977ac030c0bb358a76644dffd19265ea17e82b2d896b6f32e3cb64f15",
        "112": "f4d49b81422698c26d9f069f13c5c6c74f22837ba2787724864294d63fde3b90"
    }
}
TAILPOLE = {
    "1": {
        "107": "2cfbbcde3c0466cce2f833f7d5c51244b5726df61b94dd0ea8bcee548025ff43",
        "109": "ae7e90dc30f06ad961cbba9ec9b0b3f3e3b4ccb9040187d9cc1053d0c86bf659",
        "111": "e271c58ce553a231e68463793aed39db3ed5484979925e1e6db48c93244efb59",
        "113": "6716a2f869e896758238cb1a9cf4c0fbd01a7104f7a33ecd485994aaaaf8f710"
    },
    "2": {
        "106": "4bab96a47859fb509cf63e192b69996f7558f49f564a9d4b4775b408bd26d14d",
        "108": "62dd226d438f8ad955dcbfb5b178ed466c8d5aad161f9c51a48be784b8ccc7b0",
        "110": "f1e00afa87796aab9e42915cac0e50c5074a6be3471ffa67ba4d926c019fa1d2",
        "112": "16dededffbdceca9b5f419ed60e09119d663649d70694fcf9c15e82becdc91fb"
    }
}
TAILRESPONSE = {
    "1": {
        "107": "f9e241b55f66a49228a0b6cbde4fb04f8a3e2a4d4e65a63681a4a53433981d58",
        "109": "d0d4ac293abc29275ad9454cbd20e28f9fde948df6372cb35234fa229233d8e8",
        "111": "b09cb53c84f4414486c65f575a5f5f9088207a2e5308d03d8eba2fe87f235486",
        "113": "2faf87f3df1a55846a3e2f097a9908437d24deb0169f28089efcbb0af9133525"
    },
    "2": {
        "106": "754071e411749a56e44f12322e9fbdb0e3f1ccdd0cb0f1a152dfd2948e3317bf",
        "108": "fbcce18d76cfa881acb8da718e32a97e40cce221ca1c53d18fed452fadc53b13",
        "110": "b9e988edea01bd4cdd469c2cb690053106d4f1a84cddd142d7bdcd1922adf7f1",
        "112": "ac4ebf7adfc040c1d0367e4184147a575e742d822fc504a951c02dd1bf863105"
    }
}
TAILQ = {
    "1": {
        "107": "620ae4864ff3d7b335cdb597d25d022f256f533db713971a24652683a1879510",
        "109": "51ea554483f10ce7b975ea42c315e9b35c72ae9bc7de899da92986c7c9092da9",
        "111": "a07699ea10ad7d40278370c6ffe9d8bc2e2933ba45b23204d62105f3c81e3a92",
        "113": "a8b735130249d44261276510ac06b0d00f0cbd58e4f7d305be62b528e4214332"
    },
    "2": {
        "106": "49e39346088f64d106b6746d625f9bfb2ed1591e50789d933b6aa5cb84b3158d",
        "108": "ec88e6ead1bc9638716e3873748cc1e4e471e00bb2e59d425d5fc6b4b5f795a6",
        "110": "aedddc193968fbe89af63b6131ba4f0d5e866345bdc94d2d747f430397331aae",
        "112": "28236686aa6186d81fefab39482f124edbc045221e904d4c04fdca02620dbc64"
    }
}


def generate_one(source, trial, taillow, tailpole, tailresponse, tailq, out, j):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    s, n = int(sector), len(low)
    assert low == list(range(s, 2*n+s, 2))
    assert bank == list(range(2*n+s, 851, 2))
    assert j in [2*n+s+2*k for k in range(10, 14)] and bank[(j-(2*n+s))//2] == j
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
    for k in range(10, 14):
        generate_one(source, trial, taillow, tailpole, tailresponse, tailq, out, start+2*k)


if __name__ == "__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for arg in ("source", "trial", "taillow", "tailpole", "tailresponse", "tailq", "out"):
        ap.add_argument(arg,type=Path)
    a=ap.parse_args()
    generate(a.source,a.trial,a.taillow,a.tailpole,a.tailresponse,a.tailq,a.out)
