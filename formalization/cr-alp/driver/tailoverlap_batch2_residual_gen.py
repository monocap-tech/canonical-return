#!/usr/bin/env python3
"""DR006-A2.2: original trial residual coefficients for next four bank-tail overlap modes per sector.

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
        "99": "cf2cb597f14d88db5ddaddd7b79c505883e66746560cf2b89e3ef9e2aa9bfac6",
        "101": "4c5193f0687412c75dd75e4cfafe26614593ede70b456e48100cf805f563e441",
        "103": "158cac9065273e122e025cd648d237589e5a1f5db85d975af24de4f5821c5e4a",
        "105": "80b0f7da643f16e23b4f0bf0387d4828a2d38a4c01c2fb318899fed811141fae"
    },
    "2": {
        "98": "81e8e59f5f53718a160e7a0256584b45e84c4a6ab0629599336f019f46901d00",
        "100": "e3b4620f6f454d5b31f1ddf7235618d0d9a90f62e245b1b6ed5fd767243673b3",
        "102": "e095f7759bcbb18bc85aaf382ce449cfcc3307a26d64b944aaec68708aa98431",
        "104": "9c849eb3d8cb0d0fc21edc7e35f286f993b495178ea58344338763c10b6695c4"
    }
}
TAILPOLE = {
    "1": {
        "99": "8b4be556f8807815a7cb5eb782e3ec65192881292dccbb85b9f6f380d68bd01f",
        "101": "d2818c8fc2778769d7591bc522c82e739a1c0609436d12a9ff3d725b4e854e08",
        "103": "c53ff6ee0ff51379a20c3cc241a821b2ed1ad5c3a2aabf7bd2c81fa3ac7707fe",
        "105": "e6537a15b4952065f6b4796d6d880408a2c2dcec65a82055ba7d2c3da34c700d"
    },
    "2": {
        "98": "6eacd7343ae04237afd28afc0b92c59163ea159ccdac1ab9ff53f6dce11c30a5",
        "100": "1e77346f90e73ea893a568381ccefed9e0436d27c29dd92e97e216eb2d10ed70",
        "102": "bee32ba9ced06d8fbd95d7765732f43bf9df62364242d4df1d4026aae3ad3742",
        "104": "06e52c5160e42e1e79e078e373d31ce215b220ddf09204e953dcf7fdaeabe615"
    }
}
TAILRESPONSE = {
    "1": {
        "99": "c6a0a5f389662df49a513c063cf94d8e9ace558b83311d4d785305645e50da31",
        "101": "6b62d54aa326ec28ee2bf6dbdae517e4ecb1a877640bcf0e8aab64e3cb6c7be2",
        "103": "31d26216c2a8203f484b02d9040039cf3e5203f85cf4c4776cd57209b98553cd",
        "105": "1dd73f14277319b845e55c5212ce3fc222a982ebd9de9e0a2078c67a95da4313"
    },
    "2": {
        "98": "0ba623698d5b81efcdb802634640f4748f976fbdfa31c13832bbd83035cf2e08",
        "100": "19f60bdfa70533f966483cbff619ee277d60b7188e78c0ef9056fef46af6ac1e",
        "102": "df0797890ccc1b37d45117b0572437064bebf65d1faa88bd9fd1a420fcb2789e",
        "104": "098c5ce6f54a4c945658a9fdeaba7b9b78edf78499ef2ab513dc151660c16a41"
    }
}
TAILQ = {
    "1": {
        "99": "bcf0360b40943baaef7a9b865181865ee44f3263c58a5b3b98041c88b9f1e7c3",
        "101": "957fd2f5a222d3c3e95297cee475aa9600ed4f5cb202a01d3a6fbf05d9aeb44d",
        "103": "3eb120673b649e81892b59508148a4a128fc3a205e1ddc872726de71fdc1663b",
        "105": "662c8ddfccb15e37dd03d89684eca21b19ee3db43321fb5689cc65fd673c3af2"
    },
    "2": {
        "98": "223f6ced4c45c00e29f4f3a824ad0759da71bc1158d1aabde2bd514ee3b71f42",
        "100": "c3be7bc9240fab20ef7b36c76ede4588592a304ef8d23c6e5ece78a6dbaf55d4",
        "102": "c6754223be12f0e337e3ca4080b641e9af9f4626bbc1dc796f0c998751f96f7b",
        "104": "5f75b9325a61d2a0b1d091544d5ac79d6155c07e9c744a29e57aa2034b744027"
    }
}


def generate_one(source, trial, taillow, tailpole, tailresponse, tailq, out, j):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    s, n = int(sector), len(low)
    assert low == list(range(s, 2*n+s, 2))
    assert bank == list(range(2*n+s, 851, 2))
    assert j in [2*n+s+2*k for k in range(6, 10)] and bank[(j-(2*n+s))//2] == j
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
    for k in range(6, 10):
        generate_one(source, trial, taillow, tailpole, tailresponse, tailq, out, start+2*k)


if __name__ == "__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for arg in ("source", "trial", "taillow", "tailpole", "tailresponse", "tailq", "out"):
        ap.add_argument(arg,type=Path)
    a=ap.parse_args()
    generate(a.source,a.trial,a.taillow,a.tailpole,a.tailresponse,a.tailq,a.out)
