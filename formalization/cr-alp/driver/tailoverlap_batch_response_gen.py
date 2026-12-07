#!/usr/bin/env python3
"""DR006-A2.2: original response rows for four pending bank-tail overlap modes per sector.

Emitted soundness declarations are candidates until native Lean and axiom audit.
"""
import argparse
import json
from pathlib import Path

from driver_gen import load
from polerow_gen import sha, PINS, TYPED, LOW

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
TAILCORR = {
    "1": {
        "91": "bc1f6b41f6d30aa10f65755fef9b6e88024c89200f948ac53ffbfa3f7cc05df3",
        "93": "0e05b18d630af565b04eb2df0be87c6350764c4c1d4b368f628b6e279f345361",
        "95": "52958cc75d2899b539c5725af88eab914552c885ff111b4966f3f0b0618e87e4",
        "97": "90386da7c0d959bb0a8ed26fffff25104a0a6589ca32cfd7f1dd0859a6786c2d"
    },
    "2": {
        "90": "1c0316fd0a9404cb696b49695e14c7cdfb26abc67b6948f98bf999b305d35ca8",
        "92": "6c648ca0c81a48d2f3d0683c42b0fc463d1d5f5a10322f6274271a58884630d3",
        "94": "5bdb852f2c3f2e6b1eaf3b9face8c29274882ebb8c8dbf657756e49edbeef09d",
        "96": "4855475e5c6227907f100d22682e25f1c29de68bb58265b4214da683b2ff947e"
    }
}


def generate_one(source, typed, lowphysical, trial, taillow, tailpole, tailcorr, out, j):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    s, n = int(sector), len(low)
    assert low == list(range(s, 2*n+s, 2))
    assert bank == list(range(2*n+s, 851, 2))
    assert j in [2*n+s+2*k for k in range(2, 6)] and bank[(j-(2*n+s))//2] == j
    p, F = f"S{s}", "evenFrame" if s == 1 else "oddFrame"
    e, side = "true" if s == 1 else "false", "even" if s == 1 else "odd"
    pins = [(typed, f"{p}Typed.lean", TYPED[sector]),
            (lowphysical, f"{p}LowPhysical.lean", LOW[sector]),
            (trial, f"{p}Trial.lean", TRIAL[sector]),
            (taillow, f"{p}TailOverlapLow{j}.lean", TAILLOW[sector][str(j)]),
            (tailpole, f"{p}TailOverlapPole{j}.lean", TAILPOLE[sector][str(j)]),
            (tailcorr, f"{p}TailOverlapCorr{j}.lean", TAILCORR[sector][str(j)])]
    for root, name, expected in pins:
        assert sha(root / name) == expected, (name, sha(root / name))
    name = f"{p}TailOverlapResponse{j}"
    L = [
        f"import {p}Trial", f"import {p}TailOverlapLow{j}",
        f"import {p}TailOverlapPole{j}", f"import {p}TailOverlapCorr{j}",
        "set_option maxRecDepth 200000", "set_option maxHeartbeats 0",
        "namespace CRALP.Driver",
        "open CRALP.Pilot CRALP.Freq CRALP.Short CRALP.Rows CRALP.Block CRALP.Assemble CRALP.Represent CRALP.Checks",
        f"noncomputable def {name}Q : Matrix (Fin {F}.N) (Fin {F}.n) ℝ :=",
        f"  fun b i => (({p}typedY b).getD i.val 0 : ℝ) / gS",
        f"theorem {name}Qcol (i : Fin {F}.n) :",
        f"    colQ {F} {name}Q i = yv {p}typedY i.val := rfl",
        f"theorem {name}Tail : Tl {F} {j} := by",
        "  refine ⟨by norm_num, ?_, ?_⟩",
        f"  · change -((-1 : ℝ) ^ {j}) = ({1 if s == 1 else -1} : ℝ)",
        "    norm_num",
        "  · intro i",
        "    have hi := i.isLt",
        f"    change (i : ℕ) < {n} at hi",
        f"    change {j} ≠ 2 * (i : ℕ) + {s}",
        "    omega",
        f"theorem {name}BmPos : 0 < (bmB {e}).lo := by decide +kernel",
        f"def {name}Pv (i : Fin {F}.n) : Box := gneg (gdiv (lowMom {F} i) (bmB {e}))",
        f"theorem {name}PvSound (i : Fin {F}.n) : Encl ({name}Pv i) (pv {F} i) := by",
        f"  exact encl_neg (encl_divP (lowMom_sound {F} {side}LowOk i)",
        f"    (CRALP.Freq.encl_bm {e}) {name}BmPos)",
        f"def {name}CorrAt (i : Fin {F}.n) : Box :=",
        f"  ({p}TailOverlapCorr{j}C).getD i.val ⟨0, 0⟩",
        f"theorem {name}CorrSound (i : Fin {F}.n) : Encl ({name}CorrAt i)",
        f"    (rowv {F} (cE {e}) (colQ {F} {name}Q i) (some {j})) := by",
        f"  rw [{name}Qcol]",
        f"  exact {p}TailOverlapCorr{j}Sound.2 i.val i.isLt",
        f"def {name}Z : List Box := zRow {p}TailOverlapPole{j}Response {p}TailOverlapPole{j}Cm",
        f"  ((List.finRange {F}.n).map fun i => ({p}TailOverlapLow{j}Pair i).1)",
        f"  ((List.finRange {F}.n).map {name}Pv)",
        f"  ((List.finRange {F}.n).map {name}CorrAt)",
        f"  ((List.finRange {F}.n).map fun i => {p}triallamBox.getD i.val ⟨0, 0⟩)",
        f"theorem {name}Sound (i : Fin {F}.n) : Encl ({name}Z.getD i.val ⟨0, 0⟩)",
        f"    (zent {F} {name}Q {p}triallamReal {j} i) := by",
        f"  exact zRow_sound {F} {name}Q {p}triallamReal {j} {name}Tail",
        f"    (fun i => ({p}TailOverlapLow{j}Pair i).1) {name}Pv {name}CorrAt",
        f"    (fun i => {p}triallamBox.getD i.val ⟨0, 0⟩)",
        f"    (fun i => ({p}TailOverlapLow{j}Sound i).2) {name}PvSound {name}CorrSound",
        f"    {p}triallamSound {p}TailOverlapPole{j}ResponseSound {p}TailOverlapPole{j}CmSound i",
        "end CRALP.Driver",
    ]
    L += [f"#print axioms CRALP.Driver.{name}{suffix}"
          for suffix in ("Qcol", "Tail", "BmPos", "PvSound", "CorrSound", "Sound")]
    out.mkdir(parents=True, exist_ok=True)
    dest = out / f"{name}.lean"
    if dest.exists(): raise FileExistsError(dest)
    dest.write_text("\n".join(L) + "\n")
    print(json.dumps(dict(sector=sector, frequency=j, input_sha256=digest,
        typed_sha256=TYPED[sector], lowphysical_sha256=LOW[sector],
        trial_sha256=TRIAL[sector], taillow_sha256=TAILLOW[sector][str(j)],
        tailpole_sha256=TAILPOLE[sector][str(j)], tailcorr_sha256=TAILCORR[sector][str(j)],
        source_sha256=sha(dest), response_coefficients=n, residual_coefficients=0,
        CR_ALP_admitted=False, status="SOURCE_ONLY"), sort_keys=True))


def generate(source, typed, lowphysical, trial, taillow, tailpole, tailcorr, out):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    start = 2*len(low)+int(sector)
    assert bank == list(range(start, 851, 2))
    for k in range(2, 6):
        generate_one(source, typed, lowphysical, trial, taillow, tailpole, tailcorr, out, start+2*k)


if __name__ == "__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for arg in ("source", "typed", "lowphysical", "trial", "taillow", "tailpole", "tailcorr", "out"):
        ap.add_argument(arg,type=Path)
    a=ap.parse_args()
    generate(a.source,a.typed,a.lowphysical,a.trial,a.taillow,a.tailpole,a.tailcorr,a.out)
