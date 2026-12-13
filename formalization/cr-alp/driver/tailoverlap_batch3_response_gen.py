#!/usr/bin/env python3
"""DR006-A2.2: original response rows for third four bank-tail overlap modes per sector.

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
TAILCORR = {
    "1": {
        "107": "a4289c1a9fde82ea84fb035ecb21d34b6493732348df13b7486c1a38a2a07fbb",
        "109": "170ae7b7cef5ff77c0cfe33326d1d2d0586471540c167cc173406e50b2a50a0e",
        "111": "9f1d8086dd4d2955baacfea12f59744b3b5c1519083655e28a98aab76f05c487",
        "113": "aa99ea5cb8f8d5ef577bc8e1af550235801a724c17c6228330540d0edcef1a40"
    },
    "2": {
        "106": "0b15abcf0e1a6405c18dd012d474a66fb9d74cde0a34d1d8ccbeab838cc840a5",
        "108": "e8c707cfe208d2b8f178c2a80cf25900815b7c37bf33458816733b18dbeb5200",
        "110": "ab91da8bb57a52fe44b89e44917159cc4618d9f267165f9e597bca8fee3f6136",
        "112": "3fd265342cda79ec6d8e9630586aea529275366965180e3b9acfafa4dea78bdd"
    }
}


def generate_one(source, typed, lowphysical, trial, taillow, tailpole, tailcorr, out, j):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    s, n = int(sector), len(low)
    assert low == list(range(s, 2*n+s, 2))
    assert bank == list(range(2*n+s, 851, 2))
    assert j in [2*n+s+2*k for k in range(10, 14)] and bank[(j-(2*n+s))//2] == j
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
    for k in range(10, 14):
        generate_one(source, typed, lowphysical, trial, taillow, tailpole, tailcorr, out, start+2*k)


if __name__ == "__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for arg in ("source", "typed", "lowphysical", "trial", "taillow", "tailpole", "tailcorr", "out"):
        ap.add_argument(arg,type=Path)
    a=ap.parse_args()
    generate(a.source,a.typed,a.lowphysical,a.trial,a.taillow,a.tailpole,a.tailcorr,a.out)
