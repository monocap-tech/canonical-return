#!/usr/bin/env python3
"""DR006-A2.2: original off-bank response coefficients at 851/852.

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
    "1": "e2d4bf88ea0e3ef7f43f1c398e0915fb9981a07dc52afd188d9d56b3fc8940fc",
    "2": "b9b31305531d045f3293056c5d1b22d6f742a53f9f9253ad6af4bb9e0333fba1",
}
TAILPOLE = {
    "1": "328ecb934dbf7fd01c575fc482d1a351f6ff86a1d27f9b06e32aab48fd7b4e43",
    "2": "d03bc073fb8f69ff06842dc5e5a636f2b853c49f7986015c40381ecfa3069e6c",
}
TAILCORR = {
    "1": "dfd1b4dd372db9fd198fa546a3049a56006352d1faa7b575b910b8d6aeb50e7b",
    "2": "438b21dba7dd8eed2ab4bef797ad1dfb5178c1f70f489113fe01218359932ae8",
}


def generate(source, typed, lowphysical, trial, taillow, tailpole, tailcorr, out):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    s, n, j = int(sector), len(low), 850+int(sector)
    assert low == list(range(s, 2*n+s, 2))
    assert bank == list(range(2*n+s, 851, 2)) and j not in bank
    p, F = f"S{s}", "evenFrame" if s == 1 else "oddFrame"
    e, side = "true" if s == 1 else "false", "even" if s == 1 else "odd"
    pins = [(typed, f"{p}Typed.lean", TYPED[sector]),
            (lowphysical, f"{p}LowPhysical.lean", LOW[sector]),
            (trial, f"{p}Trial.lean", TRIAL[sector]),
            (taillow, f"{p}TailLow{j}.lean", TAILLOW[sector]),
            (tailpole, f"{p}TailPole{j}.lean", TAILPOLE[sector]),
            (tailcorr, f"{p}TailCorr{j}.lean", TAILCORR[sector])]
    for root, name, expected in pins:
        assert sha(root / name) == expected, (name, sha(root / name))
    name = f"{p}TailResponse{j}"
    L = [
        f"import {p}Trial", f"import {p}TailLow{j}",
        f"import {p}TailPole{j}", f"import {p}TailCorr{j}",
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
        f"  ({p}TailCorr{j}C).getD i.val ⟨0, 0⟩",
        f"theorem {name}CorrSound (i : Fin {F}.n) : Encl ({name}CorrAt i)",
        f"    (rowv {F} (cE {e}) (colQ {F} {name}Q i) (some {j})) := by",
        f"  rw [{name}Qcol]",
        f"  exact {p}TailCorr{j}Sound.2 i.val i.isLt",
        f"def {name}Z : List Box := zRow {p}TailPole{j}Response {p}TailPole{j}Cm",
        f"  ((List.finRange {F}.n).map fun i => ({p}TailLow{j}Pair i).1)",
        f"  ((List.finRange {F}.n).map {name}Pv)",
        f"  ((List.finRange {F}.n).map {name}CorrAt)",
        f"  ((List.finRange {F}.n).map fun i => {p}triallamBox.getD i.val ⟨0, 0⟩)",
        f"theorem {name}Sound (i : Fin {F}.n) : Encl ({name}Z.getD i.val ⟨0, 0⟩)",
        f"    (zent {F} {name}Q {p}triallamReal {j} i) := by",
        f"  exact zRow_sound {F} {name}Q {p}triallamReal {j} {name}Tail",
        f"    (fun i => ({p}TailLow{j}Pair i).1) {name}Pv {name}CorrAt",
        f"    (fun i => {p}triallamBox.getD i.val ⟨0, 0⟩)",
        f"    (fun i => ({p}TailLow{j}Sound i).2) {name}PvSound {name}CorrSound",
        f"    {p}triallamSound {p}TailPole{j}ResponseSound {p}TailPole{j}CmSound i",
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
        trial_sha256=TRIAL[sector], taillow_sha256=TAILLOW[sector],
        tailpole_sha256=TAILPOLE[sector], tailcorr_sha256=TAILCORR[sector],
        source_sha256=sha(dest), response_coefficients=n, residual_coefficients=0,
        CR_ALP_admitted=False, status="SOURCE_ONLY"), sort_keys=True))


if __name__ == "__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for arg in ("source", "typed", "lowphysical", "trial", "taillow", "tailpole", "tailcorr", "out"):
        ap.add_argument(arg,type=Path)
    a=ap.parse_args()
    generate(a.source,a.typed,a.lowphysical,a.trial,a.taillow,a.tailpole,a.tailcorr,a.out)
