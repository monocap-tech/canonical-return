#!/usr/bin/env python3
"""DR006-A2.2: original first bank-tail overlap response coefficients at 87/86.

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
    "1": "5ca58bb270c0f05338a5108ceb3ffd2ac670e5711c05649678af3238aa85e002",
    "2": "9f12e177f5fa2d2b026ec20667ec0a4858bc0e261939fd7d84f49d1577a10cf3",
}
TAILPOLE = {
    "1": "644828836c7df6977a5dada8e9e4bf0b387ce776a87c21b4cbf3382b5fe6b5db",
    "2": "8ccdbfb064ac73d56d6889f38e865f521dde256400f6f343e1cde34b1a4560f4",
}
TAILCORR = {
    "1": "a1468f936eded31fea7fed1dd3cca40bc2c5428dc39e74510425d33b761ff6cc",
    "2": "39440abbcfdc9a3ceac729d2d7b60a649c642463e24f5fb7e79469e8ef79fb27",
}


def generate(source, typed, lowphysical, trial, taillow, tailpole, tailcorr, out):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    s, n, j = int(sector), len(low), 2*len(low)+int(sector)
    assert low == list(range(s, 2*n+s, 2))
    assert bank == list(range(j, 851, 2)) and bank[0] == j
    p, F = f"S{s}", "evenFrame" if s == 1 else "oddFrame"
    e, side = "true" if s == 1 else "false", "even" if s == 1 else "odd"
    pins = [(typed, f"{p}Typed.lean", TYPED[sector]),
            (lowphysical, f"{p}LowPhysical.lean", LOW[sector]),
            (trial, f"{p}Trial.lean", TRIAL[sector]),
            (taillow, f"{p}TailOverlapLow{j}.lean", TAILLOW[sector]),
            (tailpole, f"{p}TailOverlapPole{j}.lean", TAILPOLE[sector]),
            (tailcorr, f"{p}TailOverlapCorr{j}.lean", TAILCORR[sector])]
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
