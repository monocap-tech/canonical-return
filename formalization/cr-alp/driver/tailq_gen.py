#!/usr/bin/env python3
"""DR006-A2.2: original off-bank scalar q correction at 851/852.

This attaches the frozen trial q vector to the original cmRow receiver.
The emitted candidate requires native kernel compilation and axiom audit.
"""
import argparse
import json
import sys
from pathlib import Path

from driver_gen import box, load
from polerow_gen import sha, PINS, TYPED, LOW
from tailcorr_gen import REPLICA

TRIAL = {
    "1": "c9600bedf9870c3e7a31a3dc1f0d9164fe077874837b310bb80d1a040d66522c",
    "2": "cf98e33aace7533f7412eeb3d9d95585eef98e6c988f3676cf749ca8ce998172",
}
TAILFREQ = {
    "1": "b7dc98216439294f97e5450d7f9af51a60cbb1d739dc600bad667474479bdbf6",
    "2": "83eab88a123f39ef78ec8b6bc557e2bbf25e1e3a364d428850023bb598d1b52b",
}
TAILLOW = {
    "1": "e2d4bf88ea0e3ef7f43f1c398e0915fb9981a07dc52afd188d9d56b3fc8940fc",
    "2": "b9b31305531d045f3293056c5d1b22d6f742a53f9f9253ad6af4bb9e0333fba1",
}
TAILCORR_GENERATOR = "258e0f2cf32b40b0557314521f2f39cc46781cc351cd8871264bf95efa64ae97"


def generate(source, root, typed, lowphysical, trial, tailfreq, taillow, out):
    sector, low, bank, data, digest = load(source)
    assert digest == PINS[sector]
    s, n, j = int(sector), len(low), 850+int(sector)
    N = len(bank)
    assert low == list(range(s, 2*n+s, 2))
    assert bank == list(range(2*n+s, 851, 2)) and j not in bank
    p, F, side = f"S{s}", "evenFrame" if s == 1 else "oddFrame", "even" if s == 1 else "odd"
    e, t = "true" if s == 1 else "false", f"{p}TailFreq{j}"
    manifest = json.loads((root / "manifest.json").read_bytes())
    assert manifest["source_sha256"] == digest and manifest["sector"] == sector
    assert manifest["slice"] == 1 and manifest["computation"]["unchecked_frequencies"] == 0
    for file in (f"{p}Bank.lean", f"{p}Values.lean", f"{p}Vectors.lean"):
        assert sha(root / file) == manifest["files_sha256"][file]
    for directory, file, expected in ((typed,f"{p}Typed.lean",TYPED[sector]),
      (lowphysical,f"{p}LowPhysical.lean",LOW[sector]),
      (trial,f"{p}Trial.lean",TRIAL[sector]),
      (tailfreq,f"{t}.lean",TAILFREQ[sector]),
      (taillow,f"{p}TailLow{j}.lean",TAILLOW[sector])):
        assert sha(directory / file) == expected, file
    rootmod = Path(__file__).resolve().parent.parent
    assert sha(Path(__file__).resolve().parent / "tailcorr_gen.py") == TAILCORR_GENERATOR
    for file, expected in REPLICA.items():
        path = rootmod / ("pilot" if file == "pilot_gen.py" else "freq") / file
        assert sha(path) == expected, file
    sys.path[:0] = [str(rootmod / "freq"), str(rootmod / "pilot")]
    import pole_replica as replica
    import pilot_gen as pilot
    v, a, th, ok = replica.freq(s == 1, j)
    assert ok
    assert f"def {t} : Freq := ⟨{box(v)}, {box(a)}, {box(th)}⟩" in (tailfreq / f"{t}.lean").read_text()
    rs, cs, widest = 0, 0, 0
    for b, q in zip(bank, data["q"]):
        bv, ba, bt, good = replica.freq(s == 1, b)
        assert good
        r, c = pilot.entry((bv, ba, bt), (v, a, th))
        widest = max(widest, r[1]-r[0], c[1]-c[0])
        rs += r[0]*q
        cs += c[0]*q
    assert widest <= 10**12
    name = f"{p}TailQ{j}"
    L = [
        f"import {p}Trial", f"import {p}TailLow{j}", "import BankAdapter",
        "set_option maxRecDepth 200000", "set_option maxHeartbeats 0",
        "namespace CRALP.Driver",
        "open CRALP.Pilot CRALP.Freq CRALP.Short CRALP.Rows CRALP.Block CRALP.Assemble",
        f"def {name}Y (b : Fin {F}.N) : List Int := [{p}q.getD b.val 0]",
        f"theorem {name}Length : ∀ b : Fin {F}.N, ({name}Y b).length = 1 := by intro b; rfl",
        f"def {name}Rs : List Int := [{rs}]",
        f"def {name}Cs : List Int := [{cs}]",
        f"theorem {name}Check : sameRow (contract (10^12) {t}",
        f"  ((List.finRange {F}.N).map fun b => ({p}typedFreq b, {name}Y b))",
        f"  (List.replicate 1 0) (List.replicate 1 0) true) {name}Rs {name}Cs = true := by",
        "  decide +kernel",
        f"theorem {name}Bank : BankIn {F} 1 {j} {name}Y {p}typedFreq (List.finRange {F}.N) := by",
        f"  apply bankIn_of_boxes {F} 1 {j} {name}Y {p}typedFreq (List.finRange {F}.N) {name}Length {p}typedBoxes",
        "  intro b _", "  have hb := b.isLt",
        f"  change (b : ℕ) < {N} at hb",
        f"  change 2 * ((b : ℕ) + {n}) + {s} ≠ {j}",
        "  omega",
        f"theorem {name}Contract : contract (10^12) {t}",
        f"  ((List.finRange {F}.N).map fun b => ({p}typedFreq b, {name}Y b))",
        f"  (List.replicate 1 0) (List.replicate 1 0) true = ({name}Rs, {name}Cs, true) := by",
        f"  exact contract_of_sameRow _ _ _ _ _ _ _ {name}Check",
        f"def {name}Abs := absColumns {F} 1 {name}Y (List.finRange {F}.N)",
        f"theorem {name}AbsSound : AbsB {F} 1 {name}Y (List.finRange {F}.N) {name}Abs :=",
        f"  absColumns_sound {F} 1 {name}Y (List.finRange {F}.N)",
        f"def {name}Kap := colSum 1 ((List.finRange {F}.N).map fun b =>",
        f"  (poleRatio {F} (bmB {e}) (lowMom {F}) (bankMom {F}) b, {name}Y b))",
        f"theorem {name}KapSound : KapIn {F} (K := 1) {name}Y {name}Kap :=",
        f"  {side}Kap 1 {name}Y {name}Length",
        f"def {name}C : List Box := cmRow (10^12) {name}Abs {name}Cs [] {name}Kap",
        f"  ((List.finRange {F}.n).map (lowMom {F}))",
        f"  ((List.finRange {F}.n).map fun i => ({p}TailLow{j}Pair i).2.1) {t}_cp",
        f"theorem {name}CSound : VEncl 1 {name}C",
        f"    (fun k => rowv {F} (cE {e}) (yv {name}Y k) (some {j})) := by",
        f"  exact cmRow_sound {F} {name}Y (dl := []) (by simp) {name}Bank (by simp)",
        f"    (by norm_num) {t}Boxes {name}AbsSound {name}Contract {t}Entries.2.1",
        f"    {name}KapSound (lowMom {F}) (fun i => ({p}TailLow{j}Pair i).2.1)",
        f"    (lowMom_sound {F} {side}LowOk) (fun i => ({p}TailLow{j}Sound i).1)",
        f"    {t}Entries.2.2.2",
        f"noncomputable def {name}Real (b : Fin {F}.N) : ℝ := ({p}q.getD b.val 0 : ℝ) / gS",
        f"theorem {name}Link : yv {name}Y 0 = {name}Real := rfl",
        f"theorem {name}Sound : Encl ({name}C.getD 0 ⟨0, 0⟩)",
        f"    (rowv {F} (cE {e}) {name}Real (some {j})) := by",
        f"  rw [← {name}Link]",
        f"  exact {name}CSound.2 0 (by norm_num)",
        "end CRALP.Driver",
    ]
    L += [f"#print axioms CRALP.Driver.{name}{suffix}" for suffix in
      ("Length", "Check", "Bank", "Contract", "AbsSound", "KapSound", "CSound", "Link", "Sound")]
    out.mkdir(parents=True, exist_ok=True)
    dest=out / f"{name}.lean"
    if dest.exists(): raise FileExistsError(dest)
    dest.write_text("\n".join(L)+"\n")
    print(json.dumps(dict(sector=sector, frequency=j, input_sha256=digest,
      typed_sha256=TYPED[sector], lowphysical_sha256=LOW[sector],
      trial_sha256=TRIAL[sector], tailfreq_sha256=TAILFREQ[sector],
      taillow_sha256=TAILLOW[sector], source_sha256=sha(dest),
      max_entry_width=widest, q_correction_coefficients=1,
      response_coefficients=0, residual_coefficients=0,
      CR_ALP_admitted=False, status="SOURCE_ONLY"),sort_keys=True))


if __name__ == "__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for arg in ("source", "root", "typed", "lowphysical", "trial", "tailfreq", "taillow", "out"):
        ap.add_argument(arg,type=Path)
    a=ap.parse_args()
    generate(a.source,a.root,a.typed,a.lowphysical,a.trial,a.tailfreq,a.taillow,a.out)
