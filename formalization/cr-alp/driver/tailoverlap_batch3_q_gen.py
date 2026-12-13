#!/usr/bin/env python3
"""DR006-A2.2: original coincident-bank scalar q corrections for third four overlap modes per sector.

This attaches the frozen trial q vector to the original cmRow receiver.
The emitted candidate requires native kernel compilation and axiom audit.
"""
import argparse
import hashlib
import json
import sys
from pathlib import Path

from driver_gen import load
from polerow_gen import sha, PINS, TYPED, LOW
from tailcorr_gen import REPLICA

TRIAL = {
    "1": "c9600bedf9870c3e7a31a3dc1f0d9164fe077874837b310bb80d1a040d66522c",
    "2": "cf98e33aace7533f7412eeb3d9d95585eef98e6c988f3676cf749ca8ce998172",
}
OVERLAP_LOW = {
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
OVERLAP_CORR_GENERATOR_BLOB = "0f158744c52b2ab14e9be78cf976c99630e78e54"


def generate_one(source, root, typed, lowphysical, trial, overlaplow, out, j):
    sector, low, bank, data, digest = load(source)
    assert digest == PINS[sector]
    s, n = int(sector), len(low)
    idx = (j-(2*n+s))//2
    N = len(bank)
    assert low == list(range(s, 2*n+s, 2))
    assert bank == list(range(2*n+s, 851, 2)) and idx in range(10, 14) and bank[idx] == j
    assert len(data["q"]) == N
    p, F, side = f"S{s}", "evenFrame" if s == 1 else "oddFrame", "even" if s == 1 else "odd"
    e, t = "true" if s == 1 else "false", f"{p}TailOverlapLow{j}"
    manifest = json.loads((root / "manifest.json").read_bytes())
    assert manifest["source_sha256"] == digest and manifest["sector"] == sector
    assert manifest["slice"] == 1 and manifest["computation"]["unchecked_frequencies"] == 0
    for file in (f"{p}Bank.lean", f"{p}Values.lean", f"{p}Vectors.lean"):
        assert sha(root / file) == manifest["files_sha256"][file]
    for directory, file, expected in ((typed,f"{p}Typed.lean",TYPED[sector]),
      (lowphysical,f"{p}LowPhysical.lean",LOW[sector]),
      (trial,f"{p}Trial.lean",TRIAL[sector]),
      (overlaplow,f"{t}.lean",OVERLAP_LOW[sector][str(j)])):
        assert sha(directory / file) == expected, file
    rootmod = Path(__file__).resolve().parent.parent
    corr = (Path(__file__).resolve().parent / "tailoverlap_batch_corr_gen.py").read_bytes()
    assert hashlib.sha1(f"blob {len(corr)}\0".encode() + corr).hexdigest() == OVERLAP_CORR_GENERATOR_BLOB
    for file, expected in REPLICA.items():
        path = rootmod / ("pilot" if file == "pilot_gen.py" else "freq") / file
        assert sha(path) == expected, file
    sys.path[:0] = [str(rootmod / "freq"), str(rootmod / "pilot")]
    import pole_replica as replica
    import pilot_gen as pilot
    v, a, th, ok = replica.freq(s == 1, j)
    assert ok
    rs, cs, widest = 0, 0, 0
    for b, q in zip(bank, data["q"]):
        if b == j:
            continue
        bv, ba, bt, good = replica.freq(s == 1, b)
        assert good
        r, c = pilot.entry((bv, ba, bt), (v, a, th))
        widest = max(widest, r[1]-r[0], c[1]-c[0])
        rs += r[0]*q
        cs += c[0]*q
    assert widest <= 10**12
    name = f"{p}TailOverlapQ{j}"
    L = [
        f"import {p}Trial", f"import {t}", "import BankAdapter",
        "set_option maxRecDepth 200000", "set_option maxHeartbeats 0",
        "namespace CRALP.Driver",
        "open CRALP.Pilot CRALP.Freq CRALP.Short CRALP.Rows CRALP.Block CRALP.Assemble",
        f"def {name}Y (b : Fin {F}.N) : List Int := [{p}q.getD b.val 0]",
        f"theorem {name}Length : ∀ b : Fin {F}.N, ({name}Y b).length = 1 := by intro b; rfl",
        f"def {name}Is : List (Fin {F}.N) := (List.finRange {F}.N).filter (fun b => b.val ≠ {idx})",
        f"def {name}Dl : List (Fin {F}.N) := [(⟨{idx}, by decide⟩ : Fin {F}.N)]",
        f"theorem {name}Perm : ({name}Is ++ {name}Dl).Perm (List.finRange {F}.N) := by",
        "  decide +kernel",
        f"theorem {name}Diagonal : ∀ b ∈ {name}Dl, {F}.bank b = {j} := by",
        "  intro b hb",
        f"  have h : b = (⟨{idx}, by decide⟩ : Fin {F}.N) := by simpa [{name}Dl] using hb",
        "  subst b",
        "  rfl",
        f"def {name}Rs : List Int := [{rs}]",
        f"def {name}Cs : List Int := [{cs}]",
        f"theorem {name}Check : sameRow (contract (10^12) {p}v{j}",
        f"  ({name}Is.map fun b => ({p}typedFreq b, {name}Y b))",
        f"  (List.replicate 1 0) (List.replicate 1 0) true) {name}Rs {name}Cs = true := by",
        "  decide +kernel",
        f"theorem {name}Bank : BankIn {F} 1 {j} {name}Y {p}typedFreq {name}Is := by",
        f"  apply bankIn_of_boxes {F} 1 {j} {name}Y {p}typedFreq {name}Is {name}Length {p}typedBoxes",
        "  intro b hb",
        f"  have hb1 : b.val ≠ {idx} := by simpa using (List.mem_filter.mp hb).2",
        "  have hlt := b.isLt",
        f"  change (b : ℕ) < {N} at hlt",
        f"  change 2 * ((b : ℕ) + {n}) + {s} ≠ {j}",
        "  omega",
        f"theorem {name}Contract : contract (10^12) {p}v{j}",
        f"  ({name}Is.map fun b => ({p}typedFreq b, {name}Y b))",
        f"  (List.replicate 1 0) (List.replicate 1 0) true = ({name}Rs, {name}Cs, true) := by",
        f"  exact contract_of_sameRow _ _ _ _ _ _ _ {name}Check",
        f"def {name}Abs := absColumns {F} 1 {name}Y {name}Is",
        f"theorem {name}AbsSound : AbsB {F} 1 {name}Y {name}Is {name}Abs :=",
        f"  absColumns_sound {F} 1 {name}Y {name}Is",
        f"def {name}Kap := colSum 1 ((List.finRange {F}.N).map fun b =>",
        f"  (poleRatio {F} (bmB {e}) (lowMom {F}) (bankMom {F}) b, {name}Y b))",
        f"theorem {name}KapSound : KapIn {F} (K := 1) {name}Y {name}Kap :=",
        f"  {side}Kap 1 {name}Y {name}Length",
        f"def {name}C : List Box := cmRow (10^12) {name}Abs {name}Cs",
        f"  ({name}Dl.map fun b => ({t}Cd, {name}Y b)) {name}Kap",
        f"  ((List.finRange {F}.n).map (lowMom {F}))",
        f"  ((List.finRange {F}.n).map fun i => ({p}TailOverlapLow{j}Pair i).2.1) {t}Cp",
        f"theorem {name}CSound : VEncl 1 {name}C",
        f"    (fun k => rowv {F} (cE {e}) (yv {name}Y k) (some {j})) := by",
        f"  exact cmRow_sound {F} {name}Y (dl := {name}Dl) {name}Perm {name}Bank {name}Diagonal",
        f"    (by norm_num) {t}Boxes {name}AbsSound {name}Contract {t}Entries.2.1",
        f"    {name}KapSound (lowMom {F}) (fun i => ({p}TailOverlapLow{j}Pair i).2.1)",
        f"    (lowMom_sound {F} {side}LowOk) (fun i => ({p}TailOverlapLow{j}Sound i).1)",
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
      ("Length", "Perm", "Diagonal", "Check", "Bank", "Contract", "AbsSound", "KapSound", "CSound", "Link", "Sound")]
    out.mkdir(parents=True, exist_ok=True)
    dest=out / f"{name}.lean"
    if dest.exists(): raise FileExistsError(dest)
    dest.write_text("\n".join(L)+"\n")
    print(json.dumps(dict(sector=sector, frequency=j, input_sha256=digest,
      typed_sha256=TYPED[sector], lowphysical_sha256=LOW[sector],
      trial_sha256=TRIAL[sector], overlaplow_sha256=OVERLAP_LOW[sector][str(j)],
      source_sha256=sha(dest),
      max_entry_width=widest, q_correction_coefficients=1,
      response_coefficients=0, residual_coefficients=0,
      CR_ALP_admitted=False, status="SOURCE_ONLY"),sort_keys=True))


def generate(source, root, typed, lowphysical, trial, overlaplow, out):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    start = 2*len(low)+int(sector)
    assert bank == list(range(start, 851, 2))
    for k in range(10, 14):
        generate_one(source, root, typed, lowphysical, trial, overlaplow, out, start+2*k)


if __name__ == "__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for arg in ("source", "root", "typed", "lowphysical", "trial", "overlaplow", "out"):
        ap.add_argument(arg,type=Path)
    a=ap.parse_args()
    generate(a.source,a.root,a.typed,a.lowphysical,a.trial,a.overlaplow,a.out)
