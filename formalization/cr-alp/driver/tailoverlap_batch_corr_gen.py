#!/usr/bin/env python3
"""DR006-A2.2: four pending coincident-bank tail correction rows per sector.

Generated Lean is a candidate until native kernel compilation and axiom audit.
"""
import argparse
import json
import sys
from pathlib import Path

from driver_gen import box, literal, load
from polerow_gen import sha, PINS, LOW
from lowrow_gen import TYPED
from tailcorr_gen import REPLICA

OVERLAP_LOW = {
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


def generate_one(source, root, typed, lowphysical, overlaplow, out, j):
    sector, low, bank, data, digest = load(source)
    assert digest == PINS[sector]
    s, n, N = int(sector), len(low), len(bank)
    idx = (j-(2*n+s))//2
    assert low == list(range(s, 2*n+s, 2))
    assert bank == list(range(2*n+s, 851, 2)) and idx in range(2, 6) and bank[idx] == j
    assert len(data["Q"]) == N and all(len(q) == n for q in data["Q"])
    manifest = json.loads((root / "manifest.json").read_bytes())
    assert manifest["source_sha256"] == digest and manifest["sector"] == sector
    assert manifest["slice"] == 1 and manifest["computation"]["unchecked_frequencies"] == 0
    assert set(manifest["files_sha256"]) == {f.name for f in root.glob("*.lean")}
    for file, expected in manifest["files_sha256"].items():
        assert sha(root / file) == expected
    p, F, side = f"S{s}", "evenFrame" if s == 1 else "oddFrame", "even" if s == 1 else "odd"
    e, name = ("true" if s == 1 else "false"), f"S{s}TailOverlapCorr{j}"
    lowname = f"{p}TailOverlapLow{j}"
    assert sha(typed / f"{p}Typed.lean") == TYPED[sector]
    assert sha(lowphysical / f"{p}LowPhysical.lean") == LOW[sector]
    assert sha(overlaplow / f"{lowname}.lean") == OVERLAP_LOW[sector][str(j)]
    rootmod = Path(__file__).resolve().parent.parent
    for file, expected in REPLICA.items():
        path = rootmod / ("pilot" if file == "pilot_gen.py" else "freq") / file
        assert sha(path) == expected, file
    sys.path[:0] = [str(rootmod / "freq"), str(rootmod / "pilot")]
    import pole_replica as replica
    import pilot_gen as pilot
    v, a, th, ok = replica.freq(s == 1, j)
    assert ok
    rs, cs = [0]*n, [0]*n
    widest = 0
    for b, qrow in zip(bank, data["Q"]):
        if b == j:
            continue
        bv, ba, bt, good = replica.freq(s == 1, b)
        assert good
        r, c = pilot.entry((bv, ba, bt), (v, a, th))
        widest = max(widest, r[1]-r[0], c[1]-c[0])
        for k, qk in enumerate(qrow):
            rs[k] += r[0]*qk
            cs[k] += c[0]*qk
    assert widest <= 10**12, widest
    first = f"(⟨{idx}, by decide⟩ : Fin {F}.N)"
    iset = f"((List.finRange {F}.N).filter (fun b => b.val ≠ {idx}))"
    L = [
        f"import {p}Typed", f"import {p}LowPhysical", f"import {lowname}",
        "set_option maxRecDepth 200000", "set_option maxHeartbeats 0",
        "namespace CRALP.Driver",
        "open CRALP.Pilot CRALP.Freq CRALP.Short CRALP.Rows CRALP.Block CRALP.Assemble",
        f"def {name}Is : List (Fin {F}.N) := {iset}",
        f"def {name}Dl : List (Fin {F}.N) := [{first}]",
        f"theorem {name}Perm : ({name}Is ++ {name}Dl).Perm (List.finRange {F}.N) := by",
        "  decide +kernel",
        f"theorem {name}Diagonal : ∀ b ∈ {name}Dl, {F}.bank b = {j} := by",
        "  intro b hb",
        f"  have h : b = {first} := by simpa [{name}Dl] using hb",
        "  subst b",
        "  rfl",
        f"def {name}Rs : List Int := {literal(rs)}",
        f"def {name}Cs : List Int := {literal(cs)}",
        f"theorem {name}Check : sameRow (contract (10^12) {p}v{j}",
        f"    ({name}Is.map fun b => ({p}typedFreq b, {p}typedY b))",
        f"    (List.replicate {n} 0) (List.replicate {n} 0) true) {name}Rs {name}Cs = true := by",
        "  decide +kernel",
        f"theorem {name}Bank : BankIn {F} {n} {j} {p}typedY {p}typedFreq {name}Is := by",
        f"  apply bankIn_of_boxes {F} {n} {j} {p}typedY {p}typedFreq {name}Is {p}typedLength {p}typedBoxes",
        "  intro b hb",
        f"  have hb1 : b.val ≠ {idx} := by simpa using (List.mem_filter.mp hb).2",
        "  have hlt := b.isLt",
        f"  change (b : ℕ) < {N} at hlt",
        f"  change 2 * ((b : ℕ) + {n}) + {s} ≠ {j}",
        "  omega",
        f"theorem {name}Contract : contract (10^12) {p}v{j}",
        f"    ({name}Is.map fun b => ({p}typedFreq b, {p}typedY b))",
        f"    (List.replicate {n} 0) (List.replicate {n} 0) true = ({name}Rs, {name}Cs, true) := by",
        f"  exact contract_of_sameRow _ _ _ _ _ _ _ {name}Check",
        f"def {name}Abs := absColumns {F} {n} {p}typedY {name}Is",
        f"theorem {name}AbsSound : AbsB {F} {n} {p}typedY {name}Is {name}Abs :=",
        f"  absColumns_sound {F} {n} {p}typedY {name}Is",
        f"def {name}C : List Box := cmRow (10^12) {name}Abs {name}Cs",
        f"    ({name}Dl.map fun b => ({lowname}Cd, {p}typedY b)) {p}typedKap",
        f"    ((List.finRange {F}.n).map (lowMom {F}))",
        f"    ((List.finRange {F}.n).map fun i => ({lowname}Pair i).2.1) {lowname}Cp",
        f"theorem {name}Sound : VEncl {n} {name}C",
        f"    (fun k => rowv {F} (cE {e}) (yv {p}typedY k) (some {j})) := by",
        f"  exact cmRow_sound {F} {p}typedY (dl := {name}Dl) {name}Perm {name}Bank {name}Diagonal",
        f"    (by norm_num) {lowname}Boxes {name}AbsSound {name}Contract {lowname}Entries.2.1",
        f"    {p}typedKap_sound (lowMom {F}) (fun i => ({lowname}Pair i).2.1)",
        f"    (lowMom_sound {F} {side}LowOk) (fun i => ({lowname}Sound i).1)",
        f"    {lowname}Entries.2.2.2",
        "end CRALP.Driver",
    ]
    suffixes = ("Perm", "Diagonal", "Check", "Bank", "Contract", "AbsSound", "Sound")
    L += [f"#print axioms CRALP.Driver.{name}{suffix}" for suffix in suffixes]
    out.mkdir(parents=True, exist_ok=True)
    dest = out / f"{name}.lean"
    if dest.exists():
        raise FileExistsError(dest)
    dest.write_text("\n".join(L) + "\n")
    print(json.dumps(dict(sector=sector, frequency=j, input_sha256=digest,
        typed_sha256=TYPED[sector], lowphysical_sha256=LOW[sector],
        overlaplow_sha256=OVERLAP_LOW[sector][str(j)], source_sha256=sha(dest),
        max_entry_width=widest, correction_coefficients=n,
        overlap_bank_modes=1, response_coefficients=0, residual_coefficients=0,
        CR_ALP_admitted=False, status="SOURCE_ONLY"), sort_keys=True))


def generate(source, root, typed, lowphysical, overlaplow, out):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    start = 2*len(low)+int(sector)
    assert bank == list(range(start, 851, 2))
    for k in range(2, 6):
        generate_one(source, root, typed, lowphysical, overlaplow, out, start+2*k)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    for arg in ("source", "root", "typed", "lowphysical", "overlaplow", "out"):
        ap.add_argument(arg, type=Path)
    a = ap.parse_args()
    generate(a.source, a.root, a.typed, a.lowphysical, a.overlaplow, a.out)
