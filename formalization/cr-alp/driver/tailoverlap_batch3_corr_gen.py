#!/usr/bin/env python3
"""DR006-A2.2: third four coincident-bank tail correction rows per sector.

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


def generate_one(source, root, typed, lowphysical, overlaplow, out, j):
    sector, low, bank, data, digest = load(source)
    assert digest == PINS[sector]
    s, n, N = int(sector), len(low), len(bank)
    idx = (j-(2*n+s))//2
    assert low == list(range(s, 2*n+s, 2))
    assert bank == list(range(2*n+s, 851, 2)) and idx in range(10, 14) and bank[idx] == j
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
    for k in range(10, 14):
        generate_one(source, root, typed, lowphysical, overlaplow, out, start+2*k)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    for arg in ("source", "root", "typed", "lowphysical", "overlaplow", "out"):
        ap.add_argument(arg, type=Path)
    a = ap.parse_args()
    generate(a.source, a.root, a.typed, a.lowphysical, a.overlaplow, a.out)
