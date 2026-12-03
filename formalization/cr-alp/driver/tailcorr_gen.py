#!/usr/bin/env python3
"""DR006-A2.2: original off-bank correction contraction at 851/852.

Generated Lean is a candidate until native kernel compilation and axiom audit.
"""
import argparse
import json
import sys
from pathlib import Path

from driver_gen import box, literal, load
from polerow_gen import sha, PINS, LOW
from lowrow_gen import TYPED

FREQ = {
    "1": "b7dc98216439294f97e5450d7f9af51a60cbb1d739dc600bad667474479bdbf6",
    "2": "83eab88a123f39ef78ec8b6bc557e2bbf25e1e3a364d428850023bb598d1b52b",
}
TAILLOW = {
    "1": "e2d4bf88ea0e3ef7f43f1c398e0915fb9981a07dc52afd188d9d56b3fc8940fc",
    "2": "b9b31305531d045f3293056c5d1b22d6f742a53f9f9253ad6af4bb9e0333fba1",
}
REPLICA = {
    "freq_replica.py": "8688e58b77ad0cde1c944e375a651090817acbe72755c366b45937bed1216f1b",
    "diag_replica.py": "6c5ebb8adb08bf22a4605784062d1ad16875653ebe16647682ef757d7cfbce22",
    "pole_replica.py": "4c4cc339a1e7ef831b6d6069d5f26083483a67fa20e3685754c09579d867c7dd",
    "pilot_gen.py": "f07a3c23e2a1774359551247d09d051b58ab7c2e",
}


def generate(source, root, typed, lowphysical, tailfreq, taillow, out):
    sector, low, bank, data, digest = load(source)
    assert digest == PINS[sector]
    s, n, N = int(sector), len(low), len(bank)
    j = 850 + s
    assert low == list(range(s, 2*n+s, 2))
    assert bank == list(range(2*n+s, 851, 2)) and j not in bank
    manifest = json.loads((root / "manifest.json").read_bytes())
    assert manifest["source_sha256"] == digest and manifest["sector"] == sector
    assert manifest["slice"] == 1 and manifest["mode_row_jobs"] == [[s]]
    assert manifest["computation"]["unchecked_frequencies"] == 0
    for file in (f"S{s}Bank.lean", f"S{s}Values.lean", f"S{s}Row{s}.lean"):
        assert sha(root / file) == manifest["files_sha256"][file]
    p, F, side = f"S{s}", "evenFrame" if s == 1 else "oddFrame", "even" if s == 1 else "odd"
    e, t = "true" if s == 1 else "false", f"S{s}TailFreq{j}"
    assert sha(typed / f"{p}Typed.lean") == TYPED[sector]
    assert sha(lowphysical / f"{p}LowPhysical.lean") == LOW[sector]
    assert sha(tailfreq / f"{t}.lean") == FREQ[sector]
    assert sha(taillow / f"{p}TailLow{j}.lean") == TAILLOW[sector]
    rootmod = Path(__file__).resolve().parent.parent
    for file, expected in REPLICA.items():
        path = rootmod / ("pilot" if file == "pilot_gen.py" else "freq") / file
        assert sha(path) == expected, (file, sha(path))
    sys.path[:0] = [str(rootmod / "freq"), str(rootmod / "pilot")]
    import pole_replica as replica
    import pilot_gen as pilot
    v, a, th, ok = replica.freq(s == 1, j)
    assert ok
    assert f"def {t} : Freq := ⟨{box(v)}, {box(a)}, {box(th)}⟩" in (tailfreq / f"{t}.lean").read_text()
    rs, cs = [0]*n, [0]*n
    widest = 0
    for b, qrow in zip(bank, data["Q"]):
        bv, ba, bt, good = replica.freq(s == 1, b)
        assert good
        r, c = pilot.entry((bv, ba, bt), (v, a, th))
        widest = max(widest, r[1]-r[0], c[1]-c[0])
        for k, qk in enumerate(qrow):
            rs[k] += r[0]*qk
            cs[k] += c[0]*qk
    assert widest <= 10**12, widest
    name = f"{p}TailCorr{j}"
    L = [
        f"import {p}Typed", f"import {p}LowPhysical", f"import {p}TailLow{j}",
        "set_option maxRecDepth 200000", "set_option maxHeartbeats 0",
        "namespace CRALP.Driver",
        "open CRALP.Pilot CRALP.Freq CRALP.Short CRALP.Rows CRALP.Block CRALP.Assemble",
        f"def {name}Rs : List Int := {literal(rs)}",
        f"def {name}Cs : List Int := {literal(cs)}",
        f"theorem {name}Check : sameRow (contract (10^12) {t} {p}off{s}",
        f"    (List.replicate {n} 0) (List.replicate {n} 0) true) {name}Rs {name}Cs = true := by",
        "  decide +kernel",
        f"theorem {name}Bank : BankIn {F} {n} {j} {p}typedY {p}typedFreq (List.finRange {F}.N) := by",
        f"  apply bankIn_of_boxes {F} {n} {j} {p}typedY {p}typedFreq (List.finRange {F}.N) {p}typedLength {p}typedBoxes",
        "  intro b _", "  have hb := b.isLt",
        f"  change (b : ℕ) < {N} at hb",
        f"  change 2 * ((b : ℕ) + {n}) + {s} ≠ {j}",
        "  omega",
        f"theorem {name}Contract : contract (10^12) {t}",
        f"    ((List.finRange {F}.N).map (fun b => ({p}typedFreq b, {p}typedY b)))",
        f"    (List.replicate {n} 0) (List.replicate {n} 0) true = ({name}Rs, {name}Cs, true) := by",
        f"  rw [{p}typedOrder]",
        f"  exact contract_of_sameRow _ _ _ _ _ _ _ {name}Check",
        f"def {name}C : List Box := cmRow (10^12) {p}typedAbs {name}Cs [] {p}typedKap",
        f"  ((List.finRange {F}.n).map (lowMom {F}))",
        f"  ((List.finRange {F}.n).map (fun i => ({p}TailLow{j}Pair i).2.1)) {t}_cp",
        f"theorem {name}Sound : VEncl {n} {name}C",
        f"    (fun k => rowv {F} (cE {e}) (yv {p}typedY k) (some {j})) := by",
        f"  exact cmRow_sound {F} {p}typedY (dl := []) (by simp) {name}Bank (by simp)",
        f"    (by norm_num) {t}Boxes {p}typedAbs_sound {name}Contract {t}Entries.2.1",
        f"    {p}typedKap_sound (lowMom {F}) (fun i => ({p}TailLow{j}Pair i).2.1)",
        f"    (lowMom_sound {F} {side}LowOk) (fun i => ({p}TailLow{j}Sound i).1)",
        f"    {t}Entries.2.2.2",
        "end CRALP.Driver",
    ]
    L += [f"#print axioms CRALP.Driver.{name}{suffix}" for suffix in ("Check", "Bank", "Contract", "Sound")]
    out.mkdir(parents=True, exist_ok=True)
    dest = out / f"{name}.lean"
    if dest.exists(): raise FileExistsError(dest)
    dest.write_text("\n".join(L) + "\n")
    print(json.dumps(dict(sector=sector, frequency=j, input_sha256=digest,
        typed_sha256=TYPED[sector], lowphysical_sha256=LOW[sector],
        tailfreq_sha256=FREQ[sector], taillow_sha256=TAILLOW[sector],
        source_sha256=sha(dest), max_entry_width=widest, correction_coefficients=n,
        response_coefficients=0, residual_coefficients=0, CR_ALP_admitted=False,
        status="SOURCE_ONLY"),sort_keys=True))


if __name__ == "__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for arg in ("source", "root", "typed", "lowphysical", "tailfreq", "taillow", "out"):
        ap.add_argument(arg,type=Path)
    a=ap.parse_args()
    generate(a.source,a.root,a.typed,a.lowphysical,a.tailfreq,a.taillow,a.out)
2f1dcdaec60cc15281f3b058de08d43ad34d2825
