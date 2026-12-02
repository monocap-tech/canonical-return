#!/usr/bin/env python3
"""DR005-B1: attach the unchanged complete-frequency pilot to fixed Fin frames.
Run after driver_gen --slice 1 --compute --freq-chunk 8.
The emitted Lean module is a candidate until kernel compilation succeeds.
"""
import argparse
import hashlib
import json
from pathlib import Path
from driver_gen import load, literal

PINS = {
    "1": "c92babc07824d677dcf24a4f197a47b73c19ea6b4d07f80ad95a6f7e9b558a48",
    "2": "ab36ab03de908f4b873107bc600fc39d0484aab866842bba7fffef1cbd4e5d92",
}

def generate(source, root, out):
    sector, low, bank, data, digest = load(source)
    s = int(sector)
    n, N = len(low), len(bank)
    assert digest == PINS[sector]
    assert low == list(range(s, 2*n+s, 2))
    assert bank == list(range(2*n+s, 851, 2))
    m = json.loads((root / "manifest.json").read_bytes())
    assert m["source_sha256"] == digest and m["sector"] == sector
    assert m["slice"] == 1 and m["mode_row_jobs"] == [[s]]
    assert m["computation"]["closed_row_sources"] == [s]
    assert m["computation"]["unchecked_frequencies"] == 0
    groups = m["frequency_jobs"]
    assert [j for group in groups for j in group] == list(range(s, 851, 2))
    assert set(m["files_sha256"]) == {p.name for p in root.glob("*.lean")}
    for name, sha in m["files_sha256"].items():
        assert hashlib.sha256((root / name).read_bytes()).hexdigest() == sha
    p = f"S{s}"
    F = "evenFrame" if s == 1 else "oddFrame"
    flag = "true" if s == 1 else "false"
    kap = "evenKap" if s == 1 else "oddKap"
    imports = ["import BankAdapter", "import PolePilot", f"import {p}Index",
               f"import {p}Vectors", f"import {p}RowClosed{s}"]
    imports += [f"import {p}Freq{i:03}" for i in range(len(groups))]
    L = imports + [
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 0",
        "namespace CRALP.Driver",
        "open CRALP.Pilot CRALP.Freq CRALP.Short CRALP.Rows CRALP.Block",
        f"def {p}typedY (b : Fin {F}.N) : List Int := "
        + "[" + ", ".join(f"{p}q{j}" for j in bank) + "].getD b.val []",
        f"def {p}typedFreq (b : Fin {F}.N) : Freq := "
        + "[" + ", ".join(f"{p}v{j}" for j in bank) + f"].getD b.val {p}v{s}",
        f"theorem {p}indexIdentity : (List.finRange {F}.n).map {F}.idx = {p}Low := by",
        "  decide +kernel",
        f"theorem {p}bankIdentity : (List.finRange {F}.N).map {F}.bank = {p}Bank := by",
        "  decide +kernel",
        f"theorem {p}typedLength : ∀ b : Fin {F}.N, ({p}typedY b).length = {n} := by",
        "  decide +kernel",
        f"theorem {p}typedOrder : (List.finRange {F}.N).map (fun b => ({p}typedFreq b, {p}typedY b)) = {p}off{s} := by",
        "  decide +kernel",
        f"theorem {p}typedBoxes (b : Fin {F}.N) : Boxes {F}.even ({F}.bank b) ({p}typedFreq b) := by",
        "  fin_cases b",
    ]
    for j in bank:
        L.append(f"  · exact (CRALP.Freq.all_sound {flag} {j} (by norm_num) _ _ _ _ _ _ _ {p}freq{j}).1")
    L += [
        f"theorem {p}typedBank : BankIn {F} {n} ({F}.idx ⟨0, by decide⟩) {p}typedY {p}typedFreq (List.finRange {F}.N) :=",
        f"  bankIn_of_boxes {F} {n} _ _ _ _ {p}typedLength {p}typedBoxes",
        f"    (fun b _ => {F}.bank_new b ⟨0, by decide⟩)",
        f"theorem {p}typedContract : contract (10^12) {p}v{s} ((List.finRange {F}.N).map (fun b => ({p}typedFreq b, {p}typedY b))) (List.replicate {n} 0) (List.replicate {n} 0) true = ({p}rs{s}, {p}cs{s}, true) := by",
        f"  rw [{p}typedOrder]",
        f"  exact contract_of_sameRow _ _ _ _ _ _ _ {p}row{s}",
        f"def {p}typedAbs := absColumns {F} {n} {p}typedY (List.finRange {F}.N)",
        f"theorem {p}typedAbs_sound : AbsB {F} {n} {p}typedY (List.finRange {F}.N) {p}typedAbs :=",
        f"  absColumns_sound {F} {n} {p}typedY (List.finRange {F}.N)",
        f"def {p}typedKap := colSum {n} ((List.finRange {F}.N).map fun b => (poleRatio {F} (bmB {F}.even) (lowMom {F}) (bankMom {F}) b, {p}typedY b))",
        f"theorem {p}typedKap_sound : KapIn {F} (K := {n}) {p}typedY {p}typedKap :=",
        f"  {kap} {n} {p}typedY {p}typedLength",
        "end CRALP.Driver",
    ]
    names = ["indexIdentity", "bankIdentity", "typedLength", "typedOrder", "typedBoxes",
             "typedBank", "typedContract", "typedAbs_sound", "typedKap_sound"]
    L += [f"#print axioms CRALP.Driver.{p}{name}" for name in names]
    out.mkdir(parents=True, exist_ok=True)
    dest = out / f"{p}Typed.lean"
    if dest.exists():
        raise FileExistsError(dest)
    dest.write_text("\n".join(L) + "\n")
    print(json.dumps({"sector": sector, "input_sha256": digest,
                      "source_sha256": hashlib.sha256(dest.read_bytes()).hexdigest(),
                      "source": dest.name, "declarations": names,
                      "status": "SOURCE_ONLY"}))

if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("source", type=Path)
    a.add_argument("root", type=Path)
    a.add_argument("out", type=Path)
    args = a.parse_args()
    generate(args.source, args.root, args.out)
