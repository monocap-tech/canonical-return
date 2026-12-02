#!/usr/bin/env python3
"""DR005-B2: original response and correction rows for the first low mode.
Consume only the authenticated DR005-B1 typed module and DR004-B frequency sources.
Generated sources are disposable; successful kernel audits are required.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path
from driver_gen import load
from typed_gen import PINS

TYPED = {
    "1": "567ad50ae2ed417f8cbcd0a62e6a4e867f7bd1d5097a0164725252035094a2c0",
    "2": "851b100af1b90fcdd41822322d064d5d977225d8c6fb94a60e996e25d3188966",
}

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def generate(source, root, typed, out):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    s = int(sector)
    p = f"S{s}"
    n = len(low)
    F = "evenFrame" if s == 1 else "oddFrame"
    e = "true" if s == 1 else "false"
    side = "even" if s == 1 else "odd"
    assert low == list(range(s, 2*n+s, 2))
    assert sha(typed / f"{p}Typed.lean") == TYPED[sector]
    m = json.loads((root / "manifest.json").read_bytes())
    assert m["source_sha256"] == digest and m["sector"] == sector
    assert m["slice"] == 1 and m["mode_row_jobs"] == [[s]]
    assert m["computation"]["unchecked_frequencies"] == 0
    assert [j for g in m["frequency_jobs"] for j in g] == list(range(s,851,2))
    assert set(m["files_sha256"]) == {f.name for f in root.glob("*.lean")}
    for name, h in m["files_sha256"].items():
        assert sha(root / name) == h
    # Recover exactly the four literal boxes already certified by allCheck.
    # Do not recompute a different diagonal or mixed pole entry.
    pattern = rf"theorem {p}freq{s} : CRALP\.Freq\.allCheck {e} {s} {p}v{s}\.v {p}v{s}\.a {p}v{s}\.t (⟨[^⟩]+⟩) (⟨[^⟩]+⟩) (⟨[^⟩]+⟩) (⟨[^⟩]+⟩) = true"
    hits = [x for f in root.glob(f"{p}Freq[0-9][0-9][0-9].lean")
            for x in re.findall(pattern, f.read_text())]
    assert len(hits) == 1
    bd, cd, bp, cp = hits[0]
    L = [f"import {p}Typed",
         "set_option maxRecDepth 200000",
         "set_option maxHeartbeats 0",
         "namespace CRALP.Driver",
         "open Finset CRALP.Pilot CRALP.Freq CRALP.Short CRALP.Rows CRALP.Block CRALP.Assemble CRALP.Entries",
         "open scoped BigOperators",
         f"def {p}bd : Box := {bd}",
         f"def {p}cd : Box := {cd}",
         f"def {p}bp : Box := {bp}",
         f"def {p}cp : Box := {cp}",
         f"theorem {p}targetEntries : Encl {p}bd (bE {e} (some {s}) (some {s})) ∧ Encl {p}cd (cE {e} (some {s}) (some {s})) ∧ Encl {p}bp (bE {e} (some {s}) none) ∧ Encl {p}cp (cE {e} (some {s}) none) :=",
         f"  (all_sound {e} {s} (by norm_num) _ _ _ _ _ _ _ {p}freq{s}).2",
         f"def {p}m : Fin {F}.n := ⟨0, by decide⟩",
         f"def {p}lowFreq (i : Fin {F}.n) : Freq := [" + ", ".join(f"{p}v{j}" for j in low) + f"].getD i.val {p}v{s}",
         f"theorem {p}lowFreq_sound (i : Fin {F}.n) : Boxes {F}.even ({F}.idx i) ({p}lowFreq i) := by",
         "  fin_cases i"]
    for j in low:
        L.append(f"  · exact (all_sound {e} {j} (by norm_num) _ _ _ _ _ _ _ {p}freq{j}).1")
    L += [
        f"def {p}lowPair (i : Fin {F}.n) := lowOne (10^12) {p}v{s} ({p}lowFreq i) (decide ({F}.idx i = {s})) {p}bd {p}cd",
        f"theorem {p}lowPairOk : ∀ i : Fin {F}.n, ({p}lowPair i).2.2 = true := by",
        "  decide +kernel",
        f"def {p}lowC (i : Fin {F}.n) : Box := ({p}lowPair i).2.1",
        f"def {p}lowB (i : Fin {F}.n) : Box := if {F}.idx i = {s} then ({p}lowPair i).1 else gadd ({p}lowPair i).1 (sg2 {e} (gmul (lowMom {F} i) (lowMom {F} {p}m)))",
        f"theorem {p}lowPair_sound (i : Fin {F}.n) : Encl ({p}lowC i) (cE {e} (some ({F}.idx i)) (some {s})) ∧ Encl ({p}lowB i) (bE {e} (some ({F}.idx i)) (some {s})) := by",
        f"  have hrun : {p}lowPair i = (({p}lowPair i).1, ({p}lowPair i).2.1, true) := by",
        f"    conv_lhs => rw [← Prod.mk.eta ({p}lowPair i), ← Prod.mk.eta ({p}lowPair i).2]",
        f"    rw [{p}lowPairOk i]",
        f"  have h := lowOne_sound {e} ({F}.idx i) {s} {p}targetBox{s} ({p}lowFreq_sound i) (by simp) {p}targetEntries.1 {p}targetEntries.2.1 hrun",
        f"  refine ⟨h.1, ?_⟩",
        f"  unfold {p}lowB",
        f"  split_ifs with hi",
        "  · exact h.2.1 hi",
        f"  · have rank := sg2_sound {e} (encl_mul (lowMom_sound {F} {side}LowOk i) (lowMom_sound {F} {side}LowOk {p}m))",
        "    refine (show Encl _ _ from ?_)",
        f"    have hh := encl_add (h.2.2 hi) rank",
        f"    have eq : rx {e} ({F}.idx i) {s} + 2 * sg {e} * (cl {F} i * cl {F} {p}m) = bE {e} (some ({F}.idx i)) (some {s}) := by",
        "      unfold rx cl",
        f"      change bE {e} (some ({F}.idx i)) (some {s}) - 2 * sg {e} * CRALP.GammaSine.cm {e} ({F}.idx i) * CRALP.GammaSine.cm {e} {s} + 2 * sg {e} * (CRALP.GammaSine.cm {e} ({F}.idx i) * CRALP.GammaSine.cm {e} {s}) = _",
        "      ring",
        "    exact eq ▸ hh",
        f"def {p}cmY := colSum {n} ((List.finRange {F}.N).map fun b => (bankMom {F} b, {p}typedY b))",
        f"theorem {p}cmY_sound : VEncl {n} {p}cmY (fun k => ∑ b, cb {F} b * yv {p}typedY k b) := by",
        f"  have h := colSum_sound {n} {p}typedY {p}typedLength (bankMom {F}) (cb {F}) (List.finRange {F}.N) (fun b _ => bankMom_sound {F} {side}BankOk b)",
        "  simpa only [← Fin.sum_univ_def] using h",
        f"def {p}physicalC := cmRow (10^12) {p}typedAbs {p}cs{s} [] {p}typedKap ((List.finRange {F}.n).map (lowMom {F})) ((List.finRange {F}.n).map {p}lowC) {p}cp",
        f"def {p}physicalB := bmRow (10^12) {p}typedAbs {p}rs{s} {p}typedKap {p}cmY (sg2 {e} (lowMom {F} {p}m)) ((List.finRange {F}.n).map (lowMom {F})) ((List.finRange {F}.n).map {p}lowB) {p}bp",
        f"theorem {p}physicalC_sound : VEncl {n} {p}physicalC (fun k => rowv {F} (cE {e}) (yv {p}typedY k) (some {s})) := by",
        f"  exact cmRow_sound {F} {p}typedY (dl := []) (by simp) {p}typedBank (by simp) (by norm_num) {p}targetBox{s} {p}typedAbs_sound {p}typedContract {p}targetEntries.2.1 {p}typedKap_sound (lowMom {F}) {p}lowC (lowMom_sound {F} {side}LowOk) (fun i => ({p}lowPair_sound i).1) {p}targetEntries.2.2.2",
        f"theorem {p}physicalB_sound : VEncl {n} {p}physicalB (fun k => rowv {F} (bE {e}) (yv {p}typedY k) (some {s})) := by",
        f"  exact bmRow_sound {F} {p}typedY {p}m {p}typedBank (by norm_num) {p}targetBox{s} {p}typedAbs_sound {p}typedContract {p}typedKap_sound {p}cmY_sound (sg2_sound {e} (lowMom_sound {F} {side}LowOk {p}m)) (lowMom {F}) {p}lowB (lowMom_sound {F} {side}LowOk) (fun i => ({p}lowPair_sound i).2) {p}targetEntries.2.2.1",
        "end CRALP.Driver",
    ]
    names = ["targetEntries", "lowFreq_sound", "lowPairOk", "lowPair_sound",
             "cmY_sound", "physicalC_sound", "physicalB_sound"]
    L += [f"#print axioms CRALP.Driver.{p}{name}" for name in names]
    out.mkdir(parents=True, exist_ok=True)
    dest = out / f"{p}LowPhysical.lean"
    if dest.exists():
        raise FileExistsError(dest)
    dest.write_text("\n".join(L) + "\n")
    print(json.dumps(dict(sector=sector,input_sha256=digest,source_sha256=sha(dest),
                          typed_sha256=TYPED[sector],low_pairs=n,status="SOURCE_ONLY",
                          declarations=names)))

if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__)
    for arg in ("source", "root", "typed", "out"):
        a.add_argument(arg, type=Path)
    args = a.parse_args()
    generate(args.source, args.root, args.typed, args.out)
