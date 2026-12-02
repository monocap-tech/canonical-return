#!/usr/bin/env python3
"""DR005-B3: attach original pole rows to authenticated frozen Q columns."""
import argparse
import json
import re
from pathlib import Path
from driver_gen import load
from lowrow_gen import sha, PINS, TYPED

LOW = {
    "1": "11cee933f262a75b8186bed1425ec4093dcad57aedcfdcb85374a57a8dd2bb50",
    "2": "e5b1c5d250e72368264c5d73118a8b2e68b8f438e0d2d6b280e2a1bb5fe1c787",
}

def generate(source, root, typed, lowphysical, out):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    s = int(sector)
    p = f"S{s}"
    n = len(low)
    F = "evenFrame" if s == 1 else "oddFrame"
    e = "true" if s == 1 else "false"
    side = "even" if s == 1 else "odd"
    assert low == list(range(s, 2*n+s, 2))
    assert bank == list(range(2*n+s,851,2))
    assert sha(typed / f"{p}Typed.lean") == TYPED[sector]
    assert sha(lowphysical / f"{p}LowPhysical.lean") == LOW[sector]
    m = json.loads((root / "manifest.json").read_bytes())
    assert m["source_sha256"] == digest and m["sector"] == sector
    assert m["slice"] == 1 and m["mode_row_jobs"] == [[s]]
    assert m["computation"]["unchecked_frequencies"] == 0
    assert [j for g in m["frequency_jobs"] for j in g] == low + bank
    assert set(m["files_sha256"]) == {f.name for f in root.glob("*.lean")}
    for name, h in m["files_sha256"].items():
        assert sha(root / name) == h
    sources = "\n".join(f.read_text() for f in sorted(root.glob(f"{p}Freq[0-9][0-9][0-9].lean")))
    L = [f"import {p}LowPhysical", "import FreqPPSound",
         "set_option maxRecDepth 200000", "set_option maxHeartbeats 0",
         "namespace CRALP.Driver",
         "open CRALP.Pilot CRALP.Freq CRALP.Short CRALP.Rows CRALP.Assemble"]
    for j in low + bank:
        pattern = rf"theorem {p}freq{j} : CRALP\.Freq\.allCheck {e} {j} {p}v{j}\.v {p}v{j}\.a {p}v{j}\.t (⟨[^⟩]+⟩) (⟨[^⟩]+⟩) (⟨[^⟩]+⟩) (⟨[^⟩]+⟩) = true"
        hits = re.findall(pattern, sources)
        assert len(hits) == 1, j
        _, _, bp, cp = hits[0]
        L += [f"def {p}poleB{j} : Box := {bp}",
              f"def {p}poleC{j} : Box := {cp}",
              f"private theorem {p}mixed{j} : Encl {p}poleB{j} (bE {e} (some {j}) none) ∧ Encl {p}poleC{j} (cE {e} (some {j}) none) :=",
              f"  (all_sound {e} {j} (by norm_num) _ _ _ _ _ _ _ {p}freq{j}).2.2.2"]
    names = []
    for label, js, size, idx in [("Low", low, "n", "idx"), ("Bank", bank, "N", "bank")]:
        for kind, entry, proj in [("B", "bE", "1"), ("C", "cE", "2")]:
            name = f"{p}pole{label}{kind}"
            L += [f"def {name} (i : Fin {F}.{size}) : Box := [" +
                  ", ".join(f"{p}pole{kind}{j}" for j in js) + "].getD i.val ⟨0, 0⟩",
                  f"theorem {name}_sound (i : Fin {F}.{size}) : Encl ({name} i) ({entry} {e} (some ({F}.{idx} i)) none) := by",
                  "  fin_cases i"]
            L += [f"  · exact ({p}mixed{j}).{proj}" for j in js]
            names.append(f"pole{label}{kind}_sound")
    for kind, entry, pp in [("B", "bE", "bpp"), ("C", "cE", "cpp")]:
        L += [f"theorem {p}poleSelf{kind}_sound : Encl ({pp}B {e}) ({entry} {e} none none) := {pp}_sound {e}",
              f"def {p}physicalPole{kind} := poleRow {n} ((List.finRange {F}.N).map fun b => ({p}poleBank{kind} b, {p}typedY b)) {p}typedKap ((List.finRange {F}.n).map (lowMom {F})) ((List.finRange {F}.n).map {p}poleLow{kind}) ({pp}B {e})",
              f"theorem {p}physicalPole{kind}_sound : VEncl {n} {p}physicalPole{kind} (fun k => rowv {F} ({entry} {e}) (yv {p}typedY k) none) :=",
              f"  poleRow_sound {F} {p}typedY ({entry} {e}) {p}typedLength {p}poleBank{kind} {p}poleBank{kind}_sound {p}typedKap_sound (lowMom {F}) {p}poleLow{kind} (lowMom_sound {F} {side}LowOk) {p}poleLow{kind}_sound {p}poleSelf{kind}_sound"]
        names += [f"poleSelf{kind}_sound", f"physicalPole{kind}_sound"]
    L += ["end CRALP.Driver"] + [f"#print axioms CRALP.Driver.{p}{name}" for name in names]
    out.mkdir(parents=True, exist_ok=True)
    dest = out / f"{p}PolePhysical.lean"
    if dest.exists():
        raise FileExistsError(dest)
    dest.write_text("\n".join(L) + "\n")
    print(json.dumps(dict(sector=sector, input_sha256=digest, source_sha256=sha(dest),
                          typed_sha256=TYPED[sector], lowphysical_sha256=LOW[sector],
                          mixed_frequencies=len(low)+len(bank), declarations=names, status="SOURCE_ONLY")))

if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__)
    for arg in ("source", "root", "typed", "lowphysical", "out"):
        a.add_argument(arg, type=Path)
    args = a.parse_args()
    generate(args.source, args.root, args.typed, args.lowphysical, args.out)
