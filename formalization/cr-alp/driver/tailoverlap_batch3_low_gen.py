#!/usr/bin/env python3
"""DR006-A2.2: third four bank-tail overlap low-pair modes per sector."""
import argparse
import json
import re
from pathlib import Path
from driver_gen import load
from polerow_gen import sha, PINS, TYPED, LOW

def generate_one(source, root, typed, lowphysical, out, j):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    s, n = int(sector), len(low)
    assert low == list(range(s, 2*n+s, 2))
    assert bank == list(range(2*n+s, 851, 2))
    assert j in [2*n+s+2*k for k in range(10, 14)] and bank[(j-(2*n+s))//2] == j
    p, F = f"S{s}", "evenFrame" if s == 1 else "oddFrame"
    e = "true" if s == 1 else "false"
    assert sha(typed / f"{p}Typed.lean") == TYPED[sector]
    assert sha(lowphysical / f"{p}LowPhysical.lean") == LOW[sector]
    m = json.loads((root / "manifest.json").read_bytes())
    assert m["source_sha256"] == digest and m["sector"] == sector
    assert m["slice"] == 1 and m["computation"]["unchecked_frequencies"] == 0
    assert set(m["files_sha256"]) == {f.name for f in root.glob("*.lean")}
    for file, h in m["files_sha256"].items(): assert sha(root/file) == h
    sources = "\n".join(f.read_text() for f in sorted(root.glob(f"{p}Freq[0-9][0-9][0-9].lean")))
    pattern = rf"theorem {p}freq{j} : CRALP\.Freq\.allCheck {e} {j} {p}v{j}\.v {p}v{j}\.a {p}v{j}\.t (⟨[^⟩]+⟩) (⟨[^⟩]+⟩) (⟨[^⟩]+⟩) (⟨[^⟩]+⟩) = true"
    hits = re.findall(pattern, sources)
    assert len(hits) == 1
    name = f"{p}TailOverlapLow{j}"
    L = [f"import {p}LowPhysical", f"import {p}Typed",
      "set_option maxRecDepth 200000", "set_option maxHeartbeats 0",
      "namespace CRALP.Driver",
      "open CRALP.Pilot CRALP.Freq CRALP.Short CRALP.Rows CRALP.Block CRALP.Assemble"]
    for label, value in zip(("Bd","Cd","Bp","Cp"),hits[0]):
        L.append(f"def {name}{label} : Box := {value}")
    L += [
      f"theorem {name}Boxes : Boxes {e} {j} {p}v{j} :=",
      f"  (all_sound {e} {j} (by norm_num) _ _ _ _ _ _ _ {p}freq{j}).1",
      f"theorem {name}Entries :",
      f"    Encl {name}Bd (bE {e} (some {j}) (some {j}))",
      f"    ∧ Encl {name}Cd (cE {e} (some {j}) (some {j}))",
      f"    ∧ Encl {name}Bp (bE {e} (some {j}) none)",
      f"    ∧ Encl {name}Cp (cE {e} (some {j}) none) :=",
      f"  (all_sound {e} {j} (by norm_num) _ _ _ _ _ _ _ {p}freq{j}).2",
      f"def {name}Pair (i : Fin {F}.n) : Box × Box × Bool :=",
      f"  lowOne (10^12) {p}v{j} ({p}lowFreq i) false {name}Bd {name}Cd",
      f"theorem {name}Ok (i : Fin {F}.n) : ({name}Pair i).2.2 = true := by",
      "  fin_cases i <;> decide +kernel",
      f"theorem {name}Sound (i : Fin {F}.n) :",
      f"    Encl ({name}Pair i).2.1 (cE {e} (some ({F}.idx i)) (some {j}))",
      f"    ∧ Encl ({name}Pair i).1 (rxl {F} {j} i) := by",
      f"  have hij : {F}.idx i ≠ {j} := by",
      "    have hi := i.isLt",
      f"    change (i : ℕ) < {n} at hi",
      f"    change 2 * (i : ℕ) + {s} ≠ {j}",
      "    omega",
      f"  have run : {name}Pair i = (({name}Pair i).1, ({name}Pair i).2.1, true) :=",
      f"    Prod.ext rfl (Prod.ext rfl ({name}Ok i))",
      f"  have h := lowOne_sound {e} ({F}.idx i) {j} {name}Boxes ({p}lowFreq_sound i)",
      f"    (by simp [hij]) {name}Entries.1 {name}Entries.2.1 run",
      f"  change Encl ({name}Pair i).2.1 (cE {e} (some ({F}.idx i)) (some {j}))",
      f"    ∧ Encl ({name}Pair i).1 (CRALP.Block.rx {e} ({F}.idx i) {j})",
      "  exact ⟨h.1, h.2.2 hij⟩",
      "end CRALP.Driver"]
    L += [f"#print axioms CRALP.Driver.{name}{suffix}"
          for suffix in ("Boxes","Entries","Ok","Sound")]
    out.mkdir(parents=True, exist_ok=True)
    dest=out/f"{name}.lean"
    if dest.exists(): raise FileExistsError(dest)
    dest.write_text("\n".join(L)+"\n")
    print(json.dumps(dict(sector=sector,frequency=j,input_sha256=digest,
      typed_sha256=TYPED[sector],lowphysical_sha256=LOW[sector],
      source_sha256=sha(dest),low_pairs=n,overlap_bank_modes=1,
      response_coefficients=0,residual_coefficients=0,
      CR_ALP_admitted=False,status="SOURCE_ONLY"),sort_keys=True))

def generate(source, root, typed, lowphysical, out):
    sector, low, bank, _, digest = load(source)
    assert digest == PINS[sector]
    start = 2*len(low)+int(sector)
    assert bank == list(range(start, 851, 2))
    for k in range(10, 14):
        generate_one(source, root, typed, lowphysical, out, start+2*k)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for arg in ("source","root","typed","lowphysical","out"): ap.add_argument(arg,type=Path)
    a=ap.parse_args()
    generate(a.source,a.root,a.typed,a.lowphysical,a.out)
