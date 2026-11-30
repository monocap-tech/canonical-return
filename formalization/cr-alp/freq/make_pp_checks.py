#!/usr/bin/env python3
"""Write the pole-pole check modules: kernel evaluation of the four numbers against the replica.

  make_pp_checks.py OUT
"""
import sys
from pathlib import Path
sys.dont_write_bytecode = True
import pp_replica as R

out = Path(sys.argv[1])
B = lambda b: f"⟨{b[0]}, {b[1]}⟩"
text = "import FreqPPCore\n\nnamespace CRALP.Freq\nopen CRALP.Pilot\nset_option maxRecDepth 100000\n\n"
use = """import FreqPPSound
import FreqPPEval

/-! The four pole-pole entries, with explicit proven ranges. -/
namespace CRALP.Freq
open CRALP.Pilot

lemma eq_of_sameB {a b : Box} (h : sameB a b = true) : a = b := by
  unfold sameB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  cases a
  cases b
  simp_all

"""
names = []
for e in (True, False):
    s = "true" if e else "false"
    for kind, f, entry in (("b", R.bppB, "bE"), ("c", R.cppB, "cE")):
        box = f(e)
        lit = f"{kind}ppV_{s}"
        text += (f"def {lit} : Box := {B(box)}\n"
                 f"theorem {kind}ppchk_{s} : sameB ({kind}ppB {s}) {lit} = true := by decide +kernel\n\n")
        name = f"{kind}pp_value_{s}"
        names.append(name)
        use += (f"theorem {name} : Encl {lit} (CRALP.Assemble.{entry} {s} none none) := by\n"
                f"  rw [← eq_of_sameB {kind}ppchk_{s}]\n  exact {kind}pp_sound {s}\n\n")
text += "end CRALP.Freq\n"
use += "end CRALP.Freq\n\n" + "".join(f"#print axioms CRALP.Freq.{n}\n" for n in names)
(out / "FreqPPEval.lean").write_text(text)
(out / "FreqPPUse.lean").write_text(use)
print(len(names))
