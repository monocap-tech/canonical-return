#!/usr/bin/env python3
"""Write the pole-sine check modules: kernel evaluation of sample frequencies against the replica.

  make_pole_checks.py OUT
"""
import sys
from pathlib import Path
sys.dont_write_bytecode = True
import pole_replica as R

out = Path(sys.argv[1])
B = lambda b: f"⟨{b[0]}, {b[1]}⟩"
ONE = [(True, 1)]
BATCH = [(True, j) for j in (3, 5, 43, 87, 89, 129, 255, 311, 399, 523, 849, 1023, 1535, 2047)] \
      + [(False, j) for j in (2, 4, 44, 88, 90, 130, 256, 312, 400, 524, 848, 1024, 1536, 2048)] \
      + [(True, 701), (False, 702), (True, 1801), (False, 1802)]


def module(name, cases):
    text = "import FreqPoleCore\n\nnamespace CRALP.Freq\nopen CRALP.Pilot\nset_option maxRecDepth 100000\n\n"
    for e, j in cases:
        b, c, ok = R.pole(e, j)
        assert ok
        s = "true" if e else "false"
        text += (f"theorem pchk_{s}_{j} : sameD (poleCalc {s} {j}) {B(b)}\n    {B(c)} = true := by\n"
                 "  decide +kernel\n\n")
    text += "end CRALP.Freq\n"
    (out / (name + ".lean")).write_text(text)


module("FreqPoleOne", ONE)
module("FreqPoleBatch", BATCH)
(out / "FreqPoleUse.lean").write_text("""import FreqPoleSound
import FreqPoleOne
import FreqPoleBatch

/-! The checked sample frequencies have proven pole-sine ranges. -/
namespace CRALP.Freq
open CRALP.Pilot

lemma ok_of_sameP {x : Box × Box × Bool} {b c : Box} (h : sameD x b c = true) : x.2.2 = true := by
  unfold sameD at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1

theorem pole_first : Encl (poleCalc true 1).1 (CRALP.Assemble.bE true (some 1) none)
    ∧ Encl (poleCalc true 1).2.1 (CRALP.Assemble.cE true (some 1) none) :=
  pole_sound true 1 (by norm_num) (ok_of_sameP pchk_true_1)

theorem pole_top : Encl (poleCalc false 2048).1 (CRALP.Assemble.bE false (some 2048) none)
    ∧ Encl (poleCalc false 2048).2.1 (CRALP.Assemble.cE false (some 2048) none) :=
  pole_sound false 2048 (by norm_num) (ok_of_sameP pchk_false_2048)

end CRALP.Freq

#print axioms CRALP.Freq.pole_first
#print axioms CRALP.Freq.pole_top
""")
print(len(ONE), len(BATCH))
