#!/usr/bin/env python3
"""Write the diagonal check modules: kernel evaluation of sample frequencies against the replica.

  make_diag_checks.py OUT
"""
import sys
from pathlib import Path
sys.dont_write_bytecode = True
import diag_replica as R

out = Path(sys.argv[1])
B = lambda b: f"⟨{b[0]}, {b[1]}⟩"
ONE = [(True, 1)]
BATCH = [(True, j) for j in (3, 5, 43, 87, 89, 129, 255, 311, 399, 523, 607, 701, 785, 849)] \
      + [(False, j) for j in (2, 4, 44, 88, 90, 130, 256, 312, 400, 524, 608, 702, 786, 848)] \
      + [(True, 2047), (False, 2048), (True, 1023), (False, 1536)]


def module(name, cases):
    text = "import FreqDiagCore\n\nnamespace CRALP.Freq\nopen CRALP.Pilot\nset_option maxRecDepth 100000\n\n"
    for e, j in cases:
        b, c, ok = R.diag(e, j)
        assert ok
        s = "true" if e else "false"
        text += (f"theorem dchk_{s}_{j} : sameD (diagCalc {s} {j}) {B(b)}\n    {B(c)} = true := by\n"
                 "  decide +kernel\n\n")
    text += "end CRALP.Freq\n"
    (out / (name + ".lean")).write_text(text)


module("FreqDiagOne", ONE)
module("FreqDiagBatch", BATCH)
(out / "FreqDiagUse.lean").write_text("""import FreqDiagSound
import FreqDiagOne
import FreqDiagBatch

/-! The checked sample frequencies have proven diagonal ranges. -/
namespace CRALP.Freq
open CRALP.Pilot

lemma ok_of_sameD {x : Box × Box × Bool} {b c : Box} (h : sameD x b c = true) : x.2.2 = true := by
  unfold sameD at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1

theorem diag_first : Encl (diagCalc true 1).1 (CRALP.Assemble.bE true (some 1) (some 1))
    ∧ Encl (diagCalc true 1).2.1 (CRALP.Assemble.cE true (some 1) (some 1)) :=
  diag_sound true 1 (by norm_num) (ok_of_sameD dchk_true_1)

theorem diag_odd : Encl (diagCalc false 848).1 (CRALP.Assemble.bE false (some 848) (some 848))
    ∧ Encl (diagCalc false 848).2.1 (CRALP.Assemble.cE false (some 848) (some 848)) :=
  diag_sound false 848 (by norm_num) (ok_of_sameD dchk_false_848)

end CRALP.Freq

#print axioms CRALP.Freq.diag_first
#print axioms CRALP.Freq.diag_odd
""")
print(len(ONE), len(BATCH))
