#!/usr/bin/env python3
"""Write the check modules: kernel evaluation of sample frequencies against the replica.

  make_checks.py OUT
"""
import sys
from pathlib import Path
import freq_replica as R

out = Path(sys.argv[1])
B = lambda b: f"⟨{b[0]}, {b[1]}⟩"
ONE = [(True, 1)]
BATCH = [(True, j) for j in (3, 5, 43, 87, 129, 255, 311, 399, 523, 607, 701, 849, 931, 1023, 1111, 1201,
                             1301, 1401, 1535, 1601, 1701, 1801, 1901, 2047)] \
      + [(False, j) for j in (2, 4, 524, 850, 1024, 1536, 2048, 2050)]


def module(name, cases):
    text = "import FreqCore\n\nnamespace CRALP.Freq\nopen CRALP.Pilot\nset_option maxRecDepth 100000\n\n"
    for e, j in cases:
        v, a, t, ok = R.freq(e, j)
        assert ok
        s = "true" if e else "false"
        text += (f"theorem chk_{s}_{j} : same (freqCalc {s} {j}) {B(v)}\n    {B(a)}\n    {B(t)} = true := by\n"
                 "  decide +kernel\n\n")
    text += "end CRALP.Freq\n"
    (out / (name + ".lean")).write_text(text)


module("FreqOne", ONE)
module("FreqBatch", BATCH)
(out / "FreqUse.lean").write_text("""import FreqSound
import FreqOne
import FreqBatch

/-! The checked sample frequencies have proven ranges. -/
namespace CRALP.Freq
open CRALP.Pilot

lemma ok_of_same {x : Freq × Bool} {v a t : Box} (h : same x v a t = true) : x.2 = true := by
  unfold same at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1

theorem boxes_first : Boxes true 1 (freqCalc true 1).1 :=
  freq_sound true 1 (by norm_num) (ok_of_same chk_true_1)

theorem boxes_last : Boxes true 2047 (freqCalc true 2047).1 :=
  freq_sound true 2047 (by norm_num) (ok_of_same chk_true_2047)

theorem boxes_odd : Boxes false 2050 (freqCalc false 2050).1 :=
  freq_sound false 2050 (by norm_num) (ok_of_same chk_false_2050)

end CRALP.Freq

#print axioms CRALP.Freq.boxes_first
#print axioms CRALP.Freq.boxes_last
#print axioms CRALP.Freq.boxes_odd
""")
print(len(ONE), len(BATCH))
