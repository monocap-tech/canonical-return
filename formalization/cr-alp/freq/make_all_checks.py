#!/usr/bin/env python3
"""Write the one-pass check modules: kernel evaluation of sample frequencies against the replica.

  make_all_checks.py OUT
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
    text = "import FreqAllCore\n\nnamespace CRALP.Freq\nopen CRALP.Pilot\nset_option maxRecDepth 100000\n\n"
    for e, j in cases:
        v, a, t, ok1 = R.freq(e, j)
        bd, cd, ok2 = R.diag(e, j)
        bp, cp, ok3 = R.pole(e, j)
        assert ok1 and ok2 and ok3
        s = "true" if e else "false"
        text += (f"theorem achk_{s}_{j} : allCheck {s} {j} {B(v)} {B(a)} {B(t)}\n    {B(bd)} {B(cd)}\n"
                 f"    {B(bp)} {B(cp)} = true := by\n  decide +kernel\n\n")
    text += "end CRALP.Freq\n"
    (out / (name + ".lean")).write_text(text)


module("FreqAllOne", ONE)
module("FreqAllBatch", BATCH)
v = lambda e, j: (R.freq(e, j), R.diag(e, j), R.pole(e, j))
use = """import FreqAllSound
import FreqAllOne
import FreqAllBatch

/-! The checked sample frequencies have proven ranges for all their quantities. -/
namespace CRALP.Freq
open CRALP.Pilot

"""
for name, e, j in (("all_first", True, 1), ("all_top", False, 2048)):
    f, d, p = v(e, j)
    s = "true" if e else "false"
    use += (f"theorem {name} :\n    Boxes {s} {j} ⟨{B(f[0])}, {B(f[1])}, {B(f[2])}⟩\n"
            f"      ∧ Encl {B(d[0])} (CRALP.Assemble.bE {s} (some {j}) (some {j}))\n"
            f"      ∧ Encl {B(d[1])} (CRALP.Assemble.cE {s} (some {j}) (some {j}))\n"
            f"      ∧ Encl {B(p[0])} (CRALP.Assemble.bE {s} (some {j}) none)\n"
            f"      ∧ Encl {B(p[1])} (CRALP.Assemble.cE {s} (some {j}) none) :=\n"
            f"  all_sound {s} {j} (by norm_num) _ _ _ _ _ _ _ achk_{s}_{j}\n\n")
use += "end CRALP.Freq\n\n#print axioms CRALP.Freq.all_first\n#print axioms CRALP.Freq.all_top\n"
(out / "FreqAllUse.lean").write_text(use)
print(len(ONE), len(BATCH))
