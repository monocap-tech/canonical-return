#!/usr/bin/env python3
"""Write FreqFarEval.lean: kernel evaluation of the far-tail constants against the replica.

  make_far_checks.py OUT
"""
import sys
from pathlib import Path
sys.dont_write_bytecode = True
import far_replica as R

B = lambda b: f"⟨{b[0]}, {b[1]}⟩"
checks = []
for e in (True, False):
    s = "true" if e else "false"
    for f in ("d0B", "dcB", "e2B", "logJB", "gam2B", "gam3B", "pr2B", "pr3B", "wbtB"):
        checks.append((f"{f}_{s}", f"{f} {s}", getattr(R, f)(e)))
    for n in R.PRIMES:
        for m in R.PRIMES:
            checks.append((f"kern_{s}_{n}_{m}", f"kernB {s} {n} {m}", R.kernB(e, n, m)))
for n in R.PRIMES:
    checks.append((f"sin_{n}", f"sinB {n}", R.sinB(n)))
    checks.append((f"cos_{n}", f"cosB {n}", R.cosB(n)))
text = "import FreqFarCore\n\nnamespace CRALP.Freq\nopen CRALP.Pilot\nset_option maxRecDepth 100000\n\n"
for name, expr, box in checks:
    text += f"theorem same_{name} : sameB ({expr}) {B(box)} = true := by decide +kernel\n"
text += "\nend CRALP.Freq\n"
(Path(sys.argv[1]) / "FreqFarEval.lean").write_text(text)
print(len(checks))
