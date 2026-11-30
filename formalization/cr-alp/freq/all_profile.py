#!/usr/bin/env python3
"""Time the parts of the one-pass frequency computation separately (core Lean only).

  all_profile.py OUT
"""
import json, shutil, subprocess, sys, time
from pathlib import Path

BATCH = [(True, j) for j in (3, 5, 43, 87, 89, 129, 255, 311, 399, 523, 849, 1023, 1535, 2047)] \
      + [(False, j) for j in (2, 4, 44, 88, 90, 130, 256, 312, 400, 524, 848, 1024, 1536, 2048)] \
      + [(True, 701), (False, 702), (True, 1801), (False, 1802)]
H = Path(__file__).resolve().parent
out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=True)
for p in (H.parent / "pilot" / "PilotCore.lean", H / "FreqCore.lean", H / "FreqDiagCore.lean",
          H / "FreqPoleCore.lean", H / "FreqAllCore.lean"):
    shutil.copy(p, out)

HEAD = """import FreqAllCore
namespace CRALP.Freq
open CRALP.Pilot
set_option maxRecDepth 100000

def tB (b : Box) : Bool := decide (b.lo ≤ b.hi)
def Q (v : Box) : Box :=
  match cmul ⟨gdiv (ofQ 513 4) (gadd (ofQ (513*513) 16) (gmul (divN v 2) (divN v 2))), ⟨0, 0⟩⟩
    ⟨ofQ 1 129, ⟨0, 0⟩⟩ with
  | ⟨qr, _⟩ => qr

"""
V = "forceB (vB {j}) fun v => "
Y = V + "forceB (divN v 2) fun y => forceB (gmul y y) fun y2 => "
PARTS = {
    "empty": V + "tB v",
    "trig7": V + "primeAll {s} v fun a b c o => o && tB a && tB b && tB c",
    "psi": V + "forceB (divN v 2) fun y => psiAll y fun a b c o p => o && p && tB a && tB b && tB c",
    "es": V + "forceB (gmul v v) fun v2 => match esAll v2 44 0 e1L ⟨0, 0⟩ ⟨0, 0⟩ with | (a, b) => tB a && tB b",
    "shift": Y + "match shAll y y2 128 with | (a, b, c) => tB a && tB b && tB c",
    "horner": V + "forceB (Q v) fun q => match horner ⟨q, q⟩ 24 0 with | ⟨a, b⟩ => tB a && tB b",
    "hornerG": V + "forceB (Q v) fun q => match hornerG bernB ⟨q, q⟩ 24 0 with | ⟨a, b⟩ => tB a && tB b",
    "arg": Y + "match argB y with | (a, o) => o && tB a",
    "ln": Y + "forceB (gadd (ofQ (513*513) 16) y2) fun N => match lnB N with | (a, o) => o && tB a",
    "dcap": V + "tB v && decide (0 < (dcapQ {j}).2)",
    "pole_tail": V + "forceB (gmul v v) fun v2 => tB (ecSB {s} v2)",
}
for name, body in PARTS.items():
    text = HEAD
    for e, j in BATCH:
        s = "true" if e else "false"
        text += f"theorem {name}_{s}_{j} : ({body.format(s=s, j=j)}) = true := by\n  decide +kernel\n"
    (out / f"P_{name}.lean").write_text(text + "end CRALP.Freq\n")
result = {"frequencies": len(BATCH), "seconds": {}, "exit": {}}
for mod in ["PilotCore", "FreqCore", "FreqDiagCore", "FreqPoleCore", "FreqAllCore"] + ["P_" + n for n in PARTS]:
    start = time.time()
    r = subprocess.run(f'LEAN_PATH="{out}" timeout 15m lean -R "{out}" -o "{out}/{mod}.olean" "{out}/{mod}.lean"',
                       shell=True, capture_output=True, text=True)
    result["seconds"][mod] = round(time.time() - start, 2)
    result["exit"][mod] = r.returncode
    print(mod, result["seconds"][mod], r.returncode, (r.stdout + r.stderr)[:2000], flush=True)
(out / "all-timing.json").write_text(json.dumps(result, indent=1) + "\n")
print(json.dumps(result))
sys.exit(0 if all(v == 0 for v in result["exit"].values()) else 1)
