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

/- candidate cheaper forms, timed only -/
def gdivP (a b : Box) : Box := ⟨fl (a.lo * gS) b.hi, ce (a.hi * gS) b.lo⟩
def gmulP (a b : Box) : Box := ⟨fl (a.lo * b.lo) gS, ce (a.hi * b.hi) gS⟩

def shT (y y2 : Box) : Nat → Nat → Box → Box → Box → Box × Box × Box
  | 0, _, a, b, c => (a, b, c)
  | n+1, m, a, b, c =>
    forceB (gadd (ofQ ((4*(m:Int)+1)*(4*(m:Int)+1)) 16) y2) fun d =>
    forceB (gdiv (ofQ (4*(m:Int)+1) 4) d) fun t =>
    forceB (gdiv y d) fun s =>
    forceB (gadd a s) fun a' => forceB (gadd b t) fun b' =>
    forceB (gadd c (gsub (gmul t t) (gmul s s))) fun c' => shT y y2 n (m+1) a' b' c'

def shP (y y2 : Box) : Nat → Nat → Box → Box → Box → Box × Box × Box
  | 0, _, a, b, c => (a, b, c)
  | n+1, m, a, b, c =>
    forceB (gadd (ofQ ((4*(m:Int)+1)*(4*(m:Int)+1)) 16) y2) fun d =>
    forceB (gdivP (ofQ (4*(m:Int)+1) 4) d) fun t =>
    forceB (gdivP y d) fun s =>
    forceB (gadd a s) fun a' => forceB (gadd b t) fun b' =>
    forceB (gadd c (gsub (gmulP t t) (gmulP s s))) fun c' => shP y y2 n (m+1) a' b' c'

def divLoop (d : Box) : Nat → Box → Box
  | 0, acc => acc
  | n+1, acc => forceB (gadd acc (gdiv d d)) fun a => divLoop d n a

def divPLoop (d : Box) : Nat → Box → Box
  | 0, acc => acc
  | n+1, acc => forceB (gadd acc (gdivP d d)) fun a => divPLoop d n a

def mulLoop (d : Box) : Nat → Box → Box
  | 0, acc => acc
  | n+1, acc => forceB (gadd acc (gmul d d)) fun a => mulLoop d n a

def addLoop (d : Box) : Nat → Box → Box
  | 0, acc => acc
  | n+1, acc => forceB (gadd acc d) fun a => addLoop d n a

"""
V = "forceB (vB {j}) fun v => "
Y = V + "forceB (divN v 2) fun y => forceB (gmul y y) fun y2 => "
Z = "⟨0, 0⟩"
PARTS = {
    "shift": Y + "match shAll y y2 128 with | (a, b, c) => tB a && tB b && tB c",
    "shiftTail": Y + f"match shT y y2 128 0 {Z} {Z} {Z} with | (a, b, c) => tB a && tB b && tB c",
    "shiftPos": Y + f"match shP y y2 128 0 {Z} {Z} {Z} with | (a, b, c) => tB a && tB b && tB c",
    "div1280": Y + f"tB (divLoop y2 1280 {Z})",
    "divP1280": Y + f"tB (divPLoop y2 1280 {Z})",
    "mul1280": Y + f"tB (mulLoop y2 1280 {Z})",
    "add1280": Y + f"tB (addLoop y2 1280 {Z})",
    "trig7": V + "primeAll {s} v fun a b c o => o && tB a && tB b && tB c",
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
