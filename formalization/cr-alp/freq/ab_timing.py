#!/usr/bin/env python3
"""Time the same checks, on one machine, under three forms of multiply and divide.

  old     the form used by every run so far
  forced  every operand evaluated once
  signed  operands evaluated once, and only the two needed products or quotients computed
          when the signs decide them

All three give the same numbers (each check compares with the same literals). Core Lean only.

  ab_timing.py OUT
"""
import json, shutil, subprocess, sys, time
from pathlib import Path

H = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(H))
out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=True)
core = (H.parent / "pilot" / "PilotCore.lean").read_text()
a, b = core.index("def gmul (a b : Box) : Box :="), core.index("/-- Box of `2/a")
forced = core[a:b]
old = """def gmul (a b : Box) : Box :=
  ⟨fl (lo4 (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi)) gS,
   ce (hi4 (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi)) gS⟩
def gdiv (a b : Box) : Box :=
  ⟨lo4 (fl (a.lo*gS) b.lo) (fl (a.lo*gS) b.hi) (fl (a.hi*gS) b.lo) (fl (a.hi*gS) b.hi),
   hi4 (ce (a.lo*gS) b.lo) (ce (a.lo*gS) b.hi) (ce (a.hi*gS) b.lo) (ce (a.hi*gS) b.hi)⟩

"""
signed = """def gmul (a b : Box) : Box :=
  pforce a.lo fun al => pforce a.hi fun ah => pforce b.lo fun bl => pforce b.hi fun bh =>
  if 0 ≤ al ∧ al ≤ ah ∧ 0 ≤ bl ∧ bl ≤ bh then ⟨fl (al*bl) gS, ce (ah*bh) gS⟩
  else
    pforce (al*bl) fun p => pforce (al*bh) fun q => pforce (ah*bl) fun r => pforce (ah*bh) fun s =>
    ⟨fl (lo4 p q r s) gS, ce (hi4 p q r s) gS⟩
def gdiv (a b : Box) : Box :=
  pforce a.lo fun al => pforce a.hi fun ah => pforce b.lo fun bl => pforce b.hi fun bh =>
  pforce (al*gS) fun x => pforce (ah*gS) fun y =>
  if 0 < bl ∧ bl ≤ bh ∧ al ≤ ah then
    ⟨fl x (if 0 ≤ al then bh else bl), ce y (if 0 ≤ ah then bl else bh)⟩
  else
    ⟨lo4 (fl x bl) (fl x bh) (fl y bl) (fl y bh), hi4 (ce x bl) (ce x bh) (ce y bl) (ce y bh)⟩

"""
VARIANTS = {"old": old, "forced": forced, "signed": signed}

# write the benchmark files once, from the timing script, then keep every fourth frequency
gen = out / "gen"
src = (H / "all_timing.py").read_text()
src = src[: src.index('result = {"frequencies"')].replace("for e, j in BATCH:", "for e, j in BATCH[::4]:")
sys.argv = ["x", str(gen)]
exec(compile(src, "all_timing", "exec"), {"__file__": str(H / "all_timing.py"), "__name__": "gen"})

MODS = ["PilotCore", "FreqCore", "FreqDiagCore", "FreqPoleCore", "FreqAllCore",
        "Bench_freq", "Bench_diag", "Bench_pole", "Bench_all"]
result = {"frequencies": 8, "variants": {}}
bad = 0
for name, body in VARIANTS.items():
    d = out / name
    shutil.copytree(gen, d)
    (d / "PilotCore.lean").write_text(core[:a] + body + core[b:])
    r_ = result["variants"][name] = {}
    for mod in MODS:
        start = time.time()
        r = subprocess.run(f'LEAN_PATH="{d}" timeout 15m lean -R "{d}" -o "{d}/{mod}.olean" "{d}/{mod}.lean"',
                           shell=True, capture_output=True, text=True)
        r_[mod] = {"seconds": round(time.time() - start, 2), "exit": r.returncode}
        bad += r.returncode != 0
        print(name, mod, r_[mod], (r.stdout + r.stderr)[:1500], flush=True)
(out / "all-timing.json").write_text(json.dumps(result, indent=1) + "\n")
print(json.dumps(result))
sys.exit(1 if bad else 0)
