#!/usr/bin/env python3
"""Time one-pass against separate per-frequency checks on sample frequencies (core Lean only).

  all_timing.py OUT
"""
import json, shutil, subprocess, sys, time
from pathlib import Path
sys.dont_write_bytecode = True
import pole_replica as R

BATCH = [(True, j) for j in (3, 5, 43, 87, 89, 129, 255, 311, 399, 523, 849, 1023, 1535, 2047)] \
      + [(False, j) for j in (2, 4, 44, 88, 90, 130, 256, 312, 400, 524, 848, 1024, 1536, 2048)] \
      + [(True, 701), (False, 702), (True, 1801), (False, 1802)]
H = Path(__file__).resolve().parent
out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=True)
for p in (H.parent / "pilot" / "PilotCore.lean", H / "FreqCore.lean", H / "FreqDiagCore.lean",
          H / "FreqPoleCore.lean", H / "FreqAllCore.lean"):
    shutil.copy(p, out)
B = lambda b: f"⟨{b[0]}, {b[1]}⟩"
HEAD = "namespace CRALP.Freq\nopen CRALP.Pilot\nset_option maxRecDepth 100000\n\n"
sep = {"freq": "", "diag": "", "pole": ""}
one = ""
for e, j in BATCH:
    s = "true" if e else "false"
    f = R.freq(e, j)
    v, a, t = f[0], f[1], f[2]
    assert f[-1] is True
    bd, cd, od = R.diag(e, j)
    bp, cp, op = R.pole(e, j)
    assert od and op
    sep["freq"] += f"theorem f_{s}_{j} : same (freqCalc {s} {j}) {B(v)} {B(a)} {B(t)} = true := by\n  decide +kernel\n"
    sep["diag"] += f"theorem d_{s}_{j} : sameD (diagCalc {s} {j}) {B(bd)} {B(cd)} = true := by\n  decide +kernel\n"
    sep["pole"] += f"theorem p_{s}_{j} : sameD (poleCalc {s} {j}) {B(bp)} {B(cp)} = true := by\n  decide +kernel\n"
    one += (f"theorem a_{s}_{j} : allCheck {s} {j} {B(v)} {B(a)} {B(t)} {B(bd)} {B(cd)} {B(bp)} {B(cp)}\n"
            "    = true := by\n  decide +kernel\n")
for name, body in sep.items():
    (out / f"Bench_{name}.lean").write_text("import FreqPoleCore\n" + HEAD + body + "end CRALP.Freq\n")
(out / "Bench_all.lean").write_text("import FreqAllCore\n" + HEAD + one + "end CRALP.Freq\n")
result = {"frequencies": len(BATCH), "seconds": {}, "exit": {}}
for mod in ("PilotCore", "FreqCore", "FreqDiagCore", "FreqPoleCore", "FreqAllCore",
            "Bench_freq", "Bench_diag", "Bench_pole", "Bench_all"):
    start = time.time()
    r = subprocess.run(f'LEAN_PATH="{out}" timeout 20m lean -R "{out}" -o "{out}/{mod}.olean" "{out}/{mod}.lean"',
                       shell=True, capture_output=True, text=True)
    result["seconds"][mod] = round(time.time() - start, 2)
    result["exit"][mod] = r.returncode
    print(mod, result["seconds"][mod], r.returncode, (r.stdout + r.stderr)[:3000], flush=True)
    if r.returncode != 0 and not mod.startswith("Bench"):
        break
(out / "all-timing.json").write_text(json.dumps(result, indent=1) + "\n")
print(json.dumps(result))
sys.exit(0 if all(v == 0 for v in result["exit"].values()) else 1)
