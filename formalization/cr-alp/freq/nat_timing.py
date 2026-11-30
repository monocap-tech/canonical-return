#!/usr/bin/env python3
"""Time the one-pass check with the shift sums on natural numbers, on one machine.

  old_box    one-pass, original multiply and divide
  old_nat    the same with the shift sums on natural numbers
  signed_box one-pass, sign-split multiply and divide
  signed_nat both changes

Every check compares with the same literals, so all four give the same numbers. Core Lean only.

  nat_timing.py OUT
"""
import json, shutil, subprocess, sys, time
from pathlib import Path

H = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(H))
out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=True)

# the two forms of multiply and divide, as written in ab_timing.py
ab = (H / "ab_timing.py").read_text()
ns = {"__file__": str(H / "ab_timing.py")}
sys.argv = ["x", str(out / "unused")]
exec(ab[: ab.index("# write the benchmark files")], ns)
core, a, b = ns["core"], ns["a"], ns["b"]

gen = out / "gen"
src = (H / "all_timing.py").read_text()
src = src[: src.index('result = {"frequencies"')].replace("for e, j in BATCH:", "for e, j in BATCH[::2]:")
sys.argv = ["x", str(gen)]
exec(compile(src, "all_timing", "exec"), {"__file__": str(H / "all_timing.py"), "__name__": "gen"})

shutil.copy(H / "FreqShiftNat.lean", gen)
allc = (gen / "FreqAllCore.lean").read_text()
call = "match shAll y y2 128 with"
assert allc.count(call) == 1
(gen / "FreqAllNat.lean").write_text(
    allc.replace("import FreqPoleCore", "import FreqPoleCore\nimport FreqShiftNat").replace(call, "match shNat y y2 with"))
(gen / "Bench_nat.lean").write_text((gen / "Bench_all.lean").read_text().replace("import FreqAllCore", "import FreqAllNat"))

MODS = ["PilotCore", "FreqCore", "FreqDiagCore", "FreqPoleCore", "FreqShiftNat", "FreqAllCore",
        "FreqAllNat", "Bench_all", "Bench_nat"]
result = {"frequencies": 16, "variants": {}}
bad = 0
for name in ("old", "signed"):
    d = out / name
    shutil.copytree(gen, d)
    (d / "PilotCore.lean").write_text(core[:a] + ns["VARIANTS"][name] + core[b:])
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
