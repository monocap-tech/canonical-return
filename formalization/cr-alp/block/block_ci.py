#!/usr/bin/env python3
"""Compile the one-pass per-frequency ranges and their soundness proofs; measure time and memory.

  block_ci.py WL OUT     (WL is the weil-lab checkout with its RETURN modules built)
"""
import hashlib, json, shutil, subprocess, sys, time
from pathlib import Path

F = Path("formalization/cr-alp").resolve()
sys.path.insert(0, str(F))
import bulk_trig_ci as T  # audit helper

wl, out = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
(out / "logs").mkdir(parents=True, exist_ok=True)
work = wl / "cralp"
work.mkdir(exist_ok=True)
result = {}


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def compile_(mod):
    rss = out / "logs" / (mod + ".rss")
    cmd = (f'LEAN_PATH="{work}:$LEAN_PATH" /usr/bin/time -f %M -o "{rss}" '
           f'timeout 30m lean -R cralp -o cralp/{mod}.olean cralp/{mod}.lean')
    start = time.time()
    r = subprocess.run(["lake", "env", "bash", "-c", cmd], cwd=wl, capture_output=True, text=True)
    secs = round(time.time() - start, 1)
    log = r.stdout + r.stderr
    (out / "logs" / (mod + ".log")).write_text(log[-200000:])
    lines = rss.read_text().split() if rss.exists() else []
    m = {"seconds": secs, "exit": r.returncode, "peak_mb": int(lines[-1]) // 1024 if lines else None,
         "source_sha256": sha(work / (mod + ".lean"))}
    rss.unlink(missing_ok=True)
    print(mod, {k: v for k, v in m.items() if k != "source_sha256"}, flush=True)
    return m, log


def finish(status, reason=None):
    (out / "receipts.json").write_text(json.dumps({
        "status": status, "reason": reason, "modules": result,
        "sources": {str(p.relative_to(F)): sha(p) for d in ("freq", "block") for p in sorted((F / d).glob("*")) if p.is_file()},
        "scope": "One representative block of the even sector end to end: every frequency kernel-checked, entries "
                 "computed in place, contraction error bounded. Column values are arbitrary integers. Not the "
                 "final checks and not a proof of CR-ALP."},
        indent=1) + "\n")
    print(status, reason or "")
    sys.exit(0)


def run(mod, audit_count=None):
    m, log = compile_(mod)
    result[mod] = m
    if audit_count is None:
        m["status"] = "PASS" if m["exit"] == 0 else "FAIL"
    else:
        a = T.audit((work / (mod + ".lean")).read_text(), log, m["exit"], audit_count)
        m.update(status=a["status"], issues=a["issues"][:5],
                 axioms=sorted({x for v in a["declarations"].values() for x in v}),
                 audited=len(a["declarations"]))
        print(mod, m["status"], m["issues"], m["axioms"], flush=True)
    if m["status"] != "PASS":
        print(log[:12000])
        finish("FAILED", mod)


for p in ("pilot/PilotCore.lean", "pilot/PilotSound.lean", "freq/FreqCore.lean", "freq/FreqSound.lean",
          "freq/FreqDiagCore.lean", "freq/FreqDcap.lean", "freq/FreqDiagSound.lean",
          "freq/FreqPoleCore.lean", "freq/FreqPoleSound.lean",
          "freq/FreqShiftNat.lean", "freq/FreqAllCore.lean", "freq/FreqAllSound.lean",
          "block/BlockCore.lean", "block/BlockSound.lean"):
    shutil.copy(F / p, work)
gen = wl / "freq-gen"
gen.mkdir(exist_ok=True)
subprocess.run([sys.executable, str(F / "block" / "block_gen.py"), str(gen)], check=True)
subprocess.run([sys.executable, str(F / "pilot" / "pilot_gen.py"), str(F / "pilot" / "pilot_input.json"), str(gen)], check=True)
for p in gen.glob("*.lean"):
    shutil.copy(p, work)

# computation first: core Lean only, so the timings exist even if a later proof fails
info = json.loads((gen / "block-info.json").read_text())
shutil.copy(gen / "block-info.json", out)
FREQ = ["BlockFreq%d" % n for n in range(info["freq_modules"])]
ROWS = ["BlockRow%d" % r for r in info["rows"]]
for mod in ["PilotCore", "FreqCore", "FreqDiagCore", "FreqPoleCore", "FreqShiftNat", "FreqAllCore",
            "BlockCore"] + FREQ + ["BlockData"] + ROWS:
    run(mod)
for mod in ("Receiver", "Assembly", "ReturnBridge", "Attachment", "DigammaBound", "CoefficientSeries",
            "GammaSine", "BoundaryBound", "PrimeNorm", "Comparator", "TailCore", "TailWire", "Short",
            "Reduce", "Entries", "GammaEntries", "PoleGamma", "Assemble", "DirectedInterval",
            "AnalyticGuards", "ElementarySeries", "TrigSeries"):
    shutil.copy(F / (mod + ".lean"), work)
    m, log = compile_(mod)
    if m["exit"] != 0:
        print(log[:4000])
        finish("FAILED", "prerequisite " + mod)
run("PilotFreq")
run("PilotData0")
run("PilotSound", 4)
run("FreqSound", 8)
run("FreqDcap", 1)
run("FreqDiagSound", 7)
run("FreqPoleSound", 8)
run("FreqAllSound", 3)
run("BlockSound", 2)
run("BlockUse", len(info["rows"]))
for x in ("lean-toolchain", "lake-manifest.json"):
    shutil.copy(wl / x, out)
finish("BLOCK_PASS")
