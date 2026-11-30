#!/usr/bin/env python3
"""Compile the far-tail constant ranges and their soundness proofs; measure time and memory.

  far_ci.py WL OUT     (WL is the weil-lab checkout with its RETURN modules built)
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
        "sources": {p.name: sha(p) for p in sorted((F / "freq").glob("*")) if p.is_file()},
        "scope": "Integer ranges for the constants of the far-tail bound with soundness; replica boxes "
                 "evaluated by the kernel. Not the far-tail checks themselves and not a proof of CR-ALP."},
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
          "freq/FreqPPCore.lean", "freq/FreqPPSound.lean",
          "freq/FreqFarCore.lean", "freq/FreqFarSound.lean"):
    shutil.copy(F / p, work)
gen = wl / "freq-gen"
gen.mkdir(exist_ok=True)
subprocess.run([sys.executable, str(F / "freq" / "make_far_checks.py"), str(gen)], check=True)
subprocess.run([sys.executable, str(F / "pilot" / "pilot_gen.py"), str(F / "pilot" / "pilot_input.json"), str(gen)], check=True)
for p in gen.glob("*.lean"):
    shutil.copy(p, work)

# computation first: core Lean only, so the timings exist even if a later proof fails
for mod in ("PilotCore", "FreqCore", "FreqDiagCore", "FreqPoleCore", "FreqPPCore", "FreqFarCore", "FreqFarEval"):
    run(mod)
for mod in ("Receiver", "Assembly", "ReturnBridge", "Attachment", "DigammaBound", "CoefficientSeries",
            "GammaSine", "BoundaryBound", "PrimeNorm", "Comparator", "TailCore", "TailWire", "Short",
            "Reduce", "Entries", "GammaEntries", "PoleGamma", "Assemble", "DirectedInterval",
            "AnalyticGuards", "ElementarySeries", "TrigSeries", "Represent", "FarCoeff", "FarSeries",
            "FarOsc", "FarPole"):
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
run("FreqPPSound", 7)
run("FreqFarSound", 13)
for x in ("lean-toolchain", "lake-manifest.json"):
    shutil.copy(wl / x, out)
finish("FAR_PASS")
