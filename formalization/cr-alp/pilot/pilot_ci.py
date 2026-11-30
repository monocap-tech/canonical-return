#!/usr/bin/env python3
"""Compile the pilot block of real entries and measure time, memory and file size.

  pilot_ci.py WL OUT     (WL is the weil-lab checkout with its RETURN modules built)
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
PREREQ = ["Receiver", "Assembly", "ReturnBridge", "Attachment", "DigammaBound", "CoefficientSeries",
          "GammaSine", "BoundaryBound", "PrimeNorm", "Comparator", "TailCore", "TailWire", "Short",
          "Reduce", "Entries", "GammaEntries", "PoleGamma", "Assemble", "DirectedInterval"]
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
    olean = work / (mod + ".olean")
    m = {"seconds": secs, "exit": r.returncode, "peak_mb": int(lines[-1]) // 1024 if lines else None,
         "olean_mb": round(olean.stat().st_size / 1e6, 1) if olean.exists() else None,
         "source_mb": round((work / (mod + ".lean")).stat().st_size / 1e6, 1),
         "source_sha256": sha(work / (mod + ".lean"))}
    rss.unlink(missing_ok=True)
    print(mod, {k: v for k, v in m.items() if k != "source_sha256"}, flush=True)
    return m, log


def stop(reason):
    (out / "receipts.json").write_text(json.dumps({"status": "FAILED", "reason": reason, "modules": result}, indent=1) + "\n")
    print("FAILED", reason)
    sys.exit(0)


for mod in PREREQ:
    shutil.copy(F / (mod + ".lean"), work)
    m, log = compile_(mod)
    if m["exit"] != 0:
        print(log[:4000])
        stop("prerequisite " + mod)

shutil.copy(F / "pilot" / "PilotCore.lean", work)
shutil.copy(F / "pilot" / "PilotSound.lean", work)
gen = wl / "pilot-gen"
gen.mkdir(exist_ok=True)
subprocess.run([sys.executable, str(F / "pilot" / "pilot_gen.py"), str(F / "pilot" / "pilot_input.json"), str(gen)], check=True)
for p in gen.glob("*.lean"):
    shutil.copy(p, work)
info = json.loads((gen / "pilot-info.json").read_text())
shutil.copy(gen / "pilot-info.json", out)

audits = dict(info["audit_counts"], PilotSound=4)
order = ["PilotCore", "PilotFreq", "PilotData0", "PilotSound", "PilotPlain"] \
    + ["PilotData%d" % k for k in range(1, info["modules"])] + ["PilotImport", "PilotUse"]
for mod in order:
    m, log = compile_(mod)
    result[mod] = m
    if mod in audits:
        a = T.audit((work / (mod + ".lean")).read_text(), log, m["exit"], audits[mod])
        m.update(status=a["status"], issues=a["issues"][:5],
                 axioms=sorted({x for v in a["declarations"].values() for x in v}), audited=len(a["declarations"]))
        print(mod, m["status"], m["issues"], m["axioms"], flush=True)
    else:
        m["status"] = "PASS" if m["exit"] == 0 else "FAIL"
    if m["status"] != "PASS":
        print(log[:6000])
        stop(mod)
for x in ("PilotCore.lean", "PilotSound.lean", "pilot_gen.py", "pilot_input.json", "pilot_ci.py"):
    result.setdefault("sources", {})[x] = sha(F / "pilot" / x)
for x in ("lean-toolchain", "lake-manifest.json"):
    shutil.copy(wl / x, out)
(out / "receipts.json").write_text(json.dumps({
    "status": "PILOT_PASS", "info": info, "modules": result,
    "scope": "One block of real off-diagonal sine-sine entries checked by integer arithmetic and tied to the entry "
             "definitions by generic soundness. The per-frequency boxes are hypotheses (point values, not proven "
             "enclosures). A measurement of cost, not part of a proof of CR-ALP."}, indent=1) + "\n")
print("PILOT_PASS")
