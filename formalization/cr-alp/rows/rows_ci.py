#!/usr/bin/env python3
"""Compile the row-assembly identities, the row computation and its soundness.

  rows_ci.py WL OUT     (WL is the weil-lab checkout with its RETURN modules built)
"""
import hashlib, json, shutil, subprocess, sys, time
from pathlib import Path

F = Path("formalization/cr-alp").resolve()
REPO = F.parent.parent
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
    sources = sorted((F / "rows").glob("*")) + sorted((F / "far").glob("*")) + sorted((F / "join").glob("*"))
    (out / "receipts.json").write_text(json.dumps({
        "status": status, "reason": reason, "modules": result,
        "sources": {str(p.relative_to(REPO)): sha(p) for p in sources if p.is_file()},
        "scope": "Identities for the entries of Checks, the row computation, the sums, the far tail and the join to Checks on boxes, and their soundness. No "
                 "data is evaluated. Not a proof of CR-ALP."},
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
          "block/BlockCore.lean", "block/BlockSound.lean",
          "rows/RowIdentities.lean", "rows/RowCore.lean", "rows/RowSound.lean",
          "rows/SumCore.lean", "rows/SumSound.lean",
          "freq/FreqPPCore.lean", "freq/FreqPPSound.lean", "freq/FreqFarCore.lean", "freq/FreqFarSound.lean",
          "far/FarCore.lean", "far/FarBoxSound.lean",
          "cert/CertCore.lean", "cert/CertSound.lean", "join/JoinCore.lean", "join/JoinSound.lean"):
    shutil.copy(F / p, work)
gen = wl / "freq-gen"
gen.mkdir(exist_ok=True)
subprocess.run([sys.executable, str(F / "pilot" / "pilot_gen.py"), str(F / "pilot" / "pilot_input.json"), str(gen)], check=True)
for p in gen.glob("*.lean"):
    shutil.copy(p, work)


def pre(mods):
    for mod in mods:
        if not (work / (mod + ".lean")).exists():
            shutil.copy(F / (mod + ".lean"), work)
        m, log = compile_(mod)
        if m["exit"] != 0:
            print(log[:4000])
            finish("FAILED", "prerequisite " + mod)


pre(["Receiver", "Assembly", "ReturnBridge", "Attachment", "DigammaBound", "CoefficientSeries",
     "GammaSine", "BoundaryBound", "PrimeNorm", "Comparator", "TailCore", "TailWire", "Short",
     "Reduce", "Entries", "GammaEntries", "PoleGamma", "Assemble", "Represent", "FarCoeff",
     "FarSeries", "FarOsc", "FarPole", "FarMatrix", "Checks"])
run("RowIdentities", 7)
pre(["DirectedInterval", "AnalyticGuards", "ElementarySeries", "TrigSeries", "PilotCore", "PilotFreq",
     "PilotData0",
     "PilotSound", "FreqCore", "FreqSound", "FreqDiagCore", "FreqDcap", "FreqDiagSound", "FreqPoleCore",
     "FreqPoleSound", "FreqShiftNat", "FreqAllCore", "FreqAllSound", "BlockCore", "BlockSound"])
run("RowCore")
run("RowSound", 7)
run("SumCore")
run("SumSound", 7)
pre(["FreqPPCore", "FreqPPSound", "FreqFarCore", "FreqFarSound"])
run("FarCore")
run("FarBoxSound", 9)
pre(["CertCore", "CertSound"])
run("JoinCore")
run("JoinSound", 9)
for x in ("lean-toolchain", "lake-manifest.json"):
    shutil.copy(wl / x, out)
finish("ROWS_PASS")
