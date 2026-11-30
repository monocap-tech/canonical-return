#!/usr/bin/env python3
"""Compile the certificate checker, its kernel tests on realistic matrices, and its soundness.

  cert_ci.py WL OUT     (WL is the weil-lab checkout with its RETURN modules built)
"""
import hashlib, json, shutil, subprocess, sys, tempfile, time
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
data_tools = {}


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
    sources = sorted((F / "cert").glob("*")) + sorted((REPO / "research").glob("CR-ALP_checks_dryrun*.py"))
    (out / "receipts.json").write_text(json.dumps({
        "status": status, "reason": reason, "modules": result,
        "data_tools": data_tools,
        "sources": {str(p.relative_to(REPO)): sha(p) for p in sources if p.is_file()},
        "scope": "Integer positivity-certificate checker: kernel tests on matrices computed outside Lean, its "
                 "soundness, invertibility of the whitening matrix from psd_basis, and the conditional "
                 "complex-carrier statement. The Checks inputs are not constructed. Not a proof of CR-ALP."},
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


for p in ("pilot/PilotCore.lean", "freq/FreqCore.lean", "cert/CertCore.lean", "cert/CertSound.lean"):
    shutil.copy(F / p, work)

# certificate data, rebuilt from repository files only
tmp = Path(tempfile.mkdtemp())  # outside the repository
for d in ("pkg", "data", "gen"):
    (tmp / d).mkdir(parents=True, exist_ok=True)
py = [sys.executable, "-B"]
subprocess.run(py + [str(REPO / "src/audits/cr_alp_058_archive/reassemble.py"), str(tmp / "pkg/package.zip")], check=True)
subprocess.run([sys.executable, "-I", "-m", "zipfile", "-e", str(tmp / "pkg/package.zip"), str(tmp / "pkg")], check=True)
import numpy  # used by the archived data section run by the export script
data_tools.update(python=sys.version.split()[0], numpy=numpy.__version__)
WANT = {"1": "c92babc07824d677dcf24a4f197a47b73c19ea6b4d07f80ad95a6f7e9b558a48",
        "2": "ab36ab03de908f4b873107bc600fc39d0484aab866842bba7fffef1cbd4e5d92"}
for s in ("1", "2"):
    data = tmp / "data" / f"data{s}.json"
    subprocess.run(py + [str(REPO / "research/CR-ALP_checks_dryrun_export.py"), s, str(REPO), str(tmp / "pkg"), str(data)],
                   check=True, stdout=subprocess.DEVNULL)
    assert sha(data) == WANT[s], "data hash differs from the record"
    subprocess.run(py + [str(F / "cert/cert_gen.py"), s, str(data), str(tmp / "gen")], check=True)
    for ext in (".lean", ".json"):
        shutil.copy(tmp / "gen" / f"CertTest{s}{ext}", work if ext == ".lean" else out)

# kernel tests first: core Lean only, so the timings exist even if a later proof fails
for mod in ("PilotCore", "FreqCore", "CertCore"):
    run(mod)
for s in ("1", "2"):
    run("CertTest" + s, 8)
for mod in ("Receiver", "Assembly", "ReturnBridge", "Attachment", "DigammaBound", "CoefficientSeries",
            "GammaSine", "BoundaryBound", "PrimeNorm", "Comparator", "TailCore", "TailWire", "Short",
            "Reduce", "Entries", "GammaEntries", "PoleGamma", "Assemble", "Represent", "FarCoeff",
            "FarSeries", "FarOsc", "FarPole", "FarMatrix", "Checks"):
    shutil.copy(F / (mod + ".lean"), work)
    m, log = compile_(mod)
    if m["exit"] != 0:
        print(log[:4000])
        finish("FAILED", "prerequisite " + mod)
run("CertSound", 3)
for x in ("lean-toolchain", "lake-manifest.json"):
    shutil.copy(wl / x, out)
finish("CERT_PASS")
