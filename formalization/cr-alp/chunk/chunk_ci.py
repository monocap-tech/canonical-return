#!/usr/bin/env python3
"""Chunked block test: shared files, independent chunk jobs, one join job.

  chunk_ci.py prep OUT                 generate sources, compile the shared core modules
  chunk_ci.py chunk NAME SHARED OUT    compile the modules of one chunk (core Lean only)
  chunk_ci.py join WL PARTS OUT        link the chunks and prove the row results, no rechecking

PARTS holds the downloaded directories `shared` and `chunk-<name>`.
"""
import hashlib, json, os, shutil, subprocess, sys, time
from pathlib import Path
sys.dont_write_bytecode = True

F = Path("formalization/cr-alp").resolve()
TOOLCHAIN = "leanprover/lean4:v4.34.0"
SHARED = ["PilotCore", "FreqCore", "FreqDiagCore", "FreqPoleCore", "FreqShiftNat", "FreqAllCore",
          "BlockCore", "BlockVal", "BlockData"]
CORE_FROM = {"PilotCore": "pilot", "FreqCore": "freq", "FreqDiagCore": "freq", "FreqPoleCore": "freq",
             "FreqShiftNat": "freq", "FreqAllCore": "freq", "BlockCore": "block"}


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def compile_(work, mod, logs, outdir=None, wl=None):
    """Return a handle; call `done` on it. Records elapsed, user and system time and peak memory."""
    outdir = outdir or work
    outdir.mkdir(parents=True, exist_ok=True)
    stat = logs / f"{mod}.{outdir.name}.time"
    cmd = (f'LEAN_PATH="{work}:$LEAN_PATH" /usr/bin/time -f "%e %U %S %M" -o "{stat}" '
           f'timeout 30m lean {"" if wl else "+" + TOOLCHAIN} -R "{work}" -o "{outdir}/{mod}.olean" "{work}/{mod}.lean"')
    args = ["lake", "env", "bash", "-c", cmd] if wl else ["bash", "-c", cmd]
    log = open(logs / f"{mod}.{outdir.name}.log", "w")
    proc = subprocess.Popen(args, cwd=wl or work.parent, stdout=log, stderr=subprocess.STDOUT)
    return mod, proc, log, stat, work


def done(h):
    mod, proc, log, stat, work = h
    proc.wait()
    log.close()
    text = Path(log.name).read_text()
    lines = stat.read_text().split("\n") if stat.exists() else []
    f = [x for x in lines if x][-1].split() if lines else [None] * 4
    stat.unlink(missing_ok=True)
    m = {"exit": proc.returncode, "elapsed": f[0] and float(f[0]), "user": f[1] and float(f[1]),
         "system": f[2] and float(f[2]), "peak_mb": f[3] and int(f[3]) // 1024,
         "source_sha256": sha(work / f"{mod}.lean"), "status": "PASS" if proc.returncode == 0 else "FAIL"}
    print(mod, {k: v for k, v in m.items() if k != "source_sha256"}, flush=True)
    if proc.returncode != 0:
        print(text[:6000], flush=True)
    return m, text


def machine():
    cpu = subprocess.run("lscpu | grep -E 'Model name|^CPU\\(s\\)|Thread|Core'", shell=True,
                         capture_output=True, text=True).stdout
    return {"lscpu": cpu.split("\n"), "nproc": os.cpu_count()}


def lean_version(wl=None):
    args = ["lake", "env", "lean", "--version"] if wl else ["lean", "+" + TOOLCHAIN, "--version"]
    return subprocess.run(args, cwd=wl, capture_output=True, text=True, check=True).stdout.strip()


def oleans(d, mods):
    return {p.name: sha(p) for m in mods for p in sorted(d.glob(m + ".*")) if not p.name.endswith(".lean")}


def write(path, obj):
    path.write_text(json.dumps(obj, indent=1) + "\n")


def prep(out):
    work, logs = out / "src", out / "logs"
    work.mkdir(parents=True)
    logs.mkdir()
    for mod, d in CORE_FROM.items():
        shutil.copy(F / d / f"{mod}.lean", work)
    subprocess.run([sys.executable, "-B", str(F / "chunk" / "chunk_gen.py"), str(work)], check=True)
    rec = {"lean": lean_version(), "machine": machine(), "modules": {}, "status": "PASS"}
    for mod in SHARED:
        m, _ = done(compile_(work, mod, logs))
        rec["modules"][mod] = m
        if m["status"] != "PASS":
            rec["status"] = "FAILED " + mod
            break
    rec["oleans"] = oleans(work, SHARED)
    rec["olean_mb"] = round(sum((work / n).stat().st_size for n in rec["oleans"]) / 1e6, 1)
    write(out / "prep.json", rec)
    assert rec["status"] == "PASS", rec["status"]


def chunk(name, shared, out):
    t0 = time.time()
    work, logs = shared / "src", out / "logs"
    logs.mkdir(parents=True)
    info = json.loads((work / "chunk-info.json").read_text())
    base = json.loads((shared / "prep.json").read_text())
    assert oleans(work, SHARED) == base["oleans"], "shared compiled files differ"
    mods = info["chunks"][name]
    rec = {"lean": lean_version(), "machine": machine(), "modules": {}, "status": "PASS"}
    assert rec["lean"] == base["lean"]
    start = time.time()
    for mod in mods:
        m, _ = done(compile_(work, mod, logs, out / "olean"))
        rec["modules"][mod] = m
        if m["status"] != "PASS":
            rec["status"] = "FAILED " + mod
    rec["sequential_wall"] = round(time.time() - start, 1)
    if name in info["parallel_test"] and rec["status"] == "PASS":
        # the same first four modules at once, into a throwaway directory
        start = time.time()
        handles = [compile_(work, mod, logs, shared / "par") for mod in mods[:4]]
        par = {h[0]: done(h)[0] for h in handles}
        rec["parallel"] = {"modules": par, "wall": round(time.time() - start, 1),
                           "sequential_wall_same_modules": round(sum(rec["modules"][m]["elapsed"] for m in mods[:4]), 1)}
    rec["oleans"] = oleans(out / "olean", mods)
    rec["olean_mb"] = round(sum((out / "olean" / n).stat().st_size for n in rec["oleans"]) / 1e6, 1)
    rec["script_wall"] = round(time.time() - t0, 1)
    write(out / f"{name}.json", rec)
    print(name, rec["status"])


def join(wl, parts, out):
    sys.path.insert(0, str(F))
    import bulk_trig_ci as T  # audit helper
    logs = out / "logs"
    logs.mkdir(parents=True)
    work = wl / "cralp"
    work.mkdir(exist_ok=True)
    result, chunks = {}, {}
    rec = {"status": "FAILED", "reason": None, "modules": result, "chunks": chunks,
           "scope": "Chunked version of the representative block: independent chunk jobs, one join job that "
                    "imports their compiled results. Arbitrary column values. Not the bulk run, not a proof of CR-ALP."}

    def finish(status, reason=None):
        rec.update(status=status, reason=reason)
        rec["sources"] = {str(p.relative_to(F)): sha(p) for d in ("pilot", "freq", "block", "chunk")
                          for p in sorted((F / d).glob("*")) if p.is_file()}
        write(out / "receipts.json", rec)
        print(status, reason or "")
        sys.exit(0)

    shared = parts / "shared"
    if not (shared / "prep.json").exists():
        finish("FAILED", "no shared files")
    base = json.loads((shared / "prep.json").read_text())
    chunks["prep"] = base
    info = json.loads((shared / "src" / "chunk-info.json").read_text())
    shutil.copy(shared / "src" / "chunk-info.json", out)
    if base["status"] != "PASS":
        finish("FAILED", "prep")
    for p in (shared / "src").iterdir():
        shutil.copy(p, work)
    if oleans(work, SHARED) != base["oleans"]:
        finish("FAILED", "shared compiled files differ")
    rec["lean"] = lean_version(wl)
    for name, mods in info["chunks"].items():
        d = parts / f"chunk-{name}"
        if not (d / f"{name}.json").exists():
            finish("FAILED", "missing chunk " + name)
        c = json.loads((d / f"{name}.json").read_text())
        chunks[name] = c
        if c["status"] != "PASS":
            finish("FAILED", "chunk " + name)
        for n, h in c["oleans"].items():
            shutil.copy(d / "olean" / n, work)
            if sha(work / n) != h:
                finish("FAILED", "chunk file changed " + n)
        if c["lean"] != base["lean"] or any(sha(work / f"{m}.lean") != c["modules"][m]["source_sha256"] for m in mods):
            finish("FAILED", "chunk provenance " + name)
    if rec["lean"] != base["lean"]:
        finish("FAILED", "Lean version differs: " + rec["lean"])
    # the imported chunk modules are audited here for forbidden constructs; their axioms are covered
    # transitively by the audits of the join theorems
    for mod in SHARED + [m for v in info["chunks"].values() for m in v]:
        if T.forbidden((work / f"{mod}.lean").read_text()):
            finish("FAILED", "forbidden construct " + mod)

    def run(mod, audit=None, keep=True):
        m, log = done(compile_(work, mod, logs, wl=wl))
        if keep:
            result[mod] = m
        if audit is not None:
            a = T.audit((work / f"{mod}.lean").read_text(), log, m["exit"], audit)
            m.update(status=a["status"], issues=a["issues"][:5], audited=len(a["declarations"]),
                     axioms=sorted({x for v in a["declarations"].values() for x in v}))
            print(mod, m["status"], m["issues"], m["axioms"], flush=True)
        if m["status"] != "PASS":
            finish("FAILED", ("" if keep else "prerequisite ") + mod)

    for mod in ("Receiver", "Assembly", "ReturnBridge", "Attachment", "DigammaBound", "CoefficientSeries",
                "GammaSine", "BoundaryBound", "PrimeNorm", "Comparator", "TailCore", "TailWire", "Short",
                "Reduce", "Entries", "GammaEntries", "PoleGamma", "Assemble", "DirectedInterval",
                "AnalyticGuards", "ElementarySeries", "TrigSeries"):
        shutil.copy(F / f"{mod}.lean", work)
        run(mod, keep=False)
    # PilotSound without its one sample theorem about the pilot data, so that data need not be built
    src = (F / "pilot" / "PilotSound.lean").read_text()
    cut = src.index("theorem first_row")
    a, b = src.rindex("/--", 0, cut), src.index("end CRALP.Pilot")   # with its docstring
    trimmed = (src[:a] + src[b:]).replace("import PilotData0\n", "").replace("#print axioms CRALP.Pilot.first_row\n", "")
    (work / "PilotSound.lean").write_text(trimmed)
    run("PilotSound", 3)
    for mod, d, count in (("FreqSound", "freq", 8), ("FreqDcap", "freq", 1), ("FreqDiagSound", "freq", 7),
                          ("FreqPoleSound", "freq", 8), ("FreqAllSound", "freq", 3), ("BlockSound", "block", 2)):
        shutil.copy(F / d / f"{mod}.lean", work)
        run(mod, count)
    for mod, count in info["audits"].items():
        run(mod, count)
    for x in ("lean-toolchain", "lake-manifest.json"):
        shutil.copy(wl / x, out)
    finish("CHUNK_PASS")


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "prep":
        prep(Path(sys.argv[2]).resolve())
    elif mode == "chunk":
        chunk(sys.argv[2], Path(sys.argv[3]).resolve(), Path(sys.argv[4]).resolve())
    else:
        join(Path(sys.argv[2]).resolve(), Path(sys.argv[3]).resolve(), Path(sys.argv[4]).resolve())
