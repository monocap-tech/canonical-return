#!/usr/bin/env python3
"""Named audit of RETURN109-L in an assembled F checkout.
Usage: python3 audit_l.py SOURCE_DIR EVIDENCE_DIR
Every audited name is printed to stdout as: NAMED <name> <axioms>.
"""
import hashlib, json, pathlib, re, subprocess, sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
RECON = "d3067677cad7a0a583ef14b5466018dfad5f0afe"
SUPPLIERS = [
    ("WeilDefect/MasterRecon/V10A2.lean", "2dbad9ec81aa2153bacf7039debd51abf69b0102"),
    ("WeilDefect/MasterReturn/KernelCompleteness.lean", "0fb7619245462b9f778d794596187f4e0d1e1443"),
    ("WeilDefect/MasterReturn/MellinKernelCore.lean", "f3a3b8cf4b26ff8feb5ccf3fbfd11fad3fefadab"),
    ("WeilDefect/MasterRecon/V10B6e.lean", "c6eeb3b3a6640bdbb241aeae9dcefa8916ed68da"),
    ("WeilDefect/MasterRecon/V10B6g.lean", "5b512bb7f881233ab41d7690b746e36b0d44031d"),
    ("WeilDefect/MasterRecon/V10B6h.lean", "f4847a0b9a8445faf30cc05a95b70d001b05d6a6"),
]
SOURCES = [
    ("LogCarrierGammaRemainderBound", "ea0d7f49921f7f14602d60e5b978bcfbc8695f2c"),
    ("LogCarrierCompactFactor", "3b983aaa1507b552309e8dd28e2970d101e59ef7"),
    ("LogCarrierFirstCrossing", "c065884101964fa261e5cfbf7c481bf21f9fa6c0"),
    ("LogCarrierStrictContinuation", "3d291d16456c76e0bf91d532d1ae169bef3a1522"),
    ("LogCarrierFullKernel", "9145ed222b3d95f7da6ff102beb551d96a3e3cbd"),
    ("LogCarrierSignedRadical", "f0fbee033dc6139e670498953f6391610e760c75"),
    ("LogCarrierTerminalImplication", "4f182f0b397a83d24e3a6106458eea1a39ea59e6"),
]

def digest(b):
    return hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()

def audit(module, count, expected, output):
    path = pathlib.Path(module.replace(".", "/") + ".lean")
    names = re.findall(r"^#print axioms (\S+)$", path.read_text(), re.M)
    assert len(names) == count == len(set(names)), module
    if expected is not None:
        assert names == expected, module
    for suffix, cmd in [("build", ["lake", "build", module]),
                        ("audit", ["lake", "env", "lean", str(path)])]:
        logfile = output / (module + "." + suffix + ".log")
        with logfile.open("wb") as log:
            p = subprocess.run(cmd, stdout=log, stderr=subprocess.STDOUT)
        if p.returncode != 0:
            raw = logfile.read_text(errors="replace")
            print("FAILED", module, suffix, p.returncode, flush=True)
            print("LOG TAIL:", raw[-24000:], flush=True)
        assert p.returncode == 0, (module, suffix, p.returncode)
    log = (output / (module + ".audit.log")).read_text()
    results = []
    for name in names:
        found = re.findall(r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", log)
        none = log.count("'" + name + "' does not depend on any axioms")
        assert len(found) + none == 1, (name, "missing or duplicate audit")
        axioms = {x.strip() for x in found[0].split(",") if x.strip()} if found else set()
        assert axioms <= ALLOWED, (name, sorted(axioms - ALLOWED))
        results.append({"name": name, "axioms": sorted(axioms)})
        print("NAMED", name, sorted(axioms), flush=True)
    print("MODULE PASS", module, count, "blob", digest(path.read_bytes()), flush=True)
    return results

def main():
    if not __debug__:
        raise RuntimeError("verification requires assertions enabled")
    assert len(sys.argv) == 3, __doc__
    source, output = map(pathlib.Path, sys.argv[1:])
    output.mkdir(parents=True, exist_ok=False)
    results, passed = [], False
    try:
        for rel, blob in SUPPLIERS:
            target = pathlib.Path(rel)
            data = subprocess.check_output(["git", "show", RECON + ":" + rel])
            assert digest(data) == blob, rel
            if target.exists():
                assert digest(target.read_bytes()) == blob, rel
            else:
                target.write_bytes(data)
        for module, blob in SOURCES:
            data = (source / (module + ".lean")).read_bytes()
            assert digest(data) == blob, module
            target = pathlib.Path("WeilDefect/MasterReturn") / (module + ".lean")
            if target.exists():
                assert digest(target.read_bytes()) == blob, module
            else:
                target.write_bytes(data)
        results = audit("WeilDefect.MasterReturn.LogCarrierTerminalImplication", 23, None, output)
        print("STAGE PASS L", len(results), flush=True)
        passed = True
    finally:
        (output / "receipt.json").write_text(json.dumps({
            "stage": "l", "expected": 23, "audited": results, "complete": passed
        }, indent=2, sort_keys=True) + "\n")

if __name__ == "__main__":
    main()
