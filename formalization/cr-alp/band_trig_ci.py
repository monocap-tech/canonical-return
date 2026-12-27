#!/usr/bin/env python3
"""CI driver for the CR-ALP-049 band sine/cosine table (modes 86..205), compact custody.

Same receiver, arithmetic, replay and audit as bulk_trig_ci.py; only the batch file,
generator and manifest differ.

  prepare PROJECT EVIDENCE          authenticate inputs, generate, replay, check hashes
  compile PROJECT EVIDENCE K        compile dependencies and shard K's pair modules
  collect SHARDS_DIR PREPARED OUT   audit every shard and write compact custody
"""
import json,shutil,subprocess,sys
from pathlib import Path
import bulk_trig_ci as T
F,B=T.F,T.B
def batch():return json.loads((B/"BAND_BATCH.json").read_text())
T.batch=batch
def inputs():
    return [p for p in T.inputs() if not p.endswith("generate_bulk_trig.py")]+[str(F/"generate_band_trig.py"),str(F/"band_trig_ci.py")]

def prepare(project,evidence):
    project,evidence=Path(project),Path(evidence);project.mkdir(parents=True,exist_ok=True);evidence.mkdir(parents=True,exist_ok=True)
    cfg=batch();name=cfg["batch"]
    pins=dict(reversed(l.split("  ")) for l in (B/(name+".inputs")).read_text().splitlines())
    assert sorted(pins)==sorted(inputs()),"input list differs"
    for p,h in pins.items():assert T.blob(p)==h,"input changed: "+p
    assert json.loads(Path(T.CP+"receipts.json").read_text())["status"]=="NATIVE_SIGNED_NEG_PILOT_PASS"
    gen=[sys.executable,str(F/"generate_band_trig.py"),T.SRC,str(project),T.C2+"constant-traces.json",T.C3+"prime-log-traces.json",str(cfg["jlo"]),str(cfg["jhi"])]
    subprocess.run(gen,check=True)
    assert (project/"generated.sha256").read_text()==(B/(name+".sha256")).read_text(),"generated hashes differ from reviewed manifest"
    out=subprocess.run(["node",str(F/"redteam_bulk_trig.js"),T.C2+"constant-traces.json",T.C3+"prime-log-traces.json",str(project/"batch-results.json"),str(cfg["jlo"]),str(cfg["jhi"])],check=True,capture_output=True,text=True).stdout
    assert json.loads(out)["status"]=="INDEPENDENT_BULK_TRIG_PASS"
    (evidence/"redteam-replay.json").write_text(out)
    for m in T.LOCAL:shutil.copy(F/(m+".lean"),project)
    for d,ms in T.GENERATED.items():
        for m in ms:shutil.copy(d+m+".lean",project)
    for x in ("lean-toolchain","lakefile.toml","lake-manifest.json"):shutil.copy(T.TC+x,project);shutil.copy(T.TC+x,evidence)
    for p in (project/"batch-results.json",project/"generated.sha256",B/"BAND_BATCH.json",B/(name+".inputs"),B/(name+"_REDTEAM.md"),
              F/"generate_band_trig.py",F/"redteam_bulk_trig.js",F/"bulk_trig_ci.py",F/"band_trig_ci.py",F/"BulkTrigReceiver.lean"):
        shutil.copy(p,evidence)
    print("prepared",name,len(T.modules_of(cfg)),"pair modules")

def collect(shards,prepared,out):
    T.collect(shards,prepared,out)
    p=Path(out)/"receipts.json";r=json.loads(p.read_text())
    r["scope"]="CR-ALP-049 band sine/cosine table entries (046 arithmetic) for the listed j and all seven n only; no single aggregate theorem, coefficient formula, Gamma or tail claim."
    p.write_text(json.dumps(r,indent=1)+"\n")

if __name__=="__main__":
    if sys.argv[1]=="pins":print("".join(f"{T.blob(p)}  {p}\n" for p in inputs()),end="")
    else:{"prepare":prepare,"compile":T.compile_,"collect":collect}[sys.argv[1]](*sys.argv[2:])
