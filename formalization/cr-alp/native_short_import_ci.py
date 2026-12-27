#!/usr/bin/env python3
"""Close the Short.Frame import gate for the native-checks modules.

  native_short_import_ci.py WL OUT [CHAINS]   (run from the canonical-return root)

WL is the weil-lab checkout prepared exactly as in cr-alp-tail-wire.yml
(T032, run 46350052150): ref 5a9e4d5752d7a16b60380d68a5901e7b3c01f719, RETURN
closure assembled at f2e8ec89ae4bf8687a652b299b730d6d1baa43f7, and the modules
WeilDefect.MasterReturn.LogCarrierBoundedAnalysis and
WeilDefect.Arithmetic.ActualZetaArchimedeanCoordinates built with lake.

Step 1 recompiles the 25-module Short/Checks closure in the T032 order and
checks each source hash against the T032 receipt. Step 2 compiles the
native-checks modules that import Short, with the same named axiom audit
(only propext, Classical.choice, Quot.sound; no sorry/admit/axiom/native_decide).
No module is replaced by a placeholder; any failure stops the run.

CHAINS holds the artifacts of the chain jobs of the same workflow. CHAINS/digamma has,
for each shard K, digamma-shard-K (the audit record written by bulk_digamma_ci.py compile)
and digamma-oleans-K (its compiled modules); CHAINS/trig-B001 and CHAINS/trig-B002 hold
the same for the accepted sine/cosine batches (bulk_trig_ci.py, through
native_trig_chain.py). Before PrimeBoxes is compiled, both trig batches are prepared and
audited the same way (status NATIVE_BULK_TRIG_BATCH_PASS) and PrimeBoxes.lean must equal
the output of generate_prime_boxes.py. Before DigammaBoxes is compiled, the D001
inputs are regenerated and checked by bulk_digamma_ci.py prepare, every shard is audited
by bulk_digamma_ci.py collect (status must be NATIVE_DIGAMMA_PASS), and DigammaBoxes.lean
must equal the output of generate_digamma_boxes.py. Modules of this run take precedence
over the shard modules on the search path.
"""
import json,re,shutil,subprocess,sys,time
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import bulk_trig_ci as T
import tempfile

F=T.F
T032="custody/cr-alp-tail-wire/T032-run-46350052150-attempt-1/receipts.json"
CLOSURE={"Receiver":6,"Assembly":11,"ReturnBridge":7,"Attachment":10,"DigammaBound":4,"CoefficientSeries":7,"GammaSine":5,"BoundaryBound":4,"PrimeNorm":3,"Comparator":4,"TailCore":3,"TailWire":4,"Short":8,"Reduce":5,"Entries":14,"GammaEntries":5,"PoleGamma":7,"Assemble":8,"Represent":10,"FarCoeff":5,"FarSeries":7,"FarOsc":3,"FarPole":7,"FarMatrix":3,"Checks":4}
C2="custody/cr-alp-lean-03b2b1-constant-traces/run-46099447047-attempt-1/"
LP="custody/cr-alp-lean-03b2b2b1-log-pi/run-46104602405-attempt-1/"
C3="custody/cr-alp-lean-03b2b2a-prime-logs/run-46100522620-attempt-1/"
GEN={"ConstAtan5":C2,"ConstAtan239":C2,"ConstPi":C2,"Log2Actual":LP,"LogPiActual":LP,
     "PrimeLog3":C3,"PrimeLog5":C3,"PrimeLog7":C3,"PrimeLog9":C3,"PrimeLogs":C3}
NATIVE={"NativePivotCoordinate":3,"NativeCoordinateBridge":2,"NativePhysicalPivot":1,"NativePivotBasis":6,"NativeRowAttachment":16,"NativeFormAttachment":5,"AnalyticGuards":25,"DirectedInterval":14,"ElementarySeries":15,"TrigSeries":6,"DirectedEvaluation":14,"RationalTrace":7,"GridTrace":14,"ResolventEnclosure":8,"ConstAtan5":4,"ConstAtan239":4,"ConstPi":3,"FrequencyBoxes":6,"Log2Actual":4,"LogPiActual":16,
        "PrimeLogTrace":3,"PrimeLog3":4,"PrimeLog5":4,"PrimeLog7":4,"PrimeLog9":4,"PrimeLogs":21,
        "DigammaBoxes":262,"PrimeBoxes":203,"PoleBoxes":377,"PoleConst":93,"PoleSeries":195,"EntryBoxes":262,"EntryPairs":1765,"C49Prims":12,"Congruence049H":10,"Congruence049":16}

wl,out=Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve()
out.mkdir(parents=True,exist_ok=True);(out/"logs").mkdir(exist_ok=True)
work=wl/"cralp";work.mkdir(exist_ok=True)
chains=Path(sys.argv[3]).resolve() if len(sys.argv)>3 else None
dig=chains/"digamma" if chains else None
digolean=wl/"digolean"

def stage(dirs):
    # Modules this run compiles itself are not staged; every one of them that a chain module
    # imports must therefore come before the first CHAIN module in NATIVE.
    own=set(CLOSURE)|set(NATIVE)
    digolean.mkdir(exist_ok=True);n=0
    for d in dirs:
        for f in d.glob("*.olean"):
            if f.stem not in own:shutil.copy(f,digolean);n+=1
    print("staged",n,"chain module files",flush=True)

def generated_equal(gen,mod):
    with tempfile.TemporaryDirectory() as tmp:
        g=Path(tmp)/(mod+".lean")
        subprocess.run([sys.executable,str(F/gen),str(g)],check=True)
        return g.read_text()==(F/(mod+".lean")).read_text()

def trig_chain():
    """Authenticate and audit both accepted trig batches; stage their modules. Returns issues."""
    import native_trig_chain as NT
    issues=[];dirs=[]
    for b in ("B001","B002"):
        cfg=NT.config(b);T.batch=lambda cfg=cfg:cfg
        with tempfile.TemporaryDirectory() as tmp:
            tmp=Path(tmp);sh=chains/("trig-"+b)
            T.prepare(tmp/"p",tmp/"e");T.collect(sh,tmp/"e",tmp/"c")
            r=json.loads((tmp/"c"/"receipts.json").read_text())
            shutil.copy(tmp/"c"/"receipts.json",out/("trig-"+b+"-receipts.json"))
            if r["status"]!="NATIVE_BULK_TRIG_BATCH_PASS":issues+=["trig "+b+": "+r["status"]]+r["issues"][:10]
        dirs+=sorted(sh.glob("trig-"+b+"-oleans-*"))
    if issues:return issues
    stage(dirs)
    if not generated_equal("generate_prime_boxes.py","PrimeBoxes"):return ["PrimeBoxes.lean differs from generate_prime_boxes.py output"]
    return []

def digamma_chain():
    """Authenticate and audit the digamma shards; stage their modules. Returns issues."""
    import bulk_digamma_ci as Dg
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp)
        Dg.prepare(tmp/"p",tmp/"e");Dg.collect(dig,tmp/"e",tmp/"c")
        r=json.loads((tmp/"c"/"receipts.json").read_text())
        shutil.copy(tmp/"c"/"receipts.json",out/"digamma-receipts.json")
        if r["status"]!="NATIVE_DIGAMMA_PASS":return ["digamma chain: "+r["status"]]+r["issues"][:10]
    stage(sorted(dig.glob("digamma-oleans-*")))
    if not generated_equal("generate_digamma_boxes.py","DigammaBoxes"):return ["DigammaBoxes.lean differs from generate_digamma_boxes.py output"]
    return []

def pole_boxes():
    """PoleBoxes imports PrimeBoxes, whose chain modules trig_chain has already staged."""
    if not (digolean/"TrigJ001N2.olean").exists():return ["trig chain not staged"]
    if not generated_equal("generate_pole_boxes.py","PoleBoxes"):return ["PoleBoxes.lean differs from generate_pole_boxes.py output"]
    return []

def pole_series():
    """PoleConst and PoleSeries import PoleBoxes and DigammaBoxes; both chains are staged."""
    if not (digolean/"TrigJ001N2.olean").exists() or not (digolean/"DigJ001.olean").exists():
        return ["chains not staged"]
    with tempfile.TemporaryDirectory() as tmp:
        subprocess.run([sys.executable,str(F/"generate_pole_series.py"),tmp],check=True)
        for m in ("PoleConst","PoleSeries"):
            if (Path(tmp)/(m+".lean")).read_text()!=(F/(m+".lean")).read_text():
                return [m+".lean differs from generate_pole_series.py output"]
    return []

def entry_boxes():
    """EntryBoxes and EntryPairs import the pole and digamma boxes; both chains are staged."""
    if not (digolean/"TrigJ001N2.olean").exists() or not (digolean/"DigJ001.olean").exists():
        return ["chains not staged"]
    with tempfile.TemporaryDirectory() as tmp:
        subprocess.run([sys.executable,str(F/"generate_entry_boxes.py"),tmp],check=True)
        for m in ("EntryBoxes","EntryPairs"):
            if (Path(tmp)/(m+".lean")).read_text()!=(F/(m+".lean")).read_text():
                return [m+".lean differs from generate_entry_boxes.py output"]
    return []

def congruence049():
    """Congruence049H and Congruence049 are generated from 046's bank (rebuilt and hashed by the
    generator) and 049's V; both chains are staged."""
    if not (digolean/"TrigJ001N2.olean").exists() or not (digolean/"DigJ001.olean").exists():
        return ["chains not staged"]
    with tempfile.TemporaryDirectory() as tmp:
        r=subprocess.run([sys.executable,"-I",str(F/"generate_congruence049.py"),tmp],capture_output=True,text=True)
        if r.returncode:return ["generate_congruence049.py failed: "+r.stderr[-400:]]
        print(r.stderr.strip(),flush=True)
        for m in ("C49Prims","Congruence049H","Congruence049"):
            if (Path(tmp)/(m+".lean")).read_text()!=(F/(m+".lean")).read_text():
                return [m+".lean differs from generate_congruence049.py output"]
    return []

CHAIN={"DigammaBoxes":digamma_chain,"PrimeBoxes":trig_chain,"PoleBoxes":pole_boxes,
       "PoleConst":pole_series,"PoleSeries":pole_series,"EntryBoxes":entry_boxes,"EntryPairs":entry_boxes,
       "Congruence049H":congruence049,"Congruence049":congruence049,"C49Prims":congruence049}

pinned=json.loads(Path(T032).read_text())
assert pinned["status"]=="NATIVE_TAIL_WIRE_PASS"
assert list(pinned["modules"])==list(CLOSURE),"closure order differs from T032"
result={};ok=True
for mod,count in list(CLOSURE.items())+list(NATIVE.items()):
    src=F/(mod+".lean")
    if mod in GEN:
        src=Path(GEN[mod])/(mod+".lean")
        pins=dict((l.split()[1],l.split()[0]) for l in (Path(GEN[mod])/"SHA256SUMS").read_text().splitlines())
        assert T.sha(src)==pins["./"+mod+".lean"],"custody source differs from its SHA256SUMS: "+mod
    if mod in CLOSURE and T.sha(src)!=pinned["modules"][mod]["source_sha256"]:
        result[mod]={"status":"FAIL","issues":["source differs from T032 receipt"]};ok=False;print(mod,"FAIL source differs from T032");break
    if mod in CHAIN:
        issues=["no chain artifacts given"] if chains is None else CHAIN[mod]()
        if issues:
            result[mod]={"status":"FAIL","issues":issues};ok=False;print(mod,"FAIL",issues,flush=True);break
    shutil.copy(src,work);shutil.copy(src,out)
    start=time.time()
    extra=f":{digolean}" if mod in CHAIN else ""
    tmo="150m" if mod.startswith(("C49","Congruence")) else "60m"
    cmd=f'LEAN_PATH="{work}{extra}:$LEAN_PATH" timeout {tmo} lean -R cralp -o cralp/{mod}.olean cralp/{mod}.lean'
    r=subprocess.run(["lake","env","bash","-c",cmd],cwd=wl,capture_output=True,text=True)
    log=r.stdout+r.stderr;(out/"logs"/(mod+".log")).write_text(log)
    result[mod]=dict(T.audit((work/(mod+".lean")).read_text(),log,r.returncode,count),seconds=round(time.time()-start,1),source_sha256=T.sha(src))
    print(mod,result[mod]["status"],result[mod]["issues"][:5],flush=True)
    if mod.startswith(("C49","Congruence")):
        print("PROFILE",mod,flush=True)
        for line in log.splitlines():
            if " took " in line or ": error" in line:print("  "+line[:300])
    if mod in NATIVE:
        for line in log.splitlines():
            if "depends on axioms" in line or "does not depend on any axioms" in line:print("  ",line)
    if result[mod]["status"]!="PASS":
        print("ERRORS",mod);keep=False
        for line in log.splitlines():
            if re.match(r"^\S+\.lean:\d+:\d+: ",line):keep=": error" in line
            if keep:print("  "+line)
        sys.stdout.flush();ok=False;break
for x in ("lean-toolchain","lake-manifest.json"):shutil.copy(wl/x,out)
shutil.copy(F/"native_short_import_ci.py",out)
head=subprocess.run(["git","rev-parse","HEAD"],cwd=wl,capture_output=True,text=True).stdout.strip()
status="NATIVE_SHORT_IMPORT_PASS" if ok and all(result.get(m,{}).get("status")=="PASS" for m in list(CLOSURE)+list(NATIVE)) else "FAILED"
(out/"receipts.json").write_text(json.dumps({"status":status,"weil_lab_head":head,"pinned_closure_receipt":T032,"modules":result,
    "scope":"Kernel check of the genuine Short.lean import closure (TailWire, Attachment, ReturnBridge and pinned WeilDefect modules) and of the native-checks modules that import it. Conditional lemmas only: no CR-ALP-049 V entry is equated with a physical pairing, no Checks object is attached, no PSD claim. No admission."},indent=1)+"\n")
print(status,"weil-lab HEAD",head)
