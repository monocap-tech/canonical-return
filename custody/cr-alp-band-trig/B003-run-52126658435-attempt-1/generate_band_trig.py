#!/usr/bin/env python3
"""Band sine/cosine table for CR-ALP-049 (modes 86..205), same arithmetic as the 046 table: one Lean module per pair (j,n).

Usage: generate_band_trig.py SRC OUT PI_DATA LOG_DATA JLO JHI
"""
import hashlib,json,sys
from pathlib import Path
src,out,pi_data,log_data=map(Path,sys.argv[1:5]);jlo,jhi=map(int,sys.argv[5:7]);out.mkdir(parents=True,exist_ok=True)
assert 86<=jlo<=jhi<=205
raw=src.read_bytes();blob=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
assert blob=="554e7ab54da4545987d89aa660a4abe6c951cb63"
code=raw.decode();marker="# Euler-Maclaurin with derivative";assert code.count(marker)==1
env={"__file__":str(src.resolve()),"__name__":"alp046_bulk_trig"}
exec(compile(code.split(marker)[0],str(src),"exec"),env)
I,S=env["I"],env["S"];pi=env["PI"];one=I(1);NUF=env["NUF"];TP=env["TWO_PI"]
def ends(a):return [str(a.l),str(a.h)]
def box(a):return "⟨"+", ".join(ends(a))+"⟩"
def arr(rows):return ",\n  ".join(box(a) for a in rows)
def mulok(a,b,c):return all(c.l*S<=i*j<=c.h*S for i in (a.l,a.h) for j in (b.l,b.h))
def divok(a,b,c):return b.l>0 and all(c.l*j<=i*S<=c.h*j for i in (a.l,a.h) for j in (b.l,b.h))
assert ends(pi)==json.loads(pi_data.read_text())["cases"]["Pi"]["endpoints"]
logs=json.loads(log_data.read_text())["cases"]
LG={}
for n in (2,3,4,5,7,8,9):
    LG[n]=env["log"](I(n));assert ends(LG[n])==logs[str(n)]["endpoints"]
pairs={};hashes={}
for j in range(jlo,jhi+1):
    for n in (2,3,4,5,7,8,9):
        lg=LG[n];nu=j*NUF;x=nu*lg;p=round(x.mid()/TP.mid());per=p*TP;r=x-per;q=-r.sq()
        assert not r.l<=0<=r.h and r.up()<4 and p>=0
        assert mulok(I(j),NUF,nu) and mulok(nu,lg,x) and mulok(I(2*p),pi,per) and mulok(r,r,-q)
        tag=f"J{j:03d}N{n}";mod="Trig"+tag
        X=f"((({j}:ℤ):ℝ)*(Real.pi/(11/5))*Real.log {n})";P=f"(({p}:ℤ):ℝ)*(2*Real.pi)"
        lean=f"""import BulkTrigReceiver
import PrimeLogs
namespace CRALP.BulkTrig.{tag}
open Finset
open scoped BigOperators
open CRALP.GridTrace CRALP.SignedGridSeries CRALP.DirectedEvaluation CRALP.DirectedInterval
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def logBox : Grid := ⟨CRALP.PrimeLogs.N{n}.L,CRALP.PrimeLogs.N{n}.U⟩
def nu : Grid := {box(nu)}
def arg : Grid := {box(x)}
def periodic : Grid := {box(per)}
def reduced : Grid := {box(r)}
def q : Grid := {box(q)}
theorem red : Encl reduced ({X} - {P}) :=
  reducedSound {j} {p} nu arg periodic reduced (show Encl logBox (Real.log {n}) from CRALP.PrimeLogs.N{n}.actual)
    (by decide) (by decide) (by decide) (by decide)
"""
        rec={"j":j,"n":n,"period":p,"reduced":ends(r),"q":ends(q)}
        for name,initial,e in [("Sin",r,1),("Cos",one,0)]:
            t=initial;ts=[t];ms=[];z=t
            for i in range(399):
                d=(2*i+e+1)*(2*i+e+2);m=t*q;nt=m/d
                assert mulok(t,q,m) and divok(m,I(d),nt)
                ms.append(m);ts.append(nt);z+=nt;t=nt
            result=z.widen(1)
            assert ends(result)==ends(env["sincos"](x)[1-e])
            rec[name]=ends(result)
            start="reduced" if e==1 else "point 1"
            lean+=f"""namespace {name}
def ts : Array Grid := #[{arr(ts)}]
def ms : Array Grid := #[{arr(ms)}]
theorem tSize : ts.size = 400 := by decide
theorem mSize : ms.size = 399 := by decide
def t (i : ℕ) : Grid := if h : i < 400 then ts[i]'(by rw [tSize]; exact h) else ⟨1,0⟩
def mid (i : ℕ) : Grid := if h : i < 399 then ms[i]'(by rw [mSize]; exact h) else ⟨1,0⟩
def out : Grid := {box(result)}
theorem initial : t 0 = {start} := by decide
theorem allSteps : ∀ i : Fin 399, trigStep {e} q t mid i := by decide
theorem lowerSum : out.lo=(∑ i ∈ range 400, (t i).lo)-1 := by decide
theorem upperSum : out.hi=(∑ i ∈ range 400, (t i).hi)+1 := by decide
end {name}
"""
        for name in ("Sin","Cos"):
            f=name.lower()
            lean+=f"""theorem {f}Actual : Encl {name}.out (Real.{f} {X}) :=
  pair{name} {p} reduced q {name}.out {name}.t {name}.mid red (by decide) (by decide)
    {name}.initial {name}.allSteps {name}.lowerSum {name}.upperSum
"""
        lean+=f"end CRALP.BulkTrig.{tag}\n#print axioms CRALP.BulkTrig.{tag}.sinActual\n#print axioms CRALP.BulkTrig.{tag}.cosActual\n"
        data=lean.encode();(out/(mod+".lean")).write_bytes(data)
        hashes[mod+".lean"]=hashlib.sha256(data).hexdigest();pairs[tag]=rec
blob_out=(json.dumps({"source_blob":blob,"scale":str(S),"jlo":jlo,"jhi":jhi,"pairs":pairs},indent=1)+"\n").encode()
(out/"batch-results.json").write_bytes(blob_out);hashes["batch-results.json"]=hashlib.sha256(blob_out).hexdigest()
(out/"generated.sha256").write_text("".join(f"{hashes[k]}  {k}\n" for k in sorted(hashes)))
print("pairs",len(pairs),"period0",sum(v["period"]==0 for v in pairs.values()),"negative",sum(int(v["reduced"][1])<0 for v in pairs.values()))
