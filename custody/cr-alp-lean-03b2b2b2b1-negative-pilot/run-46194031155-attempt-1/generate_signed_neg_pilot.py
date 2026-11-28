#!/usr/bin/env python3
"""Original 046 sine/cosine pilot on two pairs with negative reduced argument.

(j,n)=(18,8): most negative reduced argument among the 595 pairs (ties (27,4),(54,2)).
(j,n)=(73,4): negative reduced argument closest to zero.
"""
import hashlib,json,sys
from pathlib import Path
src,out,pi_data,log_data=map(Path,sys.argv[1:5]);out.mkdir(parents=True,exist_ok=True)
raw=src.read_bytes();blob=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
assert blob=="554e7ab54da4545987d89aa660a4abe6c951cb63"
code=raw.decode();marker="# Euler-Maclaurin with derivative";assert code.count(marker)==1
env={"__file__":str(src.resolve()),"__name__":"alp046_signed_neg_pilot"}
exec(compile(code.split(marker)[0],str(src),"exec"),env)
I,S=env["I"],env["S"];pi=env["PI"];one=I(1);NUF=env["NUF"];TP=env["TWO_PI"]
def ends(a):return [str(a.l),str(a.h)]
def box(a):return "⟨"+", ".join(ends(a))+"⟩"
def arr(rows):return ",\n  ".join("⟨"+", ".join(a)+"⟩" for a in rows)
def mulok(a,b,c):return all(c.l*S<=i*j<=c.h*S for i in (a.l,a.h) for j in (b.l,b.h))
def divok(a,b,c):return b.l>0 and all(c.l*j<=i*S<=c.h*j for i in (a.l,a.h) for j in (b.l,b.h))
assert ends(pi)==json.loads(pi_data.read_text())["cases"]["Pi"]["endpoints"]
logs=json.loads(log_data.read_text())["cases"]
collar=I(2*env["a"]);assert divok(pi,collar,NUF)
PAIRS=[(18,8),(73,4)]
# Survey of all 595 pairs: confirm the two selections are the stated extremes.
survey=[]
for n in (2,3,4,5,7,8,9):
    l=env["log"](I(n))
    for j in range(1,86):
        x=j*NUF*l;r=x-round(x.mid()/TP.mid())*TP
        assert not r.l<=0<=r.h
        survey.append((r.mid(),j,n))
neg=[s for s in survey if s[0]<0]
assert len(survey)==595
assert min(neg)[0]==[s for s in survey if s[1:]==(18,8)][0][0]
assert max(neg)[1:]==(73,4)
lean=f"""import SignedGridSeries
import ConstPi
import PrimeLogs
namespace CRALP.SignedNegPilot
open Finset
open scoped BigOperators
open CRALP.GridTrace CRALP.SignedGridSeries CRALP.DirectedEvaluation CRALP.DirectedInterval
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def piBox : Grid := ⟨CRALP.ConstPi.L,CRALP.ConstPi.U⟩
def collar : Grid := {box(collar)}
def nu0 : Grid := {box(NUF)}
theorem collarSound : Encl collar (11/5) := by
  have h := pointSound 11
  have g := pointSound 5
  have hh := divSound h g (show divOK (point 11) (point 5) collar by decide)
  simpa only [Int.cast_ofNat] using hh
theorem nu0Sound : Encl nu0 (Real.pi/(11/5)) :=
  divSound (show Encl piBox Real.pi from CRALP.ConstPi.actual) collarSound (by decide)
"""
names=["collarSound","nu0Sound"];pairs={}
for j,n in PAIRS:
    lg=env["log"](I(n));assert ends(lg)==logs[str(n)]["endpoints"]
    nu=j*NUF;x=nu*lg;period=round(x.mid()/TP.mid());r=x-period*TP;q=-r.sq()
    assert r.h<0 and r.up()<4 and period>0
    assert mulok(I(j),NUF,nu) and mulok(nu,lg,x) and mulok(I(2*period),pi,period*TP) and mulok(r,r,-q)
    tag=f"P{j}N{n}";A=f"({j}*(Real.pi/(11/5))*Real.log {n}-({period}:ℤ)*(2*Real.pi))"
    traces={}
    for name,initial,e in [("Sin",r,1),("Cos",one,0)]:
        t=initial;ts=[t];ms=[];z=t
        for i in range(399):
            d=(2*i+e+1)*(2*i+e+2);m=t*q;nt=m/d
            assert mulok(t,q,m) and divok(m,I(d),nt)
            ms.append(m);ts.append(nt);z+=nt;t=nt
        result=z.widen(1)
        assert ends(result)==ends(env["sincos"](x)[1-e])
        traces[name]={"t":[ends(a) for a in ts],"mid":[ends(a) for a in ms],"out":ends(result),"width":str(result.h-result.l)}
    lean+=f"""namespace {tag}
def logBox : Grid := ⟨CRALP.PrimeLogs.N{n}.L,CRALP.PrimeLogs.N{n}.U⟩
def nu : Grid := {box(nu)}
def arg : Grid := {box(x)}
def periodic : Grid := {box(period*TP)}
def reduced : Grid := {box(r)}
def q : Grid := {box(q)}
theorem nuSound : Encl nu ({j}*(Real.pi/(11/5))) := by
  simpa only [Int.cast_ofNat] using mulSound (pointSound {j}) nu0Sound (show mulOK (point {j}) nu0 nu by decide)
theorem argSound : Encl arg ({j}*(Real.pi/(11/5))*Real.log {n}) :=
  mulSound nuSound (show Encl logBox (Real.log {n}) from CRALP.PrimeLogs.N{n}.actual) (by decide)
theorem periodicSound : Encl periodic (({period}:ℤ)*(2*Real.pi)) := by
  have h := mulSound (pointSound {2*period}) (show Encl piBox Real.pi from CRALP.ConstPi.actual) (show mulOK (point {2*period}) piBox periodic by decide)
  convert h using 1 <;> norm_num <;> ring
theorem reducedSound : Encl reduced {A} := by
  have he : reduced=minus arg periodic := by decide
  rw [he]
  exact minusSound argSound periodicSound
theorem qSound : Encl q (-({A}^2)) := by
  have h := mulSound reducedSound reducedSound (show mulOK reduced reduced (negative q) by decide)
  have he : negative (negative q)=q := by decide
  simpa only [he,pow_two] using negativeSound h
theorem reducedNegative : {A} < 0 := by
  have h : reduced.hi < 0 := by decide
  have h' : (reduced.hi:ℝ) < 0 := by exact_mod_cast h
  exact lt_of_le_of_lt reducedSound.2 (div_neg_of_neg_of_pos h' scalePosReal)
"""
    names.extend(f"{tag}.{k}" for k in ("nuSound","argSound","periodicSound","reducedSound","qSound","reducedNegative"))
    for name,e in [("Sin",1),("Cos",0)]:
        t=traces[name];fn=name.lower()
        start="reduced" if e==1 else "point 1"
        hs="reducedSound" if e==1 else "(by simpa only [Int.cast_one] using pointSound 1)"
        lean+=f"""namespace {name}
def ts : Array Grid := #[{arr(t["t"])}]
def ms : Array Grid := #[{arr(t["mid"])}]
theorem tSize : ts.size = 400 := by decide
theorem mSize : ms.size = 399 := by decide
def t (i : ℕ) : Grid := if h : i < 400 then ts[i]'(by rw [tSize]; exact h) else ⟨1,0⟩
def mid (i : ℕ) : Grid := if h : i < 399 then ms[i]'(by rw [mSize]; exact h) else ⟨1,0⟩
def out : Grid := ⟨{t["out"][0]},{t["out"][1]}⟩
theorem initial : t 0 = {start} := by decide
theorem allSteps : ∀ i : Fin 399, trigStep {e} q t mid i := by decide
theorem lowerSum : out.lo=(∑ i ∈ range 400, (t i).lo)-1 := by decide
theorem upperSum : out.hi=(∑ i ∈ range 400, (t i).hi)+1 := by decide
theorem actualReduced : Encl out (Real.{fn} {A}) := by
  have hg := absSound reducedSound (show absGuard reduced 4 1 by decide)
  have hg' : |{A}| ≤ 4/1 := by simpa only [Int.cast_one,Int.cast_ofNat] using hg
  have hg'' : |{A}| ≤ 4 := by simpa using hg'
  exact {fn}Trace q t mid out hg'' (by rw [initial]; exact {hs}) qSound allSteps lowerSum upperSum
theorem actual : Encl out (Real.{fn} ({j}*(Real.pi/(11/5))*Real.log {n})) :=
  {fn}PeriodAttach {period} actualReduced
end {name}
"""
        names.extend(f"{tag}.{name}.{k}" for k in ("tSize","mSize","initial","allSteps","lowerSum","upperSum","actualReduced","actual"))
    lean+=f"end {tag}\n"
    pairs[tag]={"j":j,"n":n,"period":period,"log":ends(lg),"nu":ends(nu),"arg":ends(x),"periodic":ends(period*TP),"reduced":ends(r),"q":ends(q),"traces":traces}
lean+="end CRALP.SignedNegPilot\n"+''.join(f"#print axioms CRALP.SignedNegPilot.{k}\n" for k in names)
(out/"SignedNegPilot.lean").write_text(lean)
data={"source_blob":blob,"scale":str(S),"pi":ends(pi),"collar":ends(collar),"nu0":ends(NUF),"negative_pairs":len(neg),"pairs":pairs,"names":len(names),"sha256":hashlib.sha256(lean.encode()).hexdigest()}
(out/"signed-neg-pilot.json").write_text(json.dumps(data,indent=2)+"\n")
print("negative",len(neg),"names",len(names),{k:(v["period"],{a:b["width"] for a,b in v["traces"].items()}) for k,v in pairs.items()})
