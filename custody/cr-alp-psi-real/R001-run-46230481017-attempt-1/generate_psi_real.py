#!/usr/bin/env python3
"""Original 046 psi_pair(x)[0] at x = 1/4, 1, 5/4, 3/2, and the Bernoulli identification module.

Usage: generate_psi_real.py SRC OUT PI_DATA LOG_DATA
"""
import hashlib,json,sys
from math import lcm
from pathlib import Path
src,out,pi_data,log_data=map(Path,sys.argv[1:5]);out.mkdir(parents=True,exist_ok=True)
raw=src.read_bytes();blob=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
assert blob=="554e7ab54da4545987d89aa660a4abe6c951cb63"
code=raw.decode();marker="def exp_pos(x):";assert code.count(marker)==1
env={"__file__":str(src.resolve()),"__name__":"alp046_psi_real"}
exec(compile(code.split(marker)[0],str(src),"exec"),env)
I,S,F,BER,LOG2=(env[k] for k in ("I","S","F","BER","LOG2"))
def pair(a):return (a.l,a.h)
def ends(a):return [str(a[0]),str(a[1])]
assert ends(pair(env["PI"]))==json.loads(pi_data.read_text())["cases"]["Pi"]["endpoints"]
assert ends(pair(LOG2))==json.loads(log_data.read_text())["reduced"]["2"]["endpoints"]
fl=lambda n,d:n//d
ce=lambda n,d:-((-n)//d)
def point(z):return (z*S,z*S)
def plus(a,b):return (a[0]+b[0],a[1]+b[1])
def minus(a,b):return (a[0]-b[1],a[1]-b[0])
def gmul(a,b):
    z=[x*y for x in a for y in b];return (fl(min(z),S),ce(max(z),S))
def gdiv(a,b):
    assert b[0]>0 and b[1]>0
    return (min(fl(x*S,y) for x in a for y in b),max(ce(x*S,y) for x in a for y in b))
def gsum(f,n):
    t=point(0)
    for i in range(n):t=plus(t,f(i))
    return t
def box(a):return f"⟨{a[0]}, {a[1]}⟩"
def arr(rows):return ",\n  ".join(box(a) for a in rows)
hashes={};results={}
def emit(name,text):
    data=text.encode();(out/name).write_bytes(data);hashes[name]=hashlib.sha256(data).hexdigest()

# Bernoulli identification: integer table N_k = D * B_k, k = 0..180, from the program's own list.
assert len(BER)==181
D=1
for b in BER:D=lcm(D,b.denominator)
table=[int(b*D) for b in BER]
assert all(F(t,D)==b for t,b in zip(table,BER))
emit("PsiBerLink.lean",f"""import BulkPsiReceiver
import PsiBer

/-! The numbers used for B_2, ..., B_180 are Mathlib's `bernoulli`. -/
namespace CRALP.PsiBerLink
open Finset
open scoped BigOperators
open CRALP.BulkPsi
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def D : ℤ := {D}
def nA : Array ℤ := #[{", ".join(map(str,table))}]
def tn (k : ℕ) : ℤ := nA.getD k 0

def chooseF (n k : ℕ) : ℕ := n.factorial / (k.factorial * (n-k).factorial)
theorem chooseF_eq {{n k : ℕ}} (h : k ≤ n) : chooseF n k = n.choose k :=
  (Nat.choose_eq_factorial_div_factorial h).symm

def rowSum (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | m+1 => rowSum n m + (chooseF (n+1) m : ℤ) * tn m

theorem rowSum_eq (n m : ℕ) : m ≤ n+1 →
    rowSum n m = ∑ k ∈ range m, ((n+1).choose k : ℤ) * tn k := by
  induction m with
  | zero =>
    intro _
    rw [Finset.sum_range_zero]
    rfl
  | succ m ih =>
    intro h
    rw [Finset.sum_range_succ, ← ih (by omega)]
    show rowSum n m + (chooseF (n+1) m : ℤ) * tn m = _
    have hm : m ≤ n+1 := by omega
    rw [chooseF_eq hm]

theorem rows : ∀ n : Fin 181, rowSum n.val (n.val+1) = if n.val = 0 then D else 0 := by
  decide +kernel

theorem link (n : ℕ) : n ≤ 180 → bernoulli n = (tn n : ℚ)/(D:ℚ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hD : (D:ℚ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by decide)
    have hr : rowSum n (n+1) = if n = 0 then D else 0 := rows ⟨n, by omega⟩
    rw [rowSum_eq n (n+1) le_rfl] at hr
    have hq : (∑ k ∈ range (n+1), ((n+1).choose k : ℚ) * (tn k : ℚ))
        = if n = 0 then (D:ℚ) else 0 := by exact_mod_cast hr
    have e : (∑ k ∈ range (n+1), ((n+1).choose k : ℚ) * ((tn k : ℚ)/(D:ℚ)))
        = (∑ k ∈ range (n+1), ((n+1).choose k : ℚ) * (tn k : ℚ))/(D:ℚ) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    have hT : (∑ k ∈ range (n+1), ((n+1).choose k : ℚ) * ((tn k : ℚ)/(D:ℚ)))
        = if n+1 = 1 then 1 else 0 := by
      rw [e, hq]
      by_cases h0 : n = 0
      · subst h0
        simp [hD]
      · have h1 : ¬ (n+1 = 1) := by omega
        rw [if_neg h0, if_neg h1, zero_div]
    have hB := sum_bernoulli (n+1)
    rw [Finset.sum_range_succ] at hB hT
    have hs : (∑ k ∈ range n, ((n+1).choose k : ℚ) * bernoulli k)
        = ∑ k ∈ range n, ((n+1).choose k : ℚ) * ((tn k : ℚ)/(D:ℚ)) :=
      Finset.sum_congr rfl (fun k hk => by
        have h := Finset.mem_range.1 hk
        rw [ih k h (by omega)])
    rw [hs] at hB
    have hc : (((n+1).choose n : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_succ n)).ne'
    exact mul_left_cancel₀ hc (add_left_cancel (hB.trans hT.symm))

theorem entries : ∀ i : Fin 90,
    0 < CRALP.PsiBer.dn i.val ∧ tn (2*(i.val+1)) * CRALP.PsiBer.dn i.val = CRALP.PsiBer.num i.val * D := by
  decide +kernel

theorem bernoulliLink (i : ℕ) (hi : i < 90) :
    ((CRALP.PsiBer.num i : ℤ) : ℚ)/((CRALP.PsiBer.dn i : ℤ) : ℚ) = bernoulli (2*(i+1)) := by
  have h := entries ⟨i, hi⟩
  have hd : ((CRALP.PsiBer.dn i : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h.1.ne'
  have hD : (D:ℚ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by decide)
  have hl : 2*(i+1) ≤ 180 := by omega
  rw [link _ hl, div_eq_div_iff hd hD]
  exact_mod_cast h.2.symm

theorem bR_eq (i : ℕ) (hi : i < 90) :
    bR CRALP.PsiBer.num CRALP.PsiBer.dn i = (bernoulli (2*(i+1)) : ℝ) := by
  have h := congrArg (fun q : ℚ => (q:ℝ)) (bernoulliLink i hi)
  unfold bR
  push_cast at h
  exact h

theorem bgR_eq (i : ℕ) (hi : i < 90) :
    bgR CRALP.PsiBer.num CRALP.PsiBer.dn i = (bernoulli (2*(i+1)) : ℝ)/(2*((i:ℝ)+1)) := by
  have h := bR_eq i hi
  unfold bR at h
  unfold bgR
  rw [← h, div_div]
  push_cast <;> ring

theorem reR_eq (Y Lr : ℝ) : reR CRALP.PsiBer.num CRALP.PsiBer.dn Y Lr
    = Lr-w0 Y 512/2-(∑ i ∈ range 90, (bernoulli (2*(i+1)) : ℝ)/(2*((i:ℝ)+1))*(pR Y i).1)
      -(∑ m ∈ range 512, w0 Y m) := by
  have e : (∑ i ∈ range 90, bgR CRALP.PsiBer.num CRALP.PsiBer.dn i*(pR Y i).1)
      = ∑ i ∈ range 90, (bernoulli (2*(i+1)) : ℝ)/(2*((i:ℝ)+1))*(pR Y i).1 :=
    Finset.sum_congr rfl (fun i hi => by rw [bgR_eq i (Finset.mem_range.1 hi)])
  unfold reR
  rw [e]

theorem imR_eq (Y Li : ℝ) : imR CRALP.PsiBer.num CRALP.PsiBer.dn Y Li
    = Li-w1 Y 512/2-(∑ i ∈ range 90, (bernoulli (2*(i+1)) : ℝ)/(2*((i:ℝ)+1))*(pR Y i).2)
      -(∑ m ∈ range 512, w1 Y m) := by
  have e : (∑ i ∈ range 90, bgR CRALP.PsiBer.num CRALP.PsiBer.dn i*(pR Y i).2)
      = ∑ i ∈ range 90, (bernoulli (2*(i+1)) : ℝ)/(2*((i:ℝ)+1))*(pR Y i).2 :=
    Finset.sum_congr rfl (fun i hi => by rw [bgR_eq i (Finset.mem_range.1 hi)])
  unfold imR
  rw [e]

theorem trR_eq (Y : ℝ) : trR CRALP.PsiBer.num CRALP.PsiBer.dn Y
    = w0 Y 512+wt Y 512/2
      +(∑ i ∈ range 90, (bernoulli (2*(i+1)) : ℝ)*((pR Y i).1*w0 Y 512-(pR Y i).2*w1 Y 512))
      +(∑ m ∈ range 512, wt Y m) := by
  have e : (∑ i ∈ range 90, bR CRALP.PsiBer.num CRALP.PsiBer.dn i*((pR Y i).1*w0 Y 512-(pR Y i).2*w1 Y 512))
      = ∑ i ∈ range 90, (bernoulli (2*(i+1)) : ℝ)*((pR Y i).1*w0 Y 512-(pR Y i).2*w1 Y 512) :=
    Finset.sum_congr rfl (fun i hi => by rw [bR_eq i (Finset.mem_range.1 hi)])
  unfold trR
  rw [e]

end CRALP.PsiBerLink
#print axioms CRALP.PsiBerLink.link
#print axioms CRALP.PsiBerLink.bernoulliLink
#print axioms CRALP.PsiBerLink.bR_eq
#print axioms CRALP.PsiBerLink.bgR_eq
#print axioms CRALP.PsiBerLink.reR_eq
#print axioms CRALP.PsiBerLink.imR_eq
#print axioms CRALP.PsiBerLink.trR_eq
""")

num=[BER[2*(i+1)].numerator for i in range(90)];dn=[BER[2*(i+1)].denominator for i in range(90)]
bg=[gdiv(point(num[i]),point(dn[i]*(2*(i+1)))) for i in range(90)]
for a in (1,4,5,6):
    sx=lambda m:gdiv(point(a+4*m),point(4))
    h=[]
    for m in range(513):
        d=gmul(sx(m),sx(m));h.append(gdiv(sx(m),d))
    xx=I(F(a,4))+512;total=gmul(sx(512),sx(512));assert total==pair(xx.sq())
    x=I(total[0],total[1],True);t0=x;k=0
    while x.l+x.h>4*S:x=x/2;k+=1
    assert x.l+x.h>=2*S
    red=t0/(2**k);assert pair(red)==pair(x)
    u=(red-1)/(red+1);v=u.sq();assert u.l>0 and u.up()<F(7,20)
    t=u;ts=[t];ms=[];z=I(0)
    for i in range(400):
        term=t/(2*i+1);nt=t*v;ms.append(term);ts.append(nt);z+=term;t=nt
    ser=(2*z).widen(1);full=ser+k*LOG2;lg=full/2
    assert pair(lg)==pair(env["log"](t0)/2)
    z0=h[512];u0=gmul(z0,z0);p=[u0]
    for i in range(89):p.append(gmul(p[-1],u0))
    re=minus(minus(minus(pair(lg),gdiv(z0,point(2))),gsum(lambda i:gmul(bg[i],p[i]),90)),gsum(lambda m:h[m],512))
    orig=pair(env["psi_pair"](I(F(a,4)))[0])
    assert (re[0]-10**50,re[1]+10**50)==orig,"differs from the original routine"
    tag=f"A{a}";mod="PsiReal"+tag
    defs="".join(f"def {n} : Grid := {box(b)}\n" for n,b in (("total",total),("red",pair(red)),("u",pair(u)),("v",pair(v)),("ser",pair(ser)),("full",pair(full)),("lr",pair(lg)),("z0",z0),("u0",u0),("re",re)))
    X=f"(eA {a} 512)"
    emit(mod+".lean",f"""import BulkPsiRealReceiver
import BulkLogReceiver
import PsiBerLink
namespace CRALP.PsiReal.{tag}
open Finset
open scoped BigOperators
open CRALP.GridTrace CRALP.SignedGridSeries CRALP.DirectedEvaluation CRALP.DirectedInterval
open CRALP.BulkPsi CRALP.BulkPsiReal CRALP.PsiBer
set_option maxRecDepth 200000
set_option maxHeartbeats 0
{defs}def ts : Array Grid := #[{arr([pair(b) for b in ts])}]
def ms : Array Grid := #[{arr([pair(b) for b in ms])}]
def ps : Array Grid := #[{arr(p)}]
theorem tSize : ts.size = 401 := by decide
theorem mSize : ms.size = 400 := by decide
def t (i : ℕ) : Grid := if h : i < 401 then ts[i]'(by rw [tSize]; exact h) else ⟨1,0⟩
def mid (i : ℕ) : Grid := if h : i < 400 then ms[i]'(by rw [mSize]; exact h) else ⟨1,0⟩
def p (i : ℕ) : Grid := ps.getD i ⟨1,0⟩
theorem initial : t 0 = u := by decide
theorem allSteps : ∀ i : Fin 400, logStep v t mid i := by decide
theorem lowerSum : ser.lo=2*(∑ i ∈ range 400, (mid i).lo)-1 := by decide
theorem upperSum : ser.hi=2*(∑ i ∈ range 400, (mid i).hi)+1 := by decide
theorem totalEq : total = denA {a} 512 := by decide +kernel
theorem berAll : ∀ i : Fin 90, berOK num dn i.val := by decide +kernel
theorem denPos : ∀ m : Fin 513, 0 < (denA {a} m.val).lo ∧ 0 < (denA {a} m.val).hi := by decide +kernel
theorem zEq : z0 = hA {a} 512 := by decide +kernel
theorem uEq : u0 = gmul z0 z0 := by decide +kernel
theorem p0Eq : p 0 = u0 := by decide +kernel
theorem powers : ∀ i : Fin 89, p (i.val+1) = gmul (p i.val) u0 := by decide +kernel
theorem reEq : re = reAG num dn {a} z0 lr p := by decide +kernel
theorem logX : Encl lr (Real.log {X}) := by
  have hx : 0 < {X} := eAPos (by decide) 512
  have hsum : Encl total ({X}*{X}) := by
    rw [totalEq]
    exact gmulSound (sxASound {a} 512) (sxASound {a} 512)
  have h : Encl lr (Real.log ({X}*{X})/2) :=
    CRALP.BulkLog.logFromSum {k} total red u v ser full lr t mid (mul_pos hx hx) hsum
      (by decide) (by decide) (by decide) (by decide) initial allSteps lowerSum upperSum
      (by decide) (by decide) (by decide)
  have e : Real.log ({X}*{X})/2 = Real.log {X} := by
    rw [Real.log_mul hx.ne' hx.ne']
    ring
  rw [e] at h
  exact h
theorem psiRealActual :
    Encl re (Real.log {X}-(1/{X})/2
      -(∑ i ∈ range 90, (bernoulli (2*(i+1)) : ℝ)/(2*((i:ℝ)+1))*((1/{X})*(1/{X}))^(i+1))
      -(∑ m ∈ range 512, 1/eA {a} m)) := by
  have h := realSound num dn {a} (by decide) z0 u0 lr re p logX berAll denPos
    zEq uEq p0Eq powers reEq
  have e : (∑ i ∈ range 90, bgR num dn i*((1/{X})*(1/{X}))^(i+1))
      = ∑ i ∈ range 90, (bernoulli (2*(i+1)) : ℝ)/(2*((i:ℝ)+1))*((1/{X})*(1/{X}))^(i+1) :=
    Finset.sum_congr rfl (fun i hi => by rw [CRALP.PsiBerLink.bgR_eq i (Finset.mem_range.1 hi)])
  rw [e] at h
  exact h
end CRALP.PsiReal.{tag}
#print axioms CRALP.PsiReal.{tag}.psiRealActual
""")
    results[tag]={"a":a,"k":k,"total":ends(total),"lr":ends(pair(lg)),"z0":ends(z0),"u0":ends(u0),"re":ends(re),"original":ends(orig)}
emit("psi-real-results.json",json.dumps({"source_blob":blob,"scale":str(S),"remainder_widening_raw":str(10**50),"D":str(D),"table":[str(t) for t in table],"arguments":results},indent=1)+"\n")
(out/"generated.sha256").write_text("".join(f"{hashes[k]}  {k}\n" for k in sorted(hashes)))
print("arguments",len(results),"k values",sorted({v["k"] for v in results.values()}),"D digits",len(str(D)))
