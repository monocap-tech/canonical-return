#!/usr/bin/env python3
"""Write Congruence049H.lean and Congruence049.lean: the CR-ALP-049 energy congruence
V^T H V ~ I on the literal form, both sectors.

Inputs, all reproduced here:
* 046's interval bank and entries, by importing src/audits/cr_alp_046_full_finite.py
  (pure Python); the bank bytes must hash to 046's recorded SHA-256;
* 049's rational trial inverse V (congruence049_V.json, rebuilt from that bank by
  049's recipe with congruence049_rebuild_V.py); 049's printed congruence errors are
  recomputed from it and must match 049's log to every printed digit.

Lean checks (kernel, no trust in these numbers): the Lean boxes of the entries lie in
046's intervals widened by 1e-70; the Lean boxes of 046's converted H lie in 046's bank
widened by 1e-47; then V^T H V - I has every row sum of absolute values <= 1e-12.

Writes C49Prims.lean, Congruence049H.lean, Congruence049.lean.
Usage: generate_congruence049.py OUT_DIR
"""
import sys,json,hashlib,inspect,io,contextlib
from pathlib import Path
F_=Path(__file__).resolve().parent;ROOT=F_.parent.parent
out=Path(sys.argv[1])
sys.path.insert(0,str(ROOT/"src"/"audits"))
with contextlib.redirect_stdout(io.StringIO()):
    import cr_alp_046_full_finite as M
S=M.S;assert S==10**340
def ce(n,d):return -((-n)//d)
# 046 bank, exactly as its __main__ writes it
bank=[];prim={}
src=inspect.getsource(M.build).replace(" order=ids[1:]+[k]"," PRIM[k]=dict(c=c,Hb=Hb,Hbb=Hbb,B=Bmass)\n order=ids[1:]+[k]",1)
ns=dict(vars(M));ns["PRIM"]=prim;exec(src,ns)
for k in (1,2):
    ids,H,Mass=ns["build"](k)
    for X in (H,Mass):
        for i in range(len(ids)):
            for j in range(i):X[i][j]=X[j][i]=M.I(max(X[i][j].l,X[j][i].l),min(X[i][j].h,X[j][i].h),True)
    bank.append(dict(parity=k,ids=ids,H=[[[v.l,v.h] for v in r] for r in H],M=[[[v.l,v.h] for v in r] for r in Mass]))
raw=(json.dumps(dict(scale=S,blocks=bank))+'\n').encode()
assert hashlib.sha256(raw).hexdigest()=='d877bf95dd203c9492174afcb48c91a90bb24d9e2f5bbb6ddce5138c83c52a22'
V={int(k):v for k,v in json.loads((F_/"congruence049_V.json").read_text()).items()}
# 049's own energy congruence error, recomputed as 049 does (bank cut to 10^100)
S1=10**100;dv=S//S1
def m1(x,y):z=(x[0]*y[0],x[0]*y[1],x[1]*y[0],x[1]*y[1]);return (min(z)//S1,ce(max(z),S1))
LOG={1:'1.6545155741734186e-54',2:'1.7300163492455415e-54'}
for bl in bank:
    k=bl['parity'];n=len(bl['ids']);H1=[[(l//dv,ce(h,dv)) for l,h in r] for r in bl['H']]
    Vs=[[(v*10**45,)*2 for v in r] for r in V[k]]
    HV=[[(sum(m1(H1[q][r],Vs[r][s])[0] for r in range(n)),sum(m1(H1[q][r],Vs[r][s])[1] for r in range(n))) for s in range(n)] for q in range(n)]
    err=0
    for p in range(n):
        t=0
        for s in range(n):
            lo=sum(m1(Vs[q][p],HV[q][s])[0] for q in range(n))-(S1 if p==s else 0)
            hi=sum(m1(Vs[q][p],HV[q][s])[1] for q in range(n))-(S1 if p==s else 0)
            t+=max(abs(lo),abs(hi))
        err=max(err,t)
    from fractions import Fraction
    assert repr(float(Fraction(err,S1)))==LOG[k],(k,float(Fraction(err,S1)))
# ---- exact mirror of the Lean grid operations
def gmul(a,b):z=(a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]);return (min(z)//S,ce(max(z),S))
def plus(a,b):return (a[0]+b[0],a[1]+b[1])
def minus(a,b):return (a[0]-b[1],a[1]-b[0])
def gsum(xs):
    acc=(0,0)
    for x in xs:acc=plus(acc,x)
    return acc
U1,M1=10**260,10**10   # entry literals: 046 interval widened by 1e-70
U2,M2=10**290,1000     # converted H literals: 046 bank widened by 1e-47
U3=10**260             # V^T-side literals of H V
JS=range(1,86)
def lit1(x):return (x[0]//U1-M1,ce(x[1],U1)+M1)
allp={}
for k in (1,2):
    for j in bank[k-1]['ids']:
        allp[j]=dict(ai=lit1((M.AI[j].l,M.AI[j].h)),dg=lit1((M.Hss(j,j).l,M.Hss(j,j).h)),
                     hb=lit1((prim[k]['Hb'][j].l,prim[k]['Hb'][j].h)),cm=lit1((prim[k]['c'][j].l,prim[k]['c'][j].h)))
hbbL={k:lit1((prim[k]['Hbb'].l,prim[k]['Hbb'].h)) for k in (1,2)}
bmL={k:lit1((prim[k]['B'].l,prim[k]['B'].h)) for k in (1,2)}
# frame order: frame index a is mode 2a+1 (parity 1) or 2a+2 (parity 2); bank and V are in saved order
PERM={}
for bl in bank:
    k=bl['parity'];PERM[k]=[bl['ids'].index(2*a+k) for a in range(len(bl['ids']))]
V={k:[V[k][PERM[k][a]] for a in range(len(PERM[k]))] for k in (1,2)}
HL={};WL={}
for bl in bank:
    k=bl['parity'];n=len(bl['ids']);P_=PERM[k]
    HL[k]=[[(bl['H'][P_[a]][P_[b]][0]//U2-M2,ce(bl['H'][P_[a]][P_[b]][1],U2)+M2) for b in range(n)] for a in range(n)]
    Hg=[[(a*U2,b*U2) for a,b in r] for r in HL[k]]
    Vg=[[(v*10**285,)*2 for v in r] for r in V[k]]
    W=[[gsum(gmul(Hg[q][r],Vg[r][s]) for r in range(n)) for s in range(n)] for q in range(n)]
    WL[k]=[[(w[0]//U3-1,ce(w[1],U3)+1) for w in r] for r in W]
    Wg=[[(a*U3,b*U3) for a,b in r] for r in WL[k]]
    worst=0
    for p in range(n):
        t=(0,0)
        for s in range(n):
            m=gsum(gmul(Vg[q][p],Wg[q][s]) for q in range(n))
            d=minus(m,((S if p==s else 0),)*2)
            t=plus(t,(0,max(abs(d[0]),abs(d[1]))))
        worst=max(worst,t[1])
    assert worst<=10**328,(k,worst)
    print("parity",k,"mirror row-sum bound",worst/S,file=sys.stderr)

def L(xs):return "["+", ".join(str(x) for x in xs)+"]"
def LL(rows):return "[\n    "+",\n    ".join(L(r) for r in rows)+"]"
NS=(2,3,4,5,7,8,9)
def par(j):return "true" if j%2 else "false"
def SC(j,kind):t=f"{j:03d}";return " ".join(f"CRALP.BulkTrig.J{t}N{n}.{kind}.out" for n in NS)
def dbox(j):t=f"{j:03d}";return f"hssDBox {par(j)} {j} (pdBox {j} {SC(j,'Sin')} {SC(j,'Cos')}) (minus d{t}.re logPiBox) (r2sBox {j} d{t})"
def hbox(j):t=f"{j:03d}";e=par(j);return f"hbBox {e} {j} (cmBox {e} {j}) (pmpBox {e} {j} {SC(j,'Cos')} {SC(j,'Sin')}) lamBox{t} (esB {e} {j} (gdiv d{t}.im (twoV {j})) lamBox{t})"
NF="CRALP.NativeFormAttachment";GE="CRALP.GammaEntries"
def enum(name,kind,par_,stmt,thm):
    js=[j for j in JS if j%2==par_]
    return f"""theorem {name} (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ 85) (hp : j % 2 = {par_}) :
    {stmt} := by
  interval_cases j <;> first | (exfalso; omega) | skip
  exacts [{", ".join(thm(j) for j in js)}]

"""
H=f"""import EntryPairs

/-!
# CR-ALP-049 energy congruence, part 1: 046's converted H on literal boxes

Sources: `src/audits/cr_alp_046_full_finite.py` (`build`, `convert`) and
`cr_alp_049_trial_inverse.py`. Generated by `generate_congruence049.py`.

* Entry literals: for every low mode j, kernel-checked boxes of `AI`, the diagonal
  `hss046 e j j`, `hb046 e j`, `cm e j`, and per sector `hbb046 e`, `Bm e`, lie inside
  046's own intervals widened by `10^-70` (`*_sub`).
* `HsT`, `HsF`: boxes for 046's converted matrix in saved order, built from those
  literals; their real targets `HsTR`, `HsFR` are `convR` of `hproj046`.
* `HLitT_encl`, `HLitF_encl`: 046's bank intervals, widened by `10^-47`, enclose the
  exact entries in both sectors.
-/

namespace CRALP.Congruence049H

open Finset CRALP.GridTrace CRALP.DirectedInterval CRALP.DirectedEvaluation CRALP.ResolventEnclosure
  CRALP.FrequencyBoxes CRALP.PrimeBoxes CRALP.PoleBoxes CRALP.DigammaBoxes CRALP.PoleConst
  CRALP.PoleSeries CRALP.EntryBoxes CRALP.EntryPairs

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-! ## Generic box lemmas -/

def inBox (a b : Grid) : Prop := b.lo ≤ a.lo ∧ a.hi ≤ b.hi

instance (a b : Grid) : Decidable (inBox a b) := inferInstanceAs (Decidable (_ ∧ _))

theorem widen_encl {{a b : Grid}} {{x : ℝ}} (h : Encl a x) (hs : inBox a b) : Encl b x := by
  unfold Encl Contains at h ⊢
  obtain ⟨h1, h2⟩ := h
  obtain ⟨s1, s2⟩ := hs
  have hS : (0:ℝ) < (logScale : ℝ) := scalePosReal
  constructor
  · refine le_trans ?_ h1
    unfold CRALP.GridTrace.val
    rw [div_le_div_iff₀ hS hS]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast s1) hS.le
  · refine le_trans h2 ?_
    unfold CRALP.GridTrace.val
    rw [div_le_div_iff₀ hS hS]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast s2) hS.le

theorem zero_encl : Encl (point 0) 0 := by
  have h := pointSound 0
  rwa [Int.cast_zero] at h

theorem ite_encl {{c : Prop}} [Decidable c] {{a : Grid}} {{x : ℝ}} (h : c → Encl a x) :
    Encl (if c then a else point 0) (if c then x else 0) := by
  by_cases hc : c
  · rw [if_pos hc, if_pos hc]; exact h hc
  · rw [if_neg hc, if_neg hc]; exact zero_encl

theorem hss046_symm (e : Bool) (i j : ℕ) : {NF}.hss046 e i j = {NF}.hss046 e j i := by
  unfold {NF}.hss046
  by_cases h : i = j
  · subst h; rfl
  · have h' : ¬ j = i := fun h'' => h h''.symm
    simp only [CRALP.Assemble.bE, h, h', ↓reduceIte]
    unfold CRALP.Assemble.bN
    have key : ∀ c x y z w : ℝ, c * (x - y) / (z - w) = c * (y - x) / (w - z) := by
      intro c x y z w
      rw [← neg_sub y x, ← neg_sub w z, mul_neg, neg_div_neg_eq]
    rw [key]
    ring

/-! ## Lean boxes of the entries, by mode -/

noncomputable def aiL (j : ℕ) : Grid := [{", ".join(f"aiB{j:03d}" for j in JS)}].getD (j - 1) ⟨0, 0⟩
noncomputable def dL (j : ℕ) : Grid := [{", ".join(f"({dbox(j)})" for j in JS)}].getD (j - 1) ⟨0, 0⟩
noncomputable def hbL (j : ℕ) : Grid := [{", ".join(f"({hbox(j)})" for j in JS)}].getD (j - 1) ⟨0, 0⟩
noncomputable def cmL (j : ℕ) : Grid := [{", ".join(f"cmBox {par(j)} {j}" for j in JS)}].getD (j - 1) ⟨0, 0⟩

"""
for nm,kind,stmt,thm in (("ai","ai","Encl (aiL j) ({GE}.AI {E} j)",lambda j:f"ai{j:03d}"),
                         ("dg","dg","Encl (dL j) ({NF}.hss046 {E} j j)",lambda j:f"hssD{j:03d}"),
                         ("hb","hb","Encl (hbL j) ({NF}.hb046 {E} j)",lambda j:f"hb{j:03d}"),
                         ("cm","cm","Encl (cmL j) ({GE}.cm {E} j)",lambda j:(f"cmT{j:03d}" if j%2 else f"cmF{j:03d}"))):
    for E,pp,suf in (("true",1,"T"),("false",0,"F")):
        H+=enum(f"{nm}_{suf}",kind,pp,stmt.replace("{E}",E).replace("{GE}",GE).replace("{NF}",NF),thm)
def rows(nm,A,B,n,sfx=None):
    T_=A[-1];t=""
    for q in range(n):t+=f"theorem {nm}{T_}S{q:02d} : ∀ r, r < {n} → inBox ({A} {q} r) ({B} {q} r) := by decide +kernel\n"
    t+=f"""theorem {nm}{T_}_sub (q : ℕ) (hq : q < {n}) : ∀ r, r < {n} → inBox ({A} q r) ({B} q r) := by
  interval_cases q
  exacts [{", ".join(f"{nm}{T_}S{q:02d}" for q in range(n))}]

"""
    return t
def subs():
    t=""
    for nm,L_,Lit in (("ai","aiL","aiLit"),("dg","dL","dLit"),("hb","hbL","hbLit"),("cm","cmL","cmLit")):
        for j in JS:t+=f"theorem {nm}S{j:03d} : inBox ({L_} {j}) ({Lit} {j}) := by decide +kernel\n"
        t+=f"""theorem {nm}_sub (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ 85) : inBox ({L_} j) ({Lit} j) := by
  interval_cases j
  exacts [{", ".join(f"{nm}S{j:03d}" for j in JS)}]

"""
    return t
def litlist(key,side):return L(allp[j][key][side] for j in JS)
H+=f"""/-! ## Literal boxes of the entries (046's intervals widened by 1e-70) -/

def aiLo : List ℤ := {litlist('ai',0)}
def aiHi : List ℤ := {litlist('ai',1)}
def dgLo : List ℤ := {litlist('dg',0)}
def dgHi : List ℤ := {litlist('dg',1)}
def hbLo : List ℤ := {litlist('hb',0)}
def hbHi : List ℤ := {litlist('hb',1)}
def cmLo : List ℤ := {litlist('cm',0)}
def cmHi : List ℤ := {litlist('cm',1)}

def lit1 (lo hi : List ℤ) (j : ℕ) : Grid := ⟨lo.getD (j - 1) 0 * 10 ^ 260, hi.getD (j - 1) 0 * 10 ^ 260⟩
def aiLit (j : ℕ) : Grid := lit1 aiLo aiHi j
def dLit (j : ℕ) : Grid := lit1 dgLo dgHi j
def hbLit (j : ℕ) : Grid := lit1 hbLo hbHi j
def cmLit (j : ℕ) : Grid := lit1 cmLo cmHi j
def hbbLit (e : Bool) : Grid :=
  if e then ⟨{hbbL[1][0]} * 10 ^ 260, {hbbL[1][1]} * 10 ^ 260⟩ else ⟨{hbbL[2][0]} * 10 ^ 260, {hbbL[2][1]} * 10 ^ 260⟩
def bmLit (e : Bool) : Grid :=
  if e then ⟨{bmL[1][0]} * 10 ^ 260, {bmL[1][1]} * 10 ^ 260⟩ else ⟨{bmL[2][0]} * 10 ^ 260, {bmL[2][1]} * 10 ^ 260⟩

{subs()}theorem hbb_subT : inBox (hbbBox true) (hbbLit true) := by decide +kernel
theorem hbb_subF : inBox (hbbBox false) (hbbLit false) := by decide +kernel
theorem bm_subT : inBox (bmBox true) (bmLit true) := by decide +kernel
theorem bm_subF : inBox (bmBox false) (bmLit false) := by decide +kernel
theorem dvv_pos : ∀ i, i < 86 → ∀ j, j < 86 → 1 ≤ i → i < j → 0 < (dvv i j).lo := by decide +kernel

/-! ## Generic assembly of 046's converted H -/

def hssL (i j : ℕ) : Grid :=
  if i = j then dLit i else if i < j then hssNBox i j (aiLit i) (aiLit j) else hssNBox j i (aiLit j) (aiLit i)

theorem hssL_encl (e : Bool) (good : ℕ → Prop)
    (hai : ∀ j, good j → Encl (aiLit j) ({GE}.AI e j))
    (hdg : ∀ j, good j → Encl (dLit j) ({NF}.hss046 e j j))
    (hdvv : ∀ i j, good i → good j → i < j → 0 < (dvv i j).lo)
    {{i j : ℕ}} (hi : good i) (hj : good j) : Encl (hssL i j) ({NF}.hss046 e i j) := by
  unfold hssL
  by_cases h1 : i = j
  · subst h1; rw [if_pos rfl]; exact hdg i hi
  · rw [if_neg h1]
    by_cases h2 : i < j
    · rw [if_pos h2]; exact hssN_box e h1 (hai i hi) (hai j hj) (hdvv i j hi hj h2)
    · rw [if_neg h2, hss046_symm]
      exact hssN_box e (fun h => h1 h.symm) (hai j hj) (hai i hi) (hdvv j i hj hi (by omega))

def hpBox (s hbi hbj hbb ci cj B : Grid) : Grid :=
  plus (minus (minus s (gmul (gdiv ci B) hbj)) (gmul (gdiv cj B) hbi))
    (gmul (gdiv (gmul ci cj) (gmul B B)) hbb)

theorem hpBox_sound {{s hbi hbj hbb ci cj B : Grid}} {{S Hi Hj Hbb Ci Cj Bv : ℝ}}
    (hs : Encl s S) (hhi : Encl hbi Hi) (hhj : Encl hbj Hj) (hhbb : Encl hbb Hbb)
    (hci : Encl ci Ci) (hcj : Encl cj Cj) (hb : Encl B Bv) (hB : 0 < B.lo)
    (hBB : 0 < (gmul B B).lo) :
    Encl (hpBox s hbi hbj hbb ci cj B) (S - Ci / Bv * Hj - Cj / Bv * Hi + Ci * Cj / Bv ^ 2 * Hbb) := by
  have hB' : 0 < B.lo ∧ 0 < B.hi := ⟨hB, hi_pos hb hB⟩
  have hBBe := gmulSound hb hb
  have hBB' : 0 < (gmul B B).lo ∧ 0 < (gmul B B).hi := ⟨hBB, hi_pos hBBe hBB⟩
  have h := plusSound (minusSound (minusSound hs (gmulSound (gdivSound hci hb hB') hhj))
    (gmulSound (gdivSound hcj hb hB') hhi)) (gmulSound (gdivSound (gmulSound hci hcj) hBBe hBB') hhbb)
  rw [show Bv ^ 2 = Bv * Bv by ring]
  exact h

def hpL (e : Bool) (i j : ℕ) : Grid :=
  hpBox (hssL i j) (hbLit i) (hbLit j) (hbbLit e) (cmLit i) (cmLit j) (bmLit e)

theorem hp_encl (e : Bool) (good : ℕ → Prop)
    (hai : ∀ j, good j → Encl (aiLit j) ({GE}.AI e j))
    (hdg : ∀ j, good j → Encl (dLit j) ({NF}.hss046 e j j))
    (hhb : ∀ j, good j → Encl (hbLit j) ({NF}.hb046 e j))
    (hcm : ∀ j, good j → Encl (cmLit j) ({GE}.cm e j))
    (hbb : Encl (hbbLit e) ({NF}.hbb046 e)) (hbm : Encl (bmLit e) (CRALP.PoleGamma.Bm e))
    (hdvv : ∀ i j, good i → good j → i < j → 0 < (dvv i j).lo)
    (hB : 0 < (bmLit e).lo) (hBB : 0 < (gmul (bmLit e) (bmLit e)).lo)
    {{i j : ℕ}} (hi : good i) (hj : good j) : Encl (hpL e i j) ({NF}.hproj046 e i j) := by
  unfold {NF}.hproj046
  exact hpBox_sound (hssL_encl e good hai hdg hdvv hi hj) (hhb i hi) (hhb j hj) hbb
    (hcm i hi) (hcm j hj) hbm hB hBB

def lamL (e : Bool) (k m : ℕ) : Grid :=
  if e then gdiv (cmLit m) (cmLit k) else gdiv (negative (cmLit m)) (negative (cmLit k))

theorem lam_encl (e : Bool) {{k m : ℕ}} {{ck cmv : ℝ}} (hk : Encl (cmLit k) ck) (hm : Encl (cmLit m) cmv)
    (hpos : 0 < (if e then cmLit k else negative (cmLit k)).lo) :
    Encl (lamL e k m) (cmv / ck) := by
  unfold lamL
  cases e
  · rw [if_neg (show ¬ (false = true) by decide)] at hpos ⊢
    have hn := negativeSound hk
    have h := gdivSound (negativeSound hm) hn ⟨hpos, hi_pos hn hpos⟩
    rwa [neg_div_neg_eq] at h
  · rw [if_pos (rfl : true = true)] at hpos ⊢
    exact gdivSound hm hk ⟨hpos, hi_pos hk hpos⟩

def convBox (hp : ℕ → ℕ → Grid) (lam : ℕ → Grid) (k i j : ℕ) : Grid :=
  plus (minus (minus (hp i j) (if i ≠ k then gmul (lam i) (hp k j) else point 0))
      (if j ≠ k then gmul (lam j) (hp i k) else point 0))
    (if i ≠ k ∧ j ≠ k then gmul (gmul (lam i) (lam j)) (hp k k) else point 0)

noncomputable def convR (hp : ℕ → ℕ → ℝ) (lam : ℕ → ℝ) (k i j : ℕ) : ℝ :=
  hp i j - (if i ≠ k then lam i * hp k j else 0) - (if j ≠ k then lam j * hp i k else 0)
    + (if i ≠ k ∧ j ≠ k then lam i * lam j * hp k k else 0)

theorem conv_encl {{hp : ℕ → ℕ → Grid}} {{hpR : ℕ → ℕ → ℝ}} {{lam : ℕ → Grid}} {{lamR : ℕ → ℝ}}
    {{k i j : ℕ}} (h1 : Encl (hp i j) (hpR i j)) (h2 : Encl (hp k j) (hpR k j))
    (h3 : Encl (hp i k) (hpR i k)) (h4 : Encl (hp k k) (hpR k k))
    (hli : Encl (lam i) (lamR i)) (hlj : Encl (lam j) (lamR j)) :
    Encl (convBox hp lam k i j) (convR hpR lamR k i j) := by
  unfold convBox convR
  exact plusSound (minusSound (minusSound h1 (ite_encl fun _ => gmulSound hli h2))
    (ite_encl fun _ => gmulSound hlj h3)) (ite_encl fun _ => gmulSound (gmulSound hli hlj) h4)

/-! ## The two sectors in saved order -/

def modeT (q : ℕ) : ℕ := 2 * q + 1
def modeF (q : ℕ) : ℕ := 2 * q + 2
abbrev goodT (j : ℕ) : Prop := 1 ≤ j ∧ j ≤ 85 ∧ j % 2 = 1
abbrev goodF (j : ℕ) : Prop := 1 ≤ j ∧ j ≤ 85 ∧ j % 2 = 0

theorem modeT_good (q : ℕ) (hq : q < 43) : goodT (modeT q) := by
  unfold goodT modeT; omega
theorem modeF_good (q : ℕ) (hq : q < 42) : goodF (modeF q) := by
  unfold goodF modeF; omega

theorem haiT (j : ℕ) (h : goodT j) : Encl (aiLit j) ({GE}.AI true j) :=
  widen_encl (ai_T j h.1 h.2.1 h.2.2) (ai_sub j h.1 h.2.1)
theorem haiF (j : ℕ) (h : goodF j) : Encl (aiLit j) ({GE}.AI false j) :=
  widen_encl (ai_F j h.1 h.2.1 h.2.2) (ai_sub j h.1 h.2.1)
theorem hdgT (j : ℕ) (h : goodT j) : Encl (dLit j) ({NF}.hss046 true j j) :=
  widen_encl (dg_T j h.1 h.2.1 h.2.2) (dg_sub j h.1 h.2.1)
theorem hdgF (j : ℕ) (h : goodF j) : Encl (dLit j) ({NF}.hss046 false j j) :=
  widen_encl (dg_F j h.1 h.2.1 h.2.2) (dg_sub j h.1 h.2.1)
theorem hhbT (j : ℕ) (h : goodT j) : Encl (hbLit j) ({NF}.hb046 true j) :=
  widen_encl (hb_T j h.1 h.2.1 h.2.2) (hb_sub j h.1 h.2.1)
theorem hhbF (j : ℕ) (h : goodF j) : Encl (hbLit j) ({NF}.hb046 false j) :=
  widen_encl (hb_F j h.1 h.2.1 h.2.2) (hb_sub j h.1 h.2.1)
theorem hcmT (j : ℕ) (h : goodT j) : Encl (cmLit j) ({GE}.cm true j) :=
  widen_encl (cm_T j h.1 h.2.1 h.2.2) (cm_sub j h.1 h.2.1)
theorem hcmF (j : ℕ) (h : goodF j) : Encl (cmLit j) ({GE}.cm false j) :=
  widen_encl (cm_F j h.1 h.2.1 h.2.2) (cm_sub j h.1 h.2.1)
theorem hbbLT : Encl (hbbLit true) ({NF}.hbb046 true) := widen_encl (hbb_box true) hbb_subT
theorem hbbLF : Encl (hbbLit false) ({NF}.hbb046 false) := widen_encl (hbb_box false) hbb_subF
theorem hbmLT : Encl (bmLit true) (CRALP.PoleGamma.Bm true) := widen_encl (bm_encl true) bm_subT
theorem hbmLF : Encl (bmLit false) (CRALP.PoleGamma.Bm false) := widen_encl (bm_encl false) bm_subF
theorem hdvvT (i j : ℕ) (hi : goodT i) (hj : goodT j) (h : i < j) : 0 < (dvv i j).lo :=
  dvv_pos i (by have := hi.2.1; omega) j (by have := hj.2.1; omega) hi.1 h
theorem hdvvF (i j : ℕ) (hi : goodF i) (hj : goodF j) (h : i < j) : 0 < (dvv i j).lo :=
  dvv_pos i (by have := hi.2.1; omega) j (by have := hj.2.1; omega) hi.1 h
theorem hBT : 0 < (bmLit true).lo := by decide +kernel
theorem hBF : 0 < (bmLit false).lo := by decide +kernel
theorem hBBT : 0 < (gmul (bmLit true) (bmLit true)).lo := by decide +kernel
theorem hBBF : 0 < (gmul (bmLit false) (bmLit false)).lo := by decide +kernel
theorem hLT : 0 < (if true then cmLit 1 else negative (cmLit 1)).lo := by decide +kernel
theorem hLF : 0 < (if false then cmLit 2 else negative (cmLit 2)).lo := by decide +kernel

def HsT (q r : ℕ) : Grid := convBox (hpL true) (lamL true 1) 1 (modeT q) (modeT r)
def HsF (q r : ℕ) : Grid := convBox (hpL false) (lamL false 2) 2 (modeF q) (modeF r)
noncomputable def HsTR (q r : ℕ) : ℝ :=
  convR ({NF}.hproj046 true) (fun m => {GE}.cm true m / {GE}.cm true 1) 1 (modeT q) (modeT r)
noncomputable def HsFR (q r : ℕ) : ℝ :=
  convR ({NF}.hproj046 false) (fun m => {GE}.cm false m / {GE}.cm false 2) 2 (modeF q) (modeF r)

theorem HsT_encl (q r : ℕ) (hq : q < 43) (hr : r < 43) : Encl (HsT q r) (HsTR q r) := by
  have g1 := modeT_good q hq
  have g2 := modeT_good r hr
  have gk : goodT 1 := modeT_good 0 (by norm_num)
  have hp : ∀ {{i j : ℕ}}, goodT i → goodT j → Encl (hpL true i j) ({NF}.hproj046 true i j) :=
    fun hi hj => hp_encl true goodT haiT hdgT hhbT hcmT hbbLT hbmLT hdvvT hBT hBBT hi hj
  unfold HsT HsTR
  exact conv_encl (hp g1 g2) (hp gk g2) (hp g1 gk) (hp gk gk)
    (lam_encl true (hcmT 1 gk) (hcmT _ g1) hLT) (lam_encl true (hcmT 1 gk) (hcmT _ g2) hLT)

theorem HsF_encl (q r : ℕ) (hq : q < 42) (hr : r < 42) : Encl (HsF q r) (HsFR q r) := by
  have g1 := modeF_good q hq
  have g2 := modeF_good r hr
  have gk : goodF 2 := modeF_good 0 (by norm_num)
  have hp : ∀ {{i j : ℕ}}, goodF i → goodF j → Encl (hpL false i j) ({NF}.hproj046 false i j) :=
    fun hi hj => hp_encl false goodF haiF hdgF hhbF hcmF hbbLF hbmLF hdvvF hBF hBBF hi hj
  unfold HsF HsFR
  exact conv_encl (hp g1 g2) (hp gk g2) (hp g1 gk) (hp gk gk)
    (lam_encl false (hcmF 2 gk) (hcmF _ g1) hLF) (lam_encl false (hcmF 2 gk) (hcmF _ g2) hLF)

/-! ## 046's bank intervals, widened by 1e-47, in saved order -/

def hLoT : List (List ℤ) := {LL([a for a,b in r] for r in HL[1])}
def hHiT : List (List ℤ) := {LL([b for a,b in r] for r in HL[1])}
def hLoF : List (List ℤ) := {LL([a for a,b in r] for r in HL[2])}
def hHiF : List (List ℤ) := {LL([b for a,b in r] for r in HL[2])}

def lit2 (lo hi : List (List ℤ)) (q r : ℕ) : Grid :=
  ⟨(lo.getD q []).getD r 0 * 10 ^ 290, (hi.getD q []).getD r 0 * 10 ^ 290⟩
def HLitT (q r : ℕ) : Grid := lit2 hLoT hHiT q r
def HLitF (q r : ℕ) : Grid := lit2 hLoF hHiF q r

{rows("hs","HsT","HLitT",43)}{rows("hs","HsF","HLitF",42)}
theorem HLitT_encl (q r : ℕ) (hq : q < 43) (hr : r < 43) : Encl (HLitT q r) (HsTR q r) :=
  widen_encl (HsT_encl q r hq hr) (hsT_sub q hq r hr)
theorem HLitF_encl (q r : ℕ) (hq : q < 42) (hr : r < 42) : Encl (HLitF q r) (HsFR q r) :=
  widen_encl (HsF_encl q r hq hr) (hsF_sub q hq r hr)

end CRALP.Congruence049H

"""
cut="/-! ## Generic assembly of 046's converted H -/"
P,H2=H.split(cut)
P=P.replace("""* `HsT`, `HsF`: boxes for 046's converted matrix in saved order, built from those
  literals; their real targets `HsTR`, `HsFR` are `convR` of `hproj046`.
* `HLitT_encl`, `HLitF_encl`: 046's bank intervals, widened by `10^-47`, enclose the
  exact entries in both sectors.
""","",1)
P=P.replace("namespace CRALP.Congruence049H","namespace CRALP.C49Prims",1).replace(
  "# CR-ALP-049 energy congruence, part 1: 046's converted H on literal boxes","# CR-ALP-049 energy congruence, part 1a: literal boxes of the entries",1)
PN=["widen_encl","ite_encl","hss046_symm","ai_sub","dg_sub","hb_sub","cm_sub","hbb_subT","hbb_subF","bm_subT","bm_subF","dvv_pos"]
P+="end CRALP.C49Prims\n\n"+"".join(f"#print axioms CRALP.C49Prims.{n}\n" for n in PN)
(out/"C49Prims.lean").write_text(P)
H2=f"""import C49Prims

/-!
# CR-ALP-049 energy congruence, part 1b: 046's converted H

Generated by `generate_congruence049.py`. Uses the entry literals of `C49Prims`.
`HsT`, `HsF` box 046's converted matrix in saved order; `HLitT_encl`, `HLitF_encl`:
046's bank intervals, widened by `10^-47`, enclose the exact entries `HsTR`, `HsFR`
(`convR` of `hproj046`) in both sectors.
-/

namespace CRALP.Congruence049H

open Finset CRALP.GridTrace CRALP.DirectedInterval CRALP.DirectedEvaluation CRALP.ResolventEnclosure
  CRALP.FrequencyBoxes CRALP.PrimeBoxes CRALP.PoleBoxes CRALP.DigammaBoxes CRALP.PoleConst
  CRALP.PoleSeries CRALP.EntryBoxes CRALP.EntryPairs CRALP.C49Prims

set_option maxRecDepth 200000
set_option maxHeartbeats 0

"""+cut+H2
HN=["hssL_encl","hp_encl","lam_encl","conv_encl","HsT_encl","HsF_encl","hsT_sub","hsF_sub","HLitT_encl","HLitF_encl"]
H2+="".join(f"#print axioms CRALP.Congruence049H.{n}\n" for n in HN)
(out/"Congruence049H.lean").write_text(H2)

C=f"""import Congruence049H

/-!
# CR-ALP-049 energy congruence, part 2: VᵀHV ≈ I on the literal form

`V` is 049's rational trial inverse (entries `VtabT`, `VtabF` over `10^55`), with its rows
put in frame order (row `a` is mode `2a+1`, resp. `2a+2`; 049 saves them with the pivot mode
last). For column `p`, `colT p` is the literal Short.Frame vector with coefficients `V[·,p]`
in 046's pivoted pole-null basis; it is 049's saved-order column by
`NativeRowAttachment.source_column_even`/`_odd`.

* `congruence_even`, `congruence_odd`: for every column `p`,
  `∑ s |Bs F (col p) (col s) - δ p s| ≤ 1/10^12`, with `Bs` the literal form.
  This is 049's accepted bound `energy_congruence_error < 1e-12`.
-/

namespace CRALP.Congruence049

open Finset CRALP.GridTrace CRALP.DirectedInterval CRALP.DirectedEvaluation CRALP.ResolventEnclosure
  CRALP.C49Prims CRALP.Congruence049H CRALP.Assembly CRALP.Attachment CRALP.Short CRALP.Assemble
  CRALP.NativeRowAttachment CRALP.NativeFormAttachment CRALP.NativePhysicalPivot

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-! ## Generic lemmas -/

theorem vpt_encl (z : ℤ) : Encl ⟨z * 10 ^ 285, z * 10 ^ 285⟩ ((z : ℝ) / 10 ^ 55) := by
  have h : CRALP.GridTrace.val (z * 10 ^ 285) = (z : ℝ) / 10 ^ 55 := by
    have e : ((logScale : ℤ) : ℝ) = (10 : ℝ) ^ 55 * (10 : ℝ) ^ 285 := by
      rw [← pow_add]; unfold logScale; norm_num
    unfold CRALP.GridTrace.val
    rw [e, Int.cast_mul, Int.cast_pow]
    simp only [Int.cast_ofNat]
    exact mul_div_mul_right _ _ (by positivity)
  show Contains (CRALP.GridTrace.val (z * 10 ^ 285)) (CRALP.GridTrace.val (z * 10 ^ 285)) _
  rw [h]
  unfold Contains
  exact ⟨le_rfl, le_rfl⟩

def absBox (g : Grid) : Grid := ⟨0, max |g.lo| |g.hi|⟩

theorem absBox_encl {{g : Grid}} {{x : ℝ}} (h : Encl g x) : Encl (absBox g) |x| := by
  unfold Encl Contains at h ⊢
  obtain ⟨h1, h2⟩ := h
  have hS : (0:ℝ) < (logScale : ℝ) := scalePosReal
  have e1 : -(max |g.lo| |g.hi|) ≤ g.lo := by
    have := neg_abs_le g.lo
    have := le_max_left |g.lo| |g.hi|
    linarith
  have e2 : g.hi ≤ max |g.lo| |g.hi| := le_trans (le_abs_self _) (le_max_right _ _)
  show CRALP.GridTrace.val 0 ≤ |x| ∧ |x| ≤ CRALP.GridTrace.val (max |g.lo| |g.hi|)
  constructor
  · unfold CRALP.GridTrace.val; rw [Int.cast_zero, zero_div]; exact abs_nonneg x
  · unfold CRALP.GridTrace.val at h1 h2 ⊢
    refine abs_le.mpr ⟨?_, ?_⟩
    · have : ((-(max |g.lo| |g.hi|) : ℤ) : ℝ) / logScale ≤ (g.lo : ℝ) / logScale := by
        rw [div_le_div_iff₀ hS hS]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast e1) hS.le
      rw [Int.cast_neg, neg_div] at this
      linarith
    · have : (g.hi : ℝ) / logScale ≤ ((max |g.lo| |g.hi| : ℤ) : ℝ) / logScale := by
        rw [div_le_div_iff₀ hS hS]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast e2) hS.le
      linarith

def deltaBox (p s : ℕ) : Grid := point (if p = s then 1 else 0)

theorem delta_encl (p s : ℕ) : Encl (deltaBox p s) (if p = s then 1 else 0) := by
  unfold deltaBox
  split_ifs
  · simpa using pointSound 1
  · simpa using pointSound 0

theorem conv046_eq {{n : ℕ}} (X : Fin n → Fin n → ℝ) (lam : Fin n → ℝ) (p a b : Fin n)
    (hpR : ℕ → ℕ → ℝ) (lamR : ℕ → ℝ) (f : Fin n → ℕ) (k : ℕ)
    (hf : ∀ x, x = p ↔ f x = k) (hX : ∀ x y, X x y = hpR (f x) (f y))
    (hl : ∀ x, lam x = lamR (f x)) :
    conv046 X lam p a b = convR hpR lamR k (f a) (f b) := by
  have h1 : (a ≠ p) ↔ (f a ≠ k) := not_congr (hf a)
  have h2 : (b ≠ p) ↔ (f b ≠ k) := not_congr (hf b)
  have hfp : f p = k := (hf p).1 rfl
  unfold conv046 convR
  rw [hX a b, hX p b, hX a p, hX p p, hl a, hl b, hfp]
  by_cases ha : a = p <;> by_cases hb : b = p <;> simp [ha, hb, ← hf a, ← hf b, hfp] <;> ring

"""
def wrows(T,n):
    t="".join(f"theorem w{T}S{q:02d} : ∀ s, s < {n} → inBox (Wcomp{T} {q} s) (WLit{T} {q} s) := by decide +kernel\n" for q in range(n))
    return t+f"""theorem w{T}_sub (q : ℕ) (hq : q < {n}) : ∀ s, s < {n} → inBox (Wcomp{T} q s) (WLit{T} q s) := by
  interval_cases q
  exacts [{", ".join(f"w{T}S{q:02d}" for q in range(n))}]

"""
def rrows(T,n):
    t="".join(f"theorem r{T}S{p:02d} : (row{T} {p}).hi ≤ 10 ^ 328 := by decide +kernel\n" for p in range(n))
    return t+f"""theorem r{T} (p : ℕ) (hp : p < {n}) : (row{T} p).hi ≤ 10 ^ 328 := by
  interval_cases p
  exacts [{", ".join(f"r{T}S{p:02d}" for p in range(n))}]

"""
def sector(T,n,k,frame,p0,ceq,e):
    Vt=V[1 if T=="T" else 2]
    return f"""/-! ## Sector {T} ({frame}) -/

def Vtab{T} : List (List ℤ) := {LL(Vt)}
def Vint{T} (q p : ℕ) : ℤ := (Vtab{T}.getD q []).getD p 0
def Vg{T} (q p : ℕ) : Grid := ⟨Vint{T} q p * 10 ^ 285, Vint{T} q p * 10 ^ 285⟩
noncomputable def Vr{T} (q p : ℕ) : ℝ := (Vint{T} q p : ℝ) / 10 ^ 55
theorem Vg{T}_encl (q p : ℕ) : Encl (Vg{T} q p) (Vr{T} q p) := vpt_encl _

def Wcomp{T} (q s : ℕ) : Grid := gsum (fun r => gmul (HLit{T} q r) (Vg{T} r s)) {n}
noncomputable def WR{T} (q s : ℕ) : ℝ := ∑ r ∈ range {n}, Hs{T}R q r * Vr{T} r s
theorem Wcomp{T}_encl (q s : ℕ) (hq : q < {n}) : Encl (Wcomp{T} q s) (WR{T} q s) :=
  gsumSound _ _ {n} (fun r hr => gmulSound (HLit{T}_encl q r hq hr) (Vg{T}_encl r s))

def wLo{T} : List (List ℤ) := {LL([a for a,b in r] for r in WL[1 if T=="T" else 2])}
def wHi{T} : List (List ℤ) := {LL([b for a,b in r] for r in WL[1 if T=="T" else 2])}
def WLit{T} (q s : ℕ) : Grid :=
  ⟨(wLo{T}.getD q []).getD s 0 * 10 ^ 260, (wHi{T}.getD q []).getD s 0 * 10 ^ 260⟩
{wrows(T,n)}
def Mbox{T} (p s : ℕ) : Grid := gsum (fun q => gmul (Vg{T} q p) (WLit{T} q s)) {n}
noncomputable def MR{T} (p s : ℕ) : ℝ := ∑ q ∈ range {n}, Vr{T} q p * WR{T} q s
theorem Mbox{T}_encl (p s : ℕ) (hs : s < {n}) : Encl (Mbox{T} p s) (MR{T} p s) :=
  gsumSound _ _ {n} (fun q hq => gmulSound (Vg{T}_encl q p)
    (widen_encl (Wcomp{T}_encl q s hq) (w{T}_sub q hq s hs)))

def row{T} (p : ℕ) : Grid := gsum (fun s => absBox (minus (Mbox{T} p s) (deltaBox p s))) {n}
{rrows(T,n)}
theorem row_bound{T} (p : ℕ) (hp : p < {n}) :
    ∑ s ∈ range {n}, |MR{T} p s - (if p = s then 1 else 0)| ≤ 1 / 10 ^ 12 := by
  have h := gsumSound (fun s => absBox (minus (Mbox{T} p s) (deltaBox p s)))
    (fun s => |MR{T} p s - (if p = s then 1 else 0)|) {n}
    (fun s hs => absBox_encl (minusSound (Mbox{T}_encl p s hs) (delta_encl p s)))
  unfold Encl Contains at h
  refine le_trans h.2 ?_
  have h2 : ((row{T} p).hi : ℝ) ≤ (10 : ℝ) ^ 328 := by exact_mod_cast r{T} p hp
  unfold CRALP.GridTrace.val
  rw [div_le_iff₀ scalePosReal]
  have e3 : ((logScale : ℤ) : ℝ) = (10 : ℝ) ^ 328 * (10 : ℝ) ^ 12 := by
    rw [← pow_add]; unfold logScale; norm_num
  rw [e3, one_div, inv_mul_eq_div, mul_div_assoc, div_self (pow_ne_zero 12 (by norm_num : (10:ℝ) ≠ 0)), mul_one]
  exact h2

theorem conv_framed{T} (a b : Fin {frame}.n) :
    conv046 (fun a b => hproj046 {e} ({frame}.idx a) ({frame}.idx b))
        (fun a => c {frame} ({frame}.idx a) / c {frame} ({frame}.idx {p0}))
        {p0} a b = Hs{T}R a b := by
  have hidx : ∀ a : Fin {frame}.n, {frame}.idx a = 2 * (a : ℕ) + {k} := fun a => rfl
  have hf : ∀ x : Fin {frame}.n, x = {p0} ↔ {frame}.idx x = {k} := by
    intro x
    rw [hidx]
    constructor
    · rintro rfl; rfl
    · intro h; apply Fin.ext; show (x : ℕ) = 0; omega
  have hX : ∀ x y : Fin {frame}.n, (fun a b => hproj046 {e} ({frame}.idx a) ({frame}.idx b)) x y
      = hproj046 {e} ({frame}.idx x) ({frame}.idx y) := fun _ _ => rfl
  have hl : ∀ x : Fin {frame}.n, (fun a => c {frame} ({frame}.idx a) / c {frame} ({frame}.idx {p0})) x
      = (fun m => CRALP.GammaEntries.cm {e} m / CRALP.GammaEntries.cm {e} {k}) ({frame}.idx x) := by
    intro x
    show c {frame} ({frame}.idx x) / c {frame} ({frame}.idx {p0}) = _
    rw [{ceq} _ ({frame}.idx_par x), {ceq} _ ({frame}.idx_par {p0})]
    rfl
  exact conv046_eq _ _ {p0} a b (hproj046 {e})
    (fun m => CRALP.GammaEntries.cm {e} m / CRALP.GammaEntries.cm {e} {k}) {frame}.idx {k} hf hX hl

/-- The 049 column `p` as a literal Short.Frame vector: coefficients `V[·,p]` in 046's
    pivoted pole-null basis, indexed by frame position (mode `2a+{k}`). -/
noncomputable def col{T} (p : ℕ) :=
  aq2Physical {frame} (fun a : Fin {frame}.n => Vr{T} (a : ℕ) p) {p0}

theorem bs_col{T} (p s : ℕ) : Bs {frame} (col{T} p) (col{T} s) = MR{T} p s := by
  unfold col{T}
  rw [column_gram_{'even' if T=='T' else 'odd'}]
  simp only [conv_framed{T}]
  show ∑ a : Fin {n}, ∑ b : Fin {n}, Vr{T} (a : ℕ) p * Vr{T} (b : ℕ) s * Hs{T}R a b = _
  unfold MR{T} WR{T}
  first
  | (simp only [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
     refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
     ring)
  | (rw [← Fin.sum_univ_eq_sum_range (fun q => Vr{T} q p * ∑ r ∈ range {n}, Hs{T}R q r * Vr{T} r s) {n}]
     refine Finset.sum_congr rfl fun q _ => ?_
     rw [← Fin.sum_univ_eq_sum_range (fun r => Hs{T}R (q : ℕ) r * Vr{T} r s) {n}, Finset.mul_sum]
     refine Finset.sum_congr rfl fun r _ => ?_
     ring)

/-- CR-ALP-049's energy congruence on the literal form, sector {T}. -/
theorem congruence_{'even' if T=='T' else 'odd'} (p : ℕ) (hp : p < {n}) :
    ∑ s ∈ range {n}, |Bs {frame} (col{T} p) (col{T} s) - (if p = s then 1 else 0)| ≤ 1 / 10 ^ 12 := by
  simp only [bs_col{T}]
  exact row_bound{T} p hp

"""
C+=sector("T",43,1,"evenFrame","p0e","c_even","true")
C+=sector("F",42,2,"oddFrame","p0o","c_odd","false")
C+="end CRALP.Congruence049\n\n"
CN=["vpt_encl","absBox_encl","delta_encl","conv046_eq","wT_sub","rT","row_boundT","conv_framedT","bs_colT","congruence_even","wF_sub","rF","row_boundF","conv_framedF","bs_colF","congruence_odd"]
C+="".join(f"#print axioms CRALP.Congruence049.{n}\n" for n in CN)
(out/"Congruence049.lean").write_text(C)
print(len(PN),"C49Prims;",len(HN),"Congruence049H;",len(CN),"Congruence049 declarations")
