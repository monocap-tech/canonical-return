#!/usr/bin/env python3
"""Write Comparator.lean from the CR-ALP-068 band file.

  generate_comparator.py BANDS_JSON TEMPLATE OUT
The band values are the ones the response audit (123AQ2) uses: the floor at 1e-9 of
gamma_lower, capped by the band that starts at 2049. Lean re-checks every number.
"""
import json,sys
from fractions import Fraction as F

BANDS,TEMPLATE,OUT=sys.argv[1:4]
B=json.load(open(BANDS))['bands']
dg=lambda b:F((F(b['gamma_lower'])*10**9).__floor__(),10**9)
cap=next(dg(b) for b in B if b['start']==2049)
a=F(11,10);LamS=(F(1,120)+F(2)/F(285,100))/F(109,10)
S0=2/a*24*LamS*F(10,109)*F(32,120)**4
CB=2/a*F(101,100)*(a/F(7,5)+F(1,32));Imax=F(22,7)/(2*F(7,5))
log2lo=F(6931471803,10**10)
q=lambda x:"%d/%d"%(x.numerator,x.denominator) if x.denominator!=1 else str(x.numerator)
def loglow(k):
    m=k.bit_length()-1;y=F(k,2**m);u=(y-1)/(y+1)
    v=m*log2lo+2*sum(u**(2*i+1)/(2*i+1) for i in range(3))
    return m,F((v*10**6).__floor__(),10**6)
rows=[]
for b in B:
    if b['start']>=2049:break
    s,e=b['start'],b['end'];D=min(cap,dg(b));k=int(b['k']);m,l=loglow(k)
    assert k<=s*F(3141592,10**6)/(2*a) and 2**m<=k and k>=1
    Y=F(22,7)*e/(2*a);split=b['split_beta'] or 64
    tau=Imax
    if b['split_beta']:
        x=Y**3/(9*F(split-2)**3)
        n=int(float(x)**0.5*10**6)
        while F(n,10**6)**2<x:n+=1
        tau=min(Imax,F(n,10**6))
    al=(F(split)**2/(14400+F(split)**2))**2
    lhs=D+(1-14400/Y**2)**2*(S0+CB*(al*Imax+(1-al)*tau));rhs=l-F(369,200)-F(2,k)
    assert lhs<=rhs,(s,float(rhs-lhs))
    assert D>=F(72,25)
    rows.append((s,e,D,k,m,l,split,tau,float(rhs-lhs)))
m,l=loglow(2925)
assert cap+S0+CB*Imax<=l-F(369,200)-F(2,2925) and 2925<=2049*F(3141592,10**6)/(2*a)
assert rows[0][0]==86 and rows[-1][1]==2048 and all(y[0]==x[1]+1 for x,y in zip(rows,rows[1:]))
out=[]
for n,(s,e,D,k,mm,ll,split,tau,_) in enumerate(rows):
    taup="Or.inr rfl" if tau==Imax else "Or.inl (by norm_num)"
    tt="Imax" if tau==Imax else "(%s)"%q(tau)
    nonneg="Imax_nonneg" if tau==Imax else "(by norm_num)"
    out.append(f"""theorem band{n} (j : ℕ) (h1 : {s} ≤ j) (h2 : j ≤ {e}) :
    ({q(D)} : ℝ) ≤ gammaBracket (v j) - tf (v j) ^ 2 * pen (v j) {split} :=
  band (s := {s}) (e := {e}) (k := {k}) (m := {mm}) (l := {q(ll)}) (τ := {tt})
    (by norm_num) h1 h2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num)
    {nonneg} ({taup})
    (by norm_num [S0, CB, LamS, KL, alpha, Imax, a])
""")
out.append("/-- The comparison weights of 123AQ2. -/\nnoncomputable def Dcap (j : ℕ) : ℝ :=\n")
for (s,e,D,*_) in rows:out.append(f"  if j ≤ {e} then {q(D)} else\n")
out.append(f"  {q(cap)}\n\n")
out.append(f"""theorem tail_band (j : ℕ) (h : 2049 ≤ j) :
    ({q(cap)} : ℝ) ≤ gammaBracket (v j) - tf (v j) ^ 2 * pen (v j) 64 :=
  band_tail (s := 2049) (k := 2925) (m := {m}) (l := {q(l)}) (by norm_num) h (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
    (by norm_num [S0, CB, LamS, KL, Imax, a])

theorem dcap_le (j : ℕ) (hj : 86 ≤ j) :
    ∃ B : ℝ, 64 ≤ B ∧ Dcap j ≤ gammaBracket (v j) - tf (v j) ^ 2 * pen (v j) B := by
  unfold Dcap
""")
for n,(s,e,D,k,mm,ll,split,*_) in enumerate(rows):
    out.append(f"""  by_cases h{n} : j ≤ {e}
  · rw [if_pos h{n}]; exact ⟨{split}, by norm_num, band{n} j (by omega) h{n}⟩
  rw [if_neg h{n}]
""")
out.append("""  exact ⟨64, le_rfl, tail_band j (by omega)⟩

set_option maxRecDepth 100000 in
theorem dcap_floor (j : ℕ) : (72/25 : ℝ) ≤ Dcap j := by
  unfold Dcap
  repeat' refine le_ite_of ?_ ?_
  all_goals norm_num
""")
t=open(TEMPLATE).read();assert t.count("-- BANDS\n")==1
open(OUT,"w").write(t.replace("-- BANDS\n","\n".join([""])+"".join(x if x.endswith("\n") else x+"\n" for x in out)))
print("bands",len(rows),"smallest margin",min(r[-1] for r in rows),"cap",float(cap))
