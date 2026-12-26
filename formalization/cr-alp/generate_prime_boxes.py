#!/usr/bin/env python3
"""Write PrimeBoxes.lean: boxes for the prime weights W n (n in PrimeNorm.S), the prime
phase sums th j and the diagonal prime sums pD j at j=1..85, from the accepted Nov 28
sine/cosine table (batches B001, B002) and prime-log boxes.

Usage: generate_prime_boxes.py OUT_FILE
"""
import math,sys
from pathlib import Path
S=10**340;NS=(2,3,4,5,7,8,9);JS=range(1,86)
LOGP={2:"2",3:"3",4:"2",5:"5",7:"7",8:"2",9:"3"}
WEIGHT={2:"weights.1",3:"weights.2.1",4:"weights.2.2.1",5:"weights.2.2.2.1",7:"weights.2.2.2.2.1",8:"weights.2.2.2.2.2.1",9:"weights.2.2.2.2.2.2"}
def sq(n):
    r=math.isqrt(n*S*S);return (r,r) if r*r==n*S*S else (r,r+1)
head="""import Assemble
import FrequencyBoxes
import PrimeLogs
"""+"".join(f"import TrigJ{j:03d}N{n}\n" for j in JS for n in NS)+"""
/-!
# Prime-term boxes at the 85 low frequencies

* `w<n>`: a box for `Entries.W n = Λ(n)/√n`, n in `PrimeNorm.S`, from the accepted prime-log
  boxes (`PrimeLogs.N<n>`, the logarithm of the prime `p` with `n = p^k`) and a square-root box
  checked by evaluation.
* `th<j>`: a box for the prime phase sum `GammaEntries.th j`.
* `pd<j>`: a box for the diagonal prime sum `Assemble.pD j`, the prime term of `bD`.

The sine and cosine boxes are the accepted Nov 28 table (`BulkTrig.J<j>N<n>.sinActual`,
`cosActual`; batches B001 and B002, regenerated here from compact custody), restated at
`GammaSine.v j * log n`. No entry of 046 is assembled here.
-/

namespace CRALP.PrimeBoxes

open CRALP.GridTrace CRALP.DirectedInterval CRALP.DirectedEvaluation CRALP.ResolventEnclosure
  CRALP.FrequencyBoxes

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem sqrtGrid (n : ℕ) (b : Grid) (h0 : 0 ≤ b.lo) (h1 : 0 ≤ b.hi)
    (hlo : b.lo * b.lo ≤ (n : ℤ) * logScale * logScale)
    (hhi : (n : ℤ) * logScale * logScale ≤ b.hi * b.hi) : Encl b (Real.sqrt n) := by
  have hS := scalePosReal
  have hS2 : (0 : ℝ) < (logScale : ℝ) ^ 2 := pow_pos hS 2
  have h0' : (0 : ℝ) ≤ (b.lo : ℝ) := by exact_mod_cast h0
  have h1' : (0 : ℝ) ≤ (b.hi : ℝ) := by exact_mod_cast h1
  have hloR : ((b.lo : ℤ) : ℝ) * (b.lo : ℝ) ≤ (n : ℝ) * (logScale : ℝ) * (logScale : ℝ) := by
    exact_mod_cast hlo
  have hhiR : (n : ℝ) * (logScale : ℝ) * (logScale : ℝ) ≤ ((b.hi : ℤ) : ℝ) * (b.hi : ℝ) := by
    exact_mod_cast hhi
  show Contains (val b.lo) (val b.hi) (Real.sqrt n)
  refine sqrtRounded (a := (n : ℝ)) (b := (n : ℝ)) ⟨le_rfl, le_rfl⟩
    (div_nonneg h0' hS.le) (div_nonneg h1' hS.le) ?_ ?_
  · unfold val
    rw [div_pow, div_le_iff₀ hS2]
    nlinarith
  · unfold val
    rw [div_pow, le_div_iff₀ hS2]
    nlinarith

theorem vlog (j : ℕ) (z : ℤ) (hz : (j : ℤ) = z) (L : ℝ) :
    CRALP.GammaSine.v j * L = ((z : ℤ) : ℝ) * (Real.pi / (11/5)) * L := by
  subst hz
  unfold CRALP.GammaSine.v CRALP.Assembly.a
  push_cast <;> ring

theorem sinAt {j : ℕ} {z : ℤ} (hz : (j : ℤ) = z) {L : ℝ} {b : Grid}
    (h : Encl b (Real.sin (((z : ℤ) : ℝ) * (Real.pi / (11/5)) * L))) :
    Encl b (Real.sin (CRALP.GammaSine.v j * L)) := by
  rw [vlog j z hz L]; exact h

theorem cosAt {j : ℕ} {z : ℤ} (hz : (j : ℤ) = z) {L : ℝ} {b : Grid}
    (h : Encl b (Real.cos (((z : ℤ) : ℝ) * (Real.pi / (11/5)) * L))) :
    Encl b (Real.cos (CRALP.GammaSine.v j * L)) := by
  rw [vlog j z hz L]; exact h

/-! ## The weights -/

"""
names=["sqrtGrid","vlog","sinAt","cosAt"]
body=""
for n in NS:
    lo,hi=sq(n);p=LOGP[n]
    body+=f"""def sq{n} : Grid := ⟨{lo}, {hi}⟩
theorem sq{n}_encl : Encl sq{n} (Real.sqrt ({n} : ℕ)) :=
  sqrtGrid {n} sq{n} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lg{n} : Grid := ⟨CRALP.PrimeLogs.N{n}.L, CRALP.PrimeLogs.N{n}.U⟩
theorem lg{n}_encl : Encl lg{n} (Real.log {n}) := CRALP.PrimeLogs.N{n}.actual
def wb{n} : Grid := gdiv ⟨CRALP.PrimeLogs.N{p}.L, CRALP.PrimeLogs.N{p}.U⟩ sq{n}
theorem w{n} : Encl wb{n} (CRALP.Entries.W {n}) := by
  have h := gdivSound (show Encl ⟨CRALP.PrimeLogs.N{p}.L, CRALP.PrimeLogs.N{p}.U⟩ (Real.log {p})
    from CRALP.PrimeLogs.N{p}.actual) sq{n}_encl ⟨by decide +kernel, by decide +kernel⟩
  unfold CRALP.Entries.W
  rw [CRALP.Entries.{WEIGHT[n]}]
  exact h

"""
    names+=[f"sq{n}_encl",f"lg{n}_encl",f"w{n}"]
T=lambda n,f:f"Real.{f} (CRALP.GammaSine.v j * Real.log {n})"
thsum=" + (".join(f"CRALP.Entries.W {n} * {T(n,'sin')}" for n in NS)+")"*6
pdt=lambda n:f"CRALP.Entries.W {n} * (((2 * CRALP.Assembly.a - Real.log {n}) * {T(n,'cos')} + {T(n,'sin')} / CRALP.GammaSine.v j) / CRALP.Assembly.a)"
pdsum=" + (".join(pdt(n) for n in NS)+")"*6
hyp_s=" ".join(f"(hs{n} : Encl s{n} ({T(n,'sin')}))" for n in NS)
hyp_c=" ".join(f"(hc{n} : Encl c{n} ({T(n,'cos')}))" for n in NS)
sv=" ".join(f"s{n}" for n in NS);cv=" ".join(f"c{n}" for n in NS)
def nest(items):
    out=items[-1]
    for x in reversed(items[:-1]):out=f"plusSound ({x}) ({out})"
    return out
def nestg(items):
    out=items[-1]
    for x in reversed(items[:-1]):out=f"plus ({x}) ({out})"
    return out
body+=f"""/-! ## Phase sums and diagonal prime sums -/

theorem thSum (j : ℕ) : CRALP.GammaEntries.th j = {thsum} := by
  unfold CRALP.GammaEntries.th
  simp [CRALP.PrimeNorm.S, Finset.sum_insert, add_assoc]

theorem pdSum (j : ℕ) : CRALP.Assemble.pD j = {pdsum} := by
  unfold CRALP.Assemble.pD
  simp [CRALP.PrimeNorm.S, Finset.sum_insert, add_assoc]

def thBox ({sv} : Grid) : Grid :=
  {nestg([f"gmul wb{n} s{n}" for n in NS])}

theorem th_box {{j : ℕ}} {{{sv} : Grid}} {hyp_s} :
    Encl (thBox {sv}) (CRALP.GammaEntries.th j) := by
  rw [thSum]
  exact {nest([f"gmulSound w{n} hs{n}" for n in NS])}

def aBox : Grid := gdiv (point 11) (point 10)

theorem aBox_pos : 0 < aBox.lo ∧ 0 < aBox.hi := ⟨by decide +kernel, by decide +kernel⟩

theorem aBox_encl : Encl aBox CRALP.Assembly.a := by
  have h := gdivSound (pointSound 11) (pointSound 10) ⟨by decide +kernel, by decide +kernel⟩
  have e : ((11 : ℤ) : ℝ) / ((10 : ℤ) : ℝ) = CRALP.Assembly.a := by
    unfold CRALP.Assembly.a; norm_num
  rw [e] at h
  exact h

def twoA : Grid := gmul (point 2) aBox

theorem twoA_encl : Encl twoA (2 * CRALP.Assembly.a) := by
  have h := gmulSound (pointSound 2) aBox_encl
  have e : ((2 : ℤ) : ℝ) * CRALP.Assembly.a = 2 * CRALP.Assembly.a := by norm_num
  rw [e] at h
  exact h

def pdTerm (w lg c s v : Grid) : Grid := gmul w (gdiv (plus (gmul (minus twoA lg) c) (gdiv s v)) aBox)

theorem pd_term {{wv lv cv sv vv : ℝ}} {{w lg c s v : Grid}} (hw : Encl w wv) (hl : Encl lg lv)
    (hc : Encl c cv) (hs : Encl s sv) (hv : Encl v vv) (hvp : 0 < v.lo) :
    Encl (pdTerm w lg c s v) (wv * (((2 * CRALP.Assembly.a - lv) * cv + sv / vv) / CRALP.Assembly.a)) :=
  gmulSound hw (gdivSound (plusSound (gmulSound (minusSound twoA_encl hl) hc)
    (gdivSound hs hv ⟨hvp, hi_pos hv hvp⟩)) aBox_encl aBox_pos)

def pdBox (j : ℕ) ({sv} {cv} : Grid) : Grid :=
  {nestg([f"pdTerm wb{n} lg{n} c{n} s{n} (vBox j)" for n in NS])}

theorem pd_box {{j : ℕ}} {{{sv} {cv} : Grid}} {hyp_s} {hyp_c}
    (hvp : 0 < (vBox j).lo) : Encl (pdBox j {sv} {cv}) (CRALP.Assemble.pD j) := by
  rw [pdSum]
  exact {nest([f"pd_term w{n} lg{n}_encl hc{n} hs{n} (vBox_encl j) hvp" for n in NS])}

"""
names+=["thSum","pdSum","th_box","aBox_pos","aBox_encl","twoA_encl","pd_term","pd_box"]
for j in JS:
    t=f"{j:03d}"
    S_=" ".join(f"CRALP.BulkTrig.J{t}N{n}.Sin.out" for n in NS)
    C_=" ".join(f"CRALP.BulkTrig.J{t}N{n}.Cos.out" for n in NS)
    hs=" ".join(f"(sinAt (j := {j}) (z := {j}) (by norm_num) CRALP.BulkTrig.J{t}N{n}.sinActual)" for n in NS)
    hc=" ".join(f"(cosAt (j := {j}) (z := {j}) (by norm_num) CRALP.BulkTrig.J{t}N{n}.cosActual)" for n in NS)
    body+=f"""theorem th{t} : Encl (thBox {S_}) (CRALP.GammaEntries.th {j}) :=
  th_box {hs}
theorem pd{t} : Encl (pdBox {j} {S_} {C_}) (CRALP.Assemble.pD {j}) :=
  pd_box {hs} {hc} (by decide +kernel)
"""
    names+=[f"th{t}",f"pd{t}"]
text=head+body+"end CRALP.PrimeBoxes\n\n"+"".join(f"#print axioms CRALP.PrimeBoxes.{n}\n" for n in names)
Path(sys.argv[1]).write_text(text)
print(len(names),"audited declarations")
