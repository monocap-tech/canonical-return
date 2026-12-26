#!/usr/bin/env python3
"""Write PoleBoxes.lean: boxes for the pole function's values that enter the mode-pole and
pole-pole entries (P e and P' e at -a and at log n - a, b0, b1, Bm, sqrt a), the pole
coefficients cm e j, and the prime sums pMP e j and pPP e, at j=1..85 and both parities.

Usage: generate_pole_boxes.py OUT_FILE
"""
import math,sys
from pathlib import Path
S=10**340;NS=(2,3,4,5,7,8,9);JS=range(1,86);ES=("true","false")
A="CRALP.Assembly.a";V="CRALP.GammaSine.v"
r=math.isqrt(11*S*S//10)
while 10*r*r>11*S*S:r-=1
while 10*(r+1)*(r+1)<=11*S*S:r+=1
sqa=(r,r+1)
head=f"""import PrimeBoxes

/-!
# Pole-term boxes at the 85 low frequencies

Boxes, on the 10^340 grid, for the pole quantities of the mode-pole and pole-pole entries:

* `E1 = exp(a/2)` and `E2 = exp a` from the 400-term exponential series (`RationalTrace.expTrace`);
* `P e (log n - a)` for n in `PrimeNorm.S`, `P e (-a)` (= `b0 e`), `P' e (-a)` (= `b1 e`),
  `Bm e`, `sqrt a`;
* `cm<e><j>`: the pole coefficient `GammaEntries.cm e j`;
* `pmp<e><j>`: the prime sum `Assemble.pMP e j`; `ppp<e>`: `Assemble.pPP e`.

Sine, cosine, weight and square-root boxes are those of `PrimeBoxes`. No entry of 046 is
assembled here.
-/

namespace CRALP.PoleBoxes

open CRALP.GridTrace CRALP.DirectedInterval CRALP.DirectedEvaluation CRALP.RationalTrace
  CRALP.ResolventEnclosure CRALP.FrequencyBoxes CRALP.PrimeBoxes

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-! ## Exponential boxes -/

def xlo (p q i : ℕ) : ℤ := fl (expNum p i * logScale) (expDen q i)
def xhi (p q i : ℕ) : ℤ := ce (expNum p i * logScale) (expDen q i)
def expBox (p q : ℕ) : Grid :=
  ⟨(∑ i ∈ Finset.range 400, xlo p q i) - 1, (∑ i ∈ Finset.range 400, xhi p q i) + 1⟩

theorem expDen_pos' (q i : ℕ) (hq : 0 < q) : 0 < expDen q i := by
  unfold expDen
  exact_mod_cast Nat.mul_pos (pow_pos hq i) (Nat.factorial_pos i)

theorem expBox_encl (p q : ℕ) (hq : 0 < q) (hr : |(p : ℝ) / q| ≤ 3) :
    Encl (expBox p q) (Real.exp ((p : ℝ) / q)) := by
  have hrow : ∀ i : Fin 400, row (expNum p) (expDen q) (xlo p q) (xhi p q) i := by
    intro i
    exact ⟨expDen_pos' q i.val hq, flLe _ (expDen_pos' q i.val hq), leCe _ (expDen_pos' q i.val hq)⟩
  exact expTrace p q (xlo p q) (xhi p q) (expBox p q).lo (expBox p q).hi hr hrow rfl rfl

theorem xlo_nonneg (p q i : ℕ) (hq : 0 < q) : 0 ≤ xlo p q i := by
  unfold xlo fl
  apply Int.ediv_nonneg
  · apply mul_nonneg
    · unfold expNum
      exact_mod_cast Nat.zero_le _
    · exact scalePos.le
  · exact (expDen_pos' q i hq).le

theorem expBox_lo_pos (p q : ℕ) (hq : 0 < q) : 0 < (expBox p q).lo := by
  have h0 : xlo p q 0 = logScale := by simp [xlo, fl, expNum, expDen]
  have hs : xlo p q 0 ≤ ∑ i ∈ Finset.range 400, xlo p q i :=
    Finset.single_le_sum (fun i _ => xlo_nonneg p q i hq) (Finset.mem_range.mpr (by norm_num))
  have h1 : (1 : ℤ) < logScale := by unfold logScale; decide
  show 0 < (∑ i ∈ Finset.range 400, xlo p q i) - 1
  linarith

def E1 : Grid := expBox 11 20
def E2 : Grid := expBox 11 10

theorem E1_encl : Encl E1 (Real.exp ({A} / 2)) := by
  have h := expBox_encl 11 20 (by norm_num) (by norm_num)
  have e : ((11 : ℕ) : ℝ) / ((20 : ℕ) : ℝ) = {A} / 2 := by unfold {A}; norm_num
  rw [e] at h
  exact h

theorem E2_encl : Encl E2 (Real.exp {A}) := by
  have h := expBox_encl 11 10 (by norm_num) (by norm_num)
  have e : ((11 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) = {A} := by unfold {A}; norm_num
  rw [e] at h
  exact h

theorem E1_pos : 0 < E1.lo ∧ 0 < E1.hi :=
  ⟨expBox_lo_pos 11 20 (by norm_num), hi_pos E1_encl (expBox_lo_pos 11 20 (by norm_num))⟩
theorem E2_pos : 0 < E2.lo ∧ 0 < E2.hi :=
  ⟨expBox_lo_pos 11 10 (by norm_num), hi_pos E2_encl (expBox_lo_pos 11 10 (by norm_num))⟩

theorem two_pos : 0 < (point 2).lo ∧ 0 < (point 2).hi := ⟨by decide +kernel, by decide +kernel⟩

/-- Halving a box. -/
def half (b : Grid) : Grid := gdiv b (point 2)

theorem half_encl {{b : Grid}} {{x : ℝ}} (h : Encl b x) : Encl (half b) (x / 2) := by
  have h' := gdivSound h (pointSound 2) two_pos
  rw [show ((2 : ℤ) : ℝ) = 2 by norm_num] at h'
  exact h'

/-! ## Real identities -/

theorem exp_half_log (x : ℝ) (hx : 0 < x) : Real.exp (Real.log x / 2) = Real.sqrt x := by
  have h2 : Real.exp (Real.log x / 2) ^ 2 = x := by
    rw [sq, ← Real.exp_add, add_halves, Real.exp_log hx]
  have h := Real.sqrt_sq (Real.exp_pos (Real.log x / 2)).le
  rw [h2] at h
  exact h.symm

theorem P_log (e : Bool) (n : ℝ) (hn : 0 < n) :
    CRALP.Entries.P e (Real.log n - {A}) = if e then
      (Real.sqrt n / Real.exp ({A} / 2) + Real.exp ({A} / 2) / Real.sqrt n) / 2
    else (Real.sqrt n / Real.exp ({A} / 2) - Real.exp ({A} / 2) / Real.sqrt n) / 2 := by
  have e1 : Real.exp ((Real.log n - {A}) / 2) = Real.sqrt n / Real.exp ({A} / 2) := by
    rw [sub_div, Real.exp_sub, exp_half_log n hn]
  have e2 : Real.exp (-((Real.log n - {A}) / 2)) = Real.exp ({A} / 2) / Real.sqrt n := by
    rw [show -((Real.log n - {A}) / 2) = {A} / 2 - Real.log n / 2 by ring, Real.exp_sub,
      exp_half_log n hn]
  cases e
  · show Real.sinh ((Real.log n - {A}) / 2) = _
    (rw [Real.sinh_eq, e1, e2]) <;> rfl
  · show Real.cosh ((Real.log n - {A}) / 2) = _
    (rw [Real.cosh_eq, e1, e2]) <;> rfl

theorem exp_neg_half : Real.exp ((-{A}) / 2) = (Real.exp ({A} / 2))⁻¹ := by
  rw [neg_div, Real.exp_neg]

theorem exp_neg_neg_half : Real.exp (-((-{A}) / 2)) = Real.exp ({A} / 2) := by
  rw [neg_div, neg_neg]

theorem P_neg (e : Bool) : CRALP.Entries.P e (-{A}) = if e then
      ((Real.exp ({A} / 2))⁻¹ + Real.exp ({A} / 2)) / 2
    else ((Real.exp ({A} / 2))⁻¹ - Real.exp ({A} / 2)) / 2 := by
  cases e
  · show Real.sinh ((-{A}) / 2) = _
    (rw [Real.sinh_eq, exp_neg_half, exp_neg_neg_half]) <;> rfl
  · show Real.cosh ((-{A}) / 2) = _
    (rw [Real.cosh_eq, exp_neg_half, exp_neg_neg_half]) <;> rfl

theorem Pd_neg (e : Bool) : CRALP.Entries.P' e (-{A}) = (if e then
      ((Real.exp ({A} / 2))⁻¹ - Real.exp ({A} / 2)) / 2
    else ((Real.exp ({A} / 2))⁻¹ + Real.exp ({A} / 2)) / 2) / 2 := by
  cases e
  · show Real.cosh ((-{A}) / 2) / 2 = _
    (rw [Real.cosh_eq, exp_neg_half, exp_neg_neg_half]) <;> rfl
  · show Real.sinh ((-{A}) / 2) / 2 = _
    (rw [Real.sinh_eq, exp_neg_half, exp_neg_neg_half]) <;> rfl

/-! ## Boxes for the pole values -/

/-! ## Square roots at real literals -/

theorem sqR2 : Encl sq2 (Real.sqrt 2) := by
  have h := sq2_encl
  rw [Nat.cast_ofNat] at h
  exact h
theorem sqR3 : Encl sq3 (Real.sqrt 3) := by
  have h := sq3_encl
  rw [Nat.cast_ofNat] at h
  exact h
theorem sqR4 : Encl sq4 (Real.sqrt 4) := by
  have h := sq4_encl
  rw [Nat.cast_ofNat] at h
  exact h
theorem sqR5 : Encl sq5 (Real.sqrt 5) := by
  have h := sq5_encl
  rw [Nat.cast_ofNat] at h
  exact h
theorem sqR7 : Encl sq7 (Real.sqrt 7) := by
  have h := sq7_encl
  rw [Nat.cast_ofNat] at h
  exact h
theorem sqR8 : Encl sq8 (Real.sqrt 8) := by
  have h := sq8_encl
  rw [Nat.cast_ofNat] at h
  exact h
theorem sqR9 : Encl sq9 (Real.sqrt 9) := by
  have h := sq9_encl
  rw [Nat.cast_ofNat] at h
  exact h

def iE1 : Grid := gdiv (point 1) E1

theorem iE1_encl : Encl iE1 (Real.exp ({A} / 2))⁻¹ := by
  have h := gdivSound (pointSound 1) E1_encl E1_pos
  rw [show ((1 : ℤ) : ℝ) / Real.exp ({A} / 2) = (Real.exp ({A} / 2))⁻¹ by
    rw [Int.cast_one, one_div]] at h
  exact h

def pNeg (e : Bool) : Grid := half (if e then plus iE1 E1 else minus iE1 E1)

theorem pNeg_encl (e : Bool) : Encl (pNeg e) (CRALP.Entries.P e (-{A})) := by
  rw [P_neg]
  cases e
  · exact half_encl (minusSound iE1_encl E1_encl)
  · exact half_encl (plusSound iE1_encl E1_encl)

def pdNeg (e : Bool) : Grid := half (half (if e then minus iE1 E1 else plus iE1 E1))

theorem pdNeg_encl (e : Bool) : Encl (pdNeg e) (CRALP.Entries.P' e (-{A})) := by
  rw [Pd_neg]
  cases e
  · exact half_encl (half_encl (plusSound iE1_encl E1_encl))
  · exact half_encl (half_encl (minusSound iE1_encl E1_encl))

theorem b0_encl (e : Bool) : Encl (pNeg e) (CRALP.PoleGamma.b0 e) := pNeg_encl e
theorem b1_encl (e : Bool) : Encl (pdNeg e) (CRALP.PoleGamma.b1 e) := pdNeg_encl e

def pLog (e : Bool) (s : Grid) : Grid :=
  half (if e then plus (gdiv s E1) (gdiv E1 s) else minus (gdiv s E1) (gdiv E1 s))

theorem pLog_encl (e : Bool) {{n : ℝ}} (hn : 0 < n) {{s : Grid}} (hs : Encl s (Real.sqrt n))
    (hsp : 0 < s.lo) : Encl (pLog e s) (CRALP.Entries.P e (Real.log n - {A})) := by
  rw [P_log e n hn]
  have h1 := gdivSound hs E1_encl E1_pos
  have h2 := gdivSound E1_encl hs ⟨hsp, hi_pos hs hsp⟩
  cases e
  · exact half_encl (minusSound h1 h2)
  · exact half_encl (plusSound h1 h2)

def sgBox (e : Bool) : Grid := if e then point 1 else point (-1)

theorem sg_encl (e : Bool) : Encl (sgBox e) (CRALP.Entries.sg e) := by
  cases e
  · have h := pointSound (-1)
    rw [show ((-1 : ℤ) : ℝ) = -1 by norm_num] at h
    exact h
  · have h := pointSound 1
    rw [show ((1 : ℤ) : ℝ) = 1 by norm_num] at h
    exact h

def iE2 : Grid := gdiv (point 1) E2

theorem iE2_encl : Encl iE2 (Real.exp {A})⁻¹ := by
  have h := gdivSound (pointSound 1) E2_encl E2_pos
  rw [show ((1 : ℤ) : ℝ) / Real.exp {A} = (Real.exp {A})⁻¹ by rw [Int.cast_one, one_div]] at h
  exact h

def bmBox (e : Bool) : Grid := plus (half (minus E2 iE2)) (gmul (sgBox e) aBox)

theorem bm_encl (e : Bool) : Encl (bmBox e) (CRALP.PoleGamma.Bm e) := by
  have hs : Real.sinh {A} = (Real.exp {A} - (Real.exp {A})⁻¹) / 2 := by
    rw [Real.sinh_eq, Real.exp_neg]
  unfold CRALP.PoleGamma.Bm
  rw [hs]
  exact plusSound (half_encl (minusSound E2_encl iE2_encl)) (gmulSound (sg_encl e) aBox_encl)

/-! ## sqrt a -/

def sqA : Grid := ⟨{sqa[0]}, {sqa[1]}⟩

theorem sqA_encl : Encl sqA (Real.sqrt {A}) := by
  have hS := scalePosReal
  have hS2 : (0 : ℝ) < (logScale : ℝ) ^ 2 := pow_pos hS 2
  have hlo : (10 : ℤ) * sqA.lo * sqA.lo ≤ 11 * logScale * logScale := by decide +kernel
  have hhi : (11 : ℤ) * logScale * logScale ≤ 10 * sqA.hi * sqA.hi := by decide +kernel
  have h0 : (0 : ℝ) ≤ (sqA.lo : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ sqA.lo by decide +kernel)
  have h1 : (0 : ℝ) ≤ (sqA.hi : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ sqA.hi by decide +kernel)
  have hloR : (10 : ℝ) * (sqA.lo : ℝ) * (sqA.lo : ℝ) ≤ 11 * (logScale : ℝ) * (logScale : ℝ) := by
    exact_mod_cast hlo
  have hhiR : (11 : ℝ) * (logScale : ℝ) * (logScale : ℝ) ≤ 10 * (sqA.hi : ℝ) * (sqA.hi : ℝ) := by
    exact_mod_cast hhi
  have ha : {A} = 11 / 10 := by unfold {A}; norm_num
  show Contains (val sqA.lo) (val sqA.hi) (Real.sqrt {A})
  rw [ha]
  refine sqrtRounded (a := (11 / 10 : ℝ)) (b := (11 / 10 : ℝ)) ⟨le_rfl, le_rfl⟩
    (div_nonneg h0 hS.le) (div_nonneg h1 hS.le) ?_ ?_
  · unfold val
    rw [div_pow, div_le_iff₀ hS2]
    nlinarith
  · unfold val
    rw [div_pow, le_div_iff₀ hS2]
    nlinarith

theorem sqA_pos : 0 < sqA.lo ∧ 0 < sqA.hi := ⟨by decide +kernel, by decide +kernel⟩

/-! ## The pole coefficients cm e j -/

def quarter : Grid := gdiv (point 1) (point 4)

theorem quarter_encl : Encl quarter (1 / 4) := by
  have h := gdivSound (pointSound 1) (pointSound 4) ⟨by decide +kernel, by decide +kernel⟩
  rw [show ((1 : ℤ) : ℝ) / ((4 : ℤ) : ℝ) = 1 / 4 by norm_num] at h
  exact h

/-- `sqrt a * (v j ^ 2 + 1/4)`. -/
def denP (j : ℕ) : Grid := gmul sqA (plus (gmul (vBox j) (vBox j)) quarter)

theorem denP_encl (j : ℕ) : Encl (denP j) (Real.sqrt {A} * ({V} j ^ 2 + 1 / 4)) := by
  have h := gmulSound sqA_encl (plusSound (gmulSound (vBox_encl j) (vBox_encl j)) quarter_encl)
  rw [show {V} j * {V} j = {V} j ^ 2 by ring] at h
  exact h

def cmBox (e : Bool) (j : ℕ) : Grid := gdiv (gmul (gmul (point 2) (vBox j)) (pNeg e)) (denP j)

theorem cm_box (e : Bool) (j : ℕ) (hp : 0 < (denP j).lo) :
    Encl (cmBox e j) (CRALP.GammaEntries.cm e j) := by
  have hd := denP_encl j
  have h := gdivSound (gmulSound (gmulSound (pointSound 2) (vBox_encl j)) (pNeg_encl e)) hd
    ⟨hp, hi_pos hd hp⟩
  rw [show ((2 : ℤ) : ℝ) = 2 by norm_num] at h
  unfold CRALP.GammaEntries.cm
  exact h

/-! ## The pole prime sums -/

theorem pmpSum (e : Bool) (j : ℕ) : CRALP.Assemble.pMP e j = {{PMP}} := by
  unfold CRALP.Assemble.pMP
  simp [CRALP.PrimeNorm.S, Finset.sum_insert, add_assoc]

theorem pppSum (e : Bool) : CRALP.Assemble.pPP e = {{PPP}} := by
  unfold CRALP.Assemble.pPP
  simp [CRALP.PrimeNorm.S, Finset.sum_insert, add_assoc]

def pmpTerm (e : Bool) (j : ℕ) (w s0 c sn : Grid) : Grid :=
  gmul w (gdiv (gmul (point 2) (minus (gmul (vBox j) (plus (pLog e s0) (gmul (pNeg e) c)))
    (gmul (pdNeg e) sn))) (denP j))

theorem pmp_term (e : Bool) (j : ℕ) {{n : ℝ}} (hn : 0 < n) {{wv cv sv : ℝ}} {{w s0 c sn : Grid}}
    (hw : Encl w wv) (hs0 : Encl s0 (Real.sqrt n)) (hs0p : 0 < s0.lo) (hc : Encl c cv)
    (hsn : Encl sn sv) (hp : 0 < (denP j).lo) :
    Encl (pmpTerm e j w s0 c sn) (wv * (2 * ({V} j * (CRALP.Entries.P e (Real.log n - {A})
      + CRALP.Entries.P e (-{A}) * cv) - CRALP.Entries.P' e (-{A}) * sv)
        / (Real.sqrt {A} * ({V} j ^ 2 + 1 / 4)))) := by
  have hd := denP_encl j
  have h := gmulSound hw (gdivSound (gmulSound (pointSound 2) (minusSound (gmulSound (vBox_encl j)
    (plusSound (pLog_encl e hn hs0 hs0p) (gmulSound (pNeg_encl e) hc)))
    (gmulSound (pdNeg_encl e) hsn))) hd ⟨hp, hi_pos hd hp⟩)
  rw [show ((2 : ℤ) : ℝ) = 2 by norm_num] at h
  exact h

def pppTerm (e : Bool) (w s0 lg : Grid) : Grid :=
  gmul w (plus (gmul (point 2) (half (minus (gdiv E2 s0) (gdiv s0 E2))))
    (gmul (sgBox e) (gmul (minus twoA lg) (half (plus s0 (gdiv (point 1) s0))))))

theorem ppp_term (e : Bool) {{n : ℝ}} (hn : 0 < n) {{wv : ℝ}} {{w s0 lg : Grid}} (hw : Encl w wv)
    (hs0 : Encl s0 (Real.sqrt n)) (hs0p : 0 < s0.lo) (hl : Encl lg (Real.log n)) :
    Encl (pppTerm e w s0 lg) (wv * (2 * Real.sinh ({A} - Real.log n / 2)
      + CRALP.Entries.sg e * ((2 * {A} - Real.log n) * Real.cosh (Real.log n / 2)))) := by
  have hs0' : 0 < s0.lo ∧ 0 < s0.hi := ⟨hs0p, hi_pos hs0 hs0p⟩
  have esh : Real.sinh ({A} - Real.log n / 2)
      = (Real.exp {A} / Real.sqrt n - Real.sqrt n / Real.exp {A}) / 2 := by
    rw [Real.sinh_eq, Real.exp_sub, exp_half_log n hn,
      show -({A} - Real.log n / 2) = Real.log n / 2 - {A} by ring, Real.exp_sub, exp_half_log n hn]
  have ech : Real.cosh (Real.log n / 2) = (Real.sqrt n + 1 / Real.sqrt n) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg, exp_half_log n hn, one_div]
  rw [esh, ech]
  have hinv := gdivSound (pointSound 1) hs0 hs0'
  rw [show ((1 : ℤ) : ℝ) = 1 by norm_num] at hinv
  have h := gmulSound hw (plusSound (gmulSound (pointSound 2)
    (half_encl (minusSound (gdivSound E2_encl hs0 hs0') (gdivSound hs0 E2_encl E2_pos))))
    (gmulSound (sg_encl e) (gmulSound (minusSound twoA_encl hl) (half_encl (plusSound hs0 hinv)))))
  rw [show ((2 : ℤ) : ℝ) = 2 by norm_num] at h
  exact h

"""
T=lambda n,f:f"Real.{f} ({V} j * Real.log {n})"
pmp=" + (".join(f"CRALP.Entries.W {n} * (2 * ({V} j * (CRALP.Entries.P e (Real.log {n} - {A}) + CRALP.Entries.P e (-{A}) * {T(n,'cos')}) - CRALP.Entries.P' e (-{A}) * {T(n,'sin')}) / (Real.sqrt {A} * ({V} j ^ 2 + 1 / 4)))" for n in NS)+")"*6
ppp=" + (".join(f"CRALP.Entries.W {n} * (2 * Real.sinh ({A} - Real.log {n} / 2) + CRALP.Entries.sg e * ((2 * {A} - Real.log {n}) * Real.cosh (Real.log {n} / 2)))" for n in NS)+")"*6
head=head.replace("{PMP}",pmp).replace("{PPP}",ppp)
def nest(items,op):
    out=items[-1]
    for x in reversed(items[:-1]):out=f"{op} ({x}) ({out})"
    return out
cv=" ".join(f"c{n}" for n in NS);sv=" ".join(f"s{n}" for n in NS)
hyp=" ".join(f"(hc{n} : Encl c{n} ({T(n,'cos')})) (hs{n} : Encl s{n} ({T(n,'sin')}))" for n in NS)
body=f"""def pmpBox (e : Bool) (j : ℕ) ({cv} {sv} : Grid) : Grid :=
  {nest([f"pmpTerm e j wb{n} sq{n} c{n} s{n}" for n in NS],"plus")}

theorem pmp_box (e : Bool) {{j : ℕ}} {{{cv} {sv} : Grid}} {hyp} (hp : 0 < (denP j).lo) :
    Encl (pmpBox e j {cv} {sv}) (CRALP.Assemble.pMP e j) := by
  rw [pmpSum]
  exact {nest([f"pmp_term e j (by norm_num) w{n} sqR{n} (by decide +kernel) hc{n} hs{n} hp" for n in NS],"plusSound")}

def pppBox (e : Bool) : Grid :=
  {nest([f"pppTerm e wb{n} sq{n} lg{n}" for n in NS],"plus")}

theorem ppp_box (e : Bool) : Encl (pppBox e) (CRALP.Assemble.pPP e) := by
  rw [pppSum]
  exact {nest([f"ppp_term e (by norm_num) w{n} sqR{n} (by decide +kernel) lg{n}_encl" for n in NS],"plusSound")}

theorem pppT : Encl (pppBox true) (CRALP.Assemble.pPP true) := ppp_box true
theorem pppF : Encl (pppBox false) (CRALP.Assemble.pPP false) := ppp_box false

"""
names=[f"sqR{n}" for n in NS]+["expBox_encl","expBox_lo_pos","E1_encl","E2_encl","half_encl","exp_half_log","P_log","P_neg","Pd_neg",
 "iE1_encl","pNeg_encl","pdNeg_encl","b0_encl","b1_encl","pLog_encl","sg_encl","iE2_encl","bm_encl","sqA_encl",
 "quarter_encl","denP_encl","cm_box","pmpSum","pppSum","pmp_term","ppp_term","pmp_box","ppp_box","pppT","pppF"]
for j in JS:
    t=f"{j:03d}"
    C=" ".join(f"CRALP.BulkTrig.J{t}N{n}.Cos.out" for n in NS);Sx=" ".join(f"CRALP.BulkTrig.J{t}N{n}.Sin.out" for n in NS)
    hs=" ".join(f"(cosAt (j := {j}) (z := {j}) (by norm_num) CRALP.BulkTrig.J{t}N{n}.cosActual) (sinAt (j := {j}) (z := {j}) (by norm_num) CRALP.BulkTrig.J{t}N{n}.sinActual)" for n in NS)
    body+=f"theorem denPos{t} : 0 < (denP {j}).lo := by decide +kernel\n"
    for e,E in (("true","T"),("false","F")):
        body+=f"""theorem cm{E}{t} : Encl (cmBox {e} {j}) (CRALP.GammaEntries.cm {e} {j}) := cm_box {e} {j} denPos{t}
theorem pmp{E}{t} : Encl (pmpBox {e} {j} {C} {Sx}) (CRALP.Assemble.pMP {e} {j}) :=
  pmp_box {e} {hs} denPos{t}
"""
        names+=[f"cm{E}{t}",f"pmp{E}{t}"]
text=head+body+"end CRALP.PoleBoxes\n\n"+"".join(f"#print axioms CRALP.PoleBoxes.{n}\n" for n in names)
Path(sys.argv[1]).write_text(text)
print(len(names),"audited declarations")
