#!/usr/bin/env python3
"""Write PoleConst.lean and PoleSeries.lean.

PoleConst: boxes for S1c, S2c, S4c, Kh e, the resonant integral Ib e (1/2) and Lam j.
PoleSeries: boxes for the two exponentially small pole series (sum of gpp e n, and the
sum of ec e n / (bm (n+1)^2 + u^2) for any enclosed u >= 0), jtail e, and EsP e j at j=1..85.

Usage: generate_pole_series.py OUT_DIR
"""
import sys
from pathlib import Path
out=Path(sys.argv[1]);JS=range(1,86)
A="CRALP.Assembly.a";V="CRALP.GammaSine.v";PG="CRALP.PoleGamma"
const=f"""import PoleBoxes
import DigammaBoxes

/-!
# Pole constants

Boxes for the constants of the pole series and of `EsP`: `S1c = 1 - log 2`,
`S2c = 2ψ(5/4) - ψ(1) - ψ(3/2)` (from the accepted real-argument digamma boxes),
`S4c = π²/6 - 1 - 2(1 - log 2)`, the closed form `Kh e`, the resonant integral
`Ib e (1/2)` (closed form proved here), and `Lam j = gammaBracket (v j) - gammaBracket 0`.
-/

namespace CRALP.PoleConst

open CRALP.GridTrace CRALP.DirectedInterval CRALP.DirectedEvaluation CRALP.RationalTrace
  CRALP.ResolventEnclosure CRALP.FrequencyBoxes CRALP.PrimeBoxes CRALP.PoleBoxes CRALP.DigammaBoxes

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def s1cBox : Grid := minus (point 1) lg2

theorem s1c_encl : Encl s1cBox {PG}.S1c := by
  have h := minusSound (pointSound 1) lg2_encl
  convert h using 1
  · rfl
  · (unfold {PG}.S1c; push_cast) <;> ring

def s4cBox : Grid :=
  minus (minus (gdiv (gmul piBox piBox) (point 6)) (point 1)) (gmul (point 2) (minus (point 1) lg2))

theorem s4c_encl : Encl s4cBox {PG}.S4c := by
  have h := minusSound (minusSound (gdivSound (gmulSound piBox_encl piBox_encl) (pointSound 6)
    ⟨by decide +kernel, by decide +kernel⟩) (pointSound 1))
    (gmulSound (pointSound 2) (minusSound (pointSound 1) lg2_encl))
  convert h using 1
  · rfl
  · (unfold {PG}.S4c; push_cast) <;> ring

def s2cBox : Grid :=
  minus (minus (gmul (point 2) CRALP.DigammaFinal.RealArgs.outA5) CRALP.DigammaFinal.RealArgs.outA4)
    CRALP.DigammaFinal.RealArgs.outA6

theorem s2c_encl : Encl s2cBox {PG}.S2c := by
  have p5 : CRALP.Coefficients.psiR (5/4) = (Complex.digamma (((5:ℤ):ℂ)/4)).re := by
    unfold CRALP.Coefficients.psiR
    rw [show (((5/4 : ℝ)) : ℂ) = ((5:ℤ):ℂ)/4 by norm_num]
  have p1 : CRALP.Coefficients.psiR 1 = (Complex.digamma (((4:ℤ):ℂ)/4)).re := by
    unfold CRALP.Coefficients.psiR
    rw [show (((1 : ℝ)) : ℂ) = ((4:ℤ):ℂ)/4 by norm_num]
  have p6 : CRALP.Coefficients.psiR (3/2) = (Complex.digamma (((6:ℤ):ℂ)/4)).re := by
    unfold CRALP.Coefficients.psiR
    rw [show (((3/2 : ℝ)) : ℂ) = ((6:ℤ):ℂ)/4 by norm_num]
  have h := minusSound (minusSound (gmulSound (pointSound 2) CRALP.DigammaFinal.RealArgs.digammaA5)
    CRALP.DigammaFinal.RealArgs.digammaA4) CRALP.DigammaFinal.RealArgs.digammaA6
  convert h using 1
  · rfl
  · (unfold {PG}.S2c; rw [p5, p1, p6]; push_cast) <;> ring

/-! ## exp(2a) and Kh -/

def E4 : Grid := expBox 11 5

theorem E4_encl : Encl E4 (Real.exp (2 * {A})) := by
  have h := expBox_encl 11 5 (by norm_num) (by norm_num)
  have e : ((11 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) = 2 * {A} := by unfold {A}; norm_num
  rw [e] at h
  exact h

theorem E4_pos : 0 < E4.lo ∧ 0 < E4.hi :=
  ⟨expBox_lo_pos 11 5 (by norm_num), hi_pos E4_encl (expBox_lo_pos 11 5 (by norm_num))⟩

def iE4 : Grid := gdiv (point 1) E4

theorem iE4_encl : Encl iE4 (Real.exp (2 * {A}))⁻¹ := by
  have h := gdivSound (pointSound 1) E4_encl E4_pos
  rw [show ((1 : ℤ) : ℝ) / Real.exp (2 * {A}) = (Real.exp (2 * {A}))⁻¹ by
    rw [Int.cast_one, one_div]] at h
  exact h

def c1 : Grid := half iE1
def c2 (e : Bool) : Grid := half (gmul (sgBox e) E1)

def khBox (e : Bool) : Grid :=
  gmul (point 2) (plus (plus
    (gmul (gmul c1 c1) (minus (minus E4 (point 1)) twoA))
    (gmul (gmul c1 (c2 e)) (plus (minus (plus (half (gmul twoA twoA)) twoA) (point 1)) iE4)))
    (gmul (gmul (c2 e) (c2 e)) (minus (point 1) (gmul (plus twoA (point 1)) iE4))))

theorem kh_encl (e : Bool) : Encl (khBox e) ({PG}.Kh e) := by
  have hc1 := half_encl iE1_encl
  have hc2 := half_encl (gmulSound (sg_encl e) E1_encl)
  have h := gmulSound (pointSound 2) (plusSound (plusSound
    (gmulSound (gmulSound hc1 hc1) (minusSound (minusSound E4_encl (pointSound 1)) twoA_encl))
    (gmulSound (gmulSound hc1 hc2) (plusSound (minusSound (plusSound
      (half_encl (gmulSound twoA_encl twoA_encl)) twoA_encl) (pointSound 1)) iE4_encl)))
    (gmulSound (gmulSound hc2 hc2) (minusSound (pointSound 1)
      (gmulSound (plusSound twoA_encl (pointSound 1)) iE4_encl))))
  convert h using 1
  · rfl
  · (unfold {PG}.Kh; rw [exp_neg_half, Real.exp_neg]; push_cast) <;> ring

/-! ## The resonant integral Ib e (1/2) -/

theorem Ib_half (e : Bool) : {PG}.Ib e (1/2)
    = Real.exp (-({A} / 2)) / 2 * (2 * {A} + CRALP.Entries.sg e * (Real.exp {A} - Real.exp (-{A}))) := by
  have hpt : ∀ x : ℝ, CRALP.Entries.P e x * Real.exp (-(1/2) * (x + {A}))
      = Real.exp (-({A} / 2)) / 2 * (1 + CRALP.Entries.sg e * Real.exp (-x)) := by
    intro x
    have e1 : Real.exp (x / 2) * Real.exp (-(1/2) * (x + {A})) = Real.exp (-({A} / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-(x / 2)) * Real.exp (-(1/2) * (x + {A}))
        = Real.exp (-({A} / 2)) * Real.exp (-x) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    cases e
    · show Real.sinh (x / 2) * Real.exp (-(1/2) * (x + {A}))
        = Real.exp (-({A} / 2)) / 2 * (1 + (-1) * Real.exp (-x))
      rw [Real.sinh_eq]
      linear_combination (1/2 : ℝ) * e1 - (1/2 : ℝ) * e2
    · show Real.cosh (x / 2) * Real.exp (-(1/2) * (x + {A}))
        = Real.exp (-({A} / 2)) / 2 * (1 + 1 * Real.exp (-x))
      rw [Real.cosh_eq]
      linear_combination (1/2 : ℝ) * e1 + (1/2 : ℝ) * e2
  set C := Real.exp (-({A} / 2)) / 2
  set s := CRALP.Entries.sg e
  have hF : ∀ x : ℝ, HasDerivAt (fun y => C * (y - s * Real.exp (-y))) (C * (1 + s * Real.exp (-x))) x := by
    intro x
    have h1 : HasDerivAt (fun y => Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
      (hasDerivAt_neg x).exp
    have h2 := ((hasDerivAt_id' x).sub (h1.const_mul s)).const_mul C
    refine h2.congr_deriv ?_
    ring
  unfold {PG}.Ib
  simp_rw [hpt]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
    ((by fun_prop : Continuous fun x : ℝ => C * (1 + s * Real.exp (-x))).intervalIntegrable _ _)]
  rw [neg_neg]
  ring

def ibBox (e : Bool) : Grid := gmul (half iE1) (plus twoA (gmul (sgBox e) (minus E2 iE2)))

theorem ib_encl (e : Bool) : Encl (ibBox e) ({PG}.Ib e (1/2)) := by
  have h := gmulSound (half_encl iE1_encl) (plusSound twoA_encl
    (gmulSound (sg_encl e) (minusSound E2_encl iE2_encl)))
  rw [Ib_half]
  convert h using 1
  · rfl
  · simp only [Real.exp_neg]

/-! ## Lam j -/

"""
cnames=["s1c_encl","s4c_encl","s2c_encl","E4_encl","iE4_encl","kh_encl","Ib_half","ib_encl"]
for j in JS:
    t=f"{j:03d}"
    const+=f"""noncomputable def lamBox{t} : Grid := minus (minus d{t}.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam{t} : Encl lamBox{t} ({PG}.Lam {j}) := by
  unfold {PG}.Lam
  exact minusSound gb{t} gb0
"""
    cnames.append(f"lam{t}")
const+="\nend CRALP.PoleConst\n\n"+"".join(f"#print axioms CRALP.PoleConst.{n}\n" for n in cnames)
(out/"PoleConst.lean").write_text(const)

ser=f"""import PoleConst

/-!
# Pole series

The two exponentially small series of the pole entries, split after 256 rows with
`ResolventEnclosure.split` (remainder at most 10^-340):

* `gs_encl`: a box for `∑' n, gpp e n`;
* `ecs_encl`: for any box `U` with `0 ≤ U.lo` enclosing `u`, a box for
  `∑' n, ec e n / (bm (n+1)^2 + u^2)`.

With the pole constants they give `jtail e` (`jt_encl`) and `EsP e j` at j = 1..85.
-/

namespace CRALP.PoleSeries

open Finset CRALP.GridTrace CRALP.DirectedInterval CRALP.DirectedEvaluation CRALP.RationalTrace
  CRALP.ResolventEnclosure CRALP.FrequencyBoxes CRALP.PrimeBoxes CRALP.PoleBoxes CRALP.DigammaBoxes
  CRALP.PoleConst

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-! ## Bounds on b0, b1 and q -/

theorem encl_abs {{b : Grid}} {{x : ℝ}} (h : Encl b x) (K : ℤ) (hl : -(K * logScale) ≤ b.lo)
    (hh : b.hi ≤ K * logScale) : |x| ≤ K := by
  have hS := scalePosReal
  have hl' : ((-(K * logScale) : ℤ) : ℝ) ≤ (b.lo : ℝ) := by exact_mod_cast hl
  have hh' : (b.hi : ℝ) ≤ ((K * logScale : ℤ) : ℝ) := by exact_mod_cast hh
  push_cast at hl' hh'
  have h1 : -(K : ℝ) ≤ GridTrace.val b.lo := by
    unfold GridTrace.val; rw [le_div_iff₀ hS]; linarith
  have h2 : GridTrace.val b.hi ≤ (K : ℝ) := by
    unfold GridTrace.val; rw [div_le_iff₀ hS]; linarith
  exact abs_le.mpr ⟨h1.trans h.1, h.2.trans h2⟩

theorem b0_le (e : Bool) : |{PG}.b0 e| ≤ 2 := by
  have h := encl_abs (b0_encl e) 2 (by cases e <;> decide +kernel) (by cases e <;> decide +kernel)
  exact_mod_cast h

theorem b1_le (e : Bool) : |{PG}.b1 e| ≤ 2 := by
  have h := encl_abs (b1_encl e) 2 (by cases e <;> decide +kernel) (by cases e <;> decide +kernel)
  exact_mod_cast h

theorem q4_bounds : 0 ≤ CRALP.Coefficients.q * CRALP.Coefficients.q
    * (CRALP.Coefficients.q * CRALP.Coefficients.q)
    ∧ CRALP.Coefficients.q * CRALP.Coefficients.q
    * (CRALP.Coefficients.q * CRALP.Coefficients.q) ≤ 1 := by
  have h0 : 0 ≤ CRALP.Coefficients.q := (Real.exp_pos _).le
  have h1 : CRALP.Coefficients.q ≤ 1 := by
    unfold CRALP.Coefficients.q; exact Real.exp_le_one_iff.mpr (by norm_num)
  have hqq : CRALP.Coefficients.q * CRALP.Coefficients.q ≤ 1 := by nlinarith
  exact ⟨mul_nonneg (mul_nonneg h0 h0) (mul_nonneg h0 h0), by nlinarith [mul_nonneg h0 h0]⟩

theorem X_le (e : Bool) (n : ℕ) :
    |CRALP.Coefficients.bm (n+1) * {PG}.b0 e - {PG}.b1 e|
      ≤ 2 * (CRALP.Coefficients.bm (n+1) ^ 2 - 1/4) := by
  have hb := {PG}.bm_big n
  have h0 := abs_le.mp (b0_le e)
  have h1 := abs_le.mp (b1_le e)
  have hp : 0 ≤ CRALP.Coefficients.bm (n+1) := by linarith
  have u1 := mul_le_mul_of_nonneg_left h0.2 hp
  have u2 := mul_le_mul_of_nonneg_left h0.1 hp
  have sq := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hb)
  refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith

/-! ## Grid boxes for bm and bm^2 - 1/4 -/

def bmB (m : ℕ) : Grid := gdiv (point (4 * (m : ℤ) + 1)) (point 2)

theorem bmB_encl (m : ℕ) : Encl (bmB m) (CRALP.Coefficients.bm m) := by
  have h := gdivSound (pointSound (4 * (m : ℤ) + 1)) (pointSound 2) CRALP.PoleBoxes.two_pos
  convert h using 1
  · rfl
  · (unfold CRALP.Coefficients.bm; push_cast) <;> ring

def dB (m : ℕ) : Grid := point (2 * (m : ℤ) * (2 * (m : ℤ) + 1))

theorem dB_encl (m : ℕ) : Encl (dB m) (CRALP.Coefficients.bm m ^ 2 - 1/4) := by
  have h := pointSound (2 * (m : ℤ) * (2 * (m : ℤ) + 1))
  convert h using 1
  · rfl
  · (unfold CRALP.Coefficients.bm; push_cast) <;> ring

theorem dB_pos (n : ℕ) : 0 < (dB (n+1)).lo ∧ 0 < (dB (n+1)).hi := by
  have hz : (0 : ℤ) < 2 * ((n+1 : ℕ) : ℤ) * (2 * ((n+1 : ℕ) : ℤ) + 1) := by positivity
  exact ⟨mul_pos hz scalePos, mul_pos hz scalePos⟩

def q4B : Grid := gmul (gmul qBox qBox) (gmul qBox qBox)

theorem q4B_encl : Encl q4B (CRALP.Coefficients.q * CRALP.Coefficients.q
    * (CRALP.Coefficients.q * CRALP.Coefficients.q)) :=
  gmulSound (gmulSound qBox_encl qBox_encl) (gmulSound qBox_encl qBox_encl)

def xB (e : Bool) (n : ℕ) : Grid := minus (gmul (bmB (n+1)) (pNeg e)) (pdNeg e)

theorem xB_encl (e : Bool) (n : ℕ) :
    Encl (xB e n) (CRALP.Coefficients.bm (n+1) * {PG}.b0 e - {PG}.b1 e) :=
  minusSound (gmulSound (bmB_encl (n+1)) (b0_encl e)) (b1_encl e)

/-! ## The pole-pole series -/

noncomputable def cg (e : Bool) (n : ℕ) : ℝ :=
  CRALP.Coefficients.q * CRALP.Coefficients.q * (CRALP.Coefficients.q * CRALP.Coefficients.q)
    * ((CRALP.Coefficients.bm (n+1) * {PG}.b0 e - {PG}.b1 e)
      * (CRALP.Coefficients.bm (n+1) * {PG}.b0 e - {PG}.b1 e)
      / ((CRALP.Coefficients.bm (n+1) ^ 2 - 1/4) * (CRALP.Coefficients.bm (n+1) ^ 2 - 1/4)))

theorem gpp_eq (e : Bool) (n : ℕ) :
    {PG}.gpp e n = CRALP.Coefficients.q ^ (4*n+1) * cg e n := by
  unfold {PG}.gpp {PG}.ex cg
  rw [row_eq (n+1)]
  ring

theorem cg_le (e : Bool) (n : ℕ) : |cg e n| ≤ 100 := by
  have hX := abs_le.mp (X_le e n)
  have hD : 6 ≤ CRALP.Coefficients.bm (n+1) ^ 2 - 1/4 := {PG}.q_big n
  have hDD : 0 < (CRALP.Coefficients.bm (n+1) ^ 2 - 1/4) * (CRALP.Coefficients.bm (n+1) ^ 2 - 1/4) :=
    mul_pos (by linarith) (by linarith)
  have hXX : (CRALP.Coefficients.bm (n+1) * {PG}.b0 e - {PG}.b1 e)
      * (CRALP.Coefficients.bm (n+1) * {PG}.b0 e - {PG}.b1 e)
      ≤ 4 * ((CRALP.Coefficients.bm (n+1) ^ 2 - 1/4) * (CRALP.Coefficients.bm (n+1) ^ 2 - 1/4)) := by
    nlinarith
  have hr : (CRALP.Coefficients.bm (n+1) * {PG}.b0 e - {PG}.b1 e)
      * (CRALP.Coefficients.bm (n+1) * {PG}.b0 e - {PG}.b1 e)
      / ((CRALP.Coefficients.bm (n+1) ^ 2 - 1/4) * (CRALP.Coefficients.bm (n+1) ^ 2 - 1/4)) ≤ 4 := by
    rw [div_le_iff₀ hDD]; linarith
  have hr0 : 0 ≤ (CRALP.Coefficients.bm (n+1) * {PG}.b0 e - {PG}.b1 e)
      * (CRALP.Coefficients.bm (n+1) * {PG}.b0 e - {PG}.b1 e)
      / ((CRALP.Coefficients.bm (n+1) ^ 2 - 1/4) * (CRALP.Coefficients.bm (n+1) ^ 2 - 1/4)) :=
    div_nonneg (mul_self_nonneg _) hDD.le
  have hq := q4_bounds
  unfold cg
  rw [abs_of_nonneg (mul_nonneg hq.1 hr0)]
  nlinarith

def ddB (m : ℕ) : Grid := point ((2 * (m : ℤ) * (2 * (m : ℤ) + 1)) * (2 * (m : ℤ) * (2 * (m : ℤ) + 1)))

theorem ddB_encl (m : ℕ) : Encl (ddB m)
    ((CRALP.Coefficients.bm m ^ 2 - 1/4) * (CRALP.Coefficients.bm m ^ 2 - 1/4)) := by
  have h := pointSound ((2 * (m : ℤ) * (2 * (m : ℤ) + 1)) * (2 * (m : ℤ) * (2 * (m : ℤ) + 1)))
  convert h using 1
  · rfl
  · (unfold CRALP.Coefficients.bm; push_cast) <;> ring

theorem ddB_pos (n : ℕ) : 0 < (ddB (n+1)).lo ∧ 0 < (ddB (n+1)).hi := by
  have hz : (0 : ℤ) < 2 * ((n+1 : ℕ) : ℤ) * (2 * ((n+1 : ℕ) : ℤ) + 1) := by positivity
  have hzz := mul_pos hz hz
  exact ⟨mul_pos hzz scalePos, mul_pos hzz scalePos⟩

def cgB (e : Bool) (n : ℕ) : Grid :=
  gmul q4B (gdiv (gmul (xB e n) (xB e n)) (ddB (n+1)))

theorem cgB_encl (e : Bool) (n : ℕ) : Encl (cgB e n) (cg e n) :=
  gmulSound q4B_encl (gdivSound (gmulSound (xB_encl e n) (xB_encl e n)) (ddB_encl (n+1)) (ddB_pos n))

def gsB (e : Bool) : Grid := plus (gsum (fun m => gmul (qp m) (cgB e m)) 256) tailBox

theorem gs_encl (e : Bool) : Encl (gsB e) (∑' n, {PG}.gpp e n) := by
  obtain ⟨t, ht, he⟩ := split (cg e) (cg_le e)
  have hf : (fun n => {PG}.gpp e n) = fun n => CRALP.Coefficients.q ^ (4*n+1) * cg e n :=
    funext (gpp_eq e)
  rw [hf, he]
  apply plusSound _ (tailBox_encl ht)
  apply gsumSound
  intro m _
  exact gmulSound (qp_encl m) (cgB_encl e m)

/-! ## The mode-pole series at a frequency -/

noncomputable def ce (e : Bool) (u : ℝ) (n : ℕ) : ℝ :=
  CRALP.Coefficients.q * CRALP.Coefficients.q * (CRALP.Coefficients.q * CRALP.Coefficients.q)
    * (CRALP.Entries.sg e * ((CRALP.Coefficients.bm (n+1) * {PG}.b0 e - {PG}.b1 e)
      / (CRALP.Coefficients.bm (n+1) ^ 2 - 1/4)) / (CRALP.Coefficients.bm (n+1) ^ 2 + u ^ 2))

theorem ec_eq (e : Bool) (u : ℝ) (n : ℕ) :
    {PG}.ec e n / (CRALP.Coefficients.bm (n+1) ^ 2 + u ^ 2)
      = CRALP.Coefficients.q ^ (4*n+1) * ce e u n := by
  unfold {PG}.ec {PG}.ex ce
  rw [row_eq (n+1)]
  ring

theorem ce_le (e : Bool) (u : ℝ) (n : ℕ) : |ce e u n| ≤ 100 := by
  have hX := X_le e n
  have hD : 6 ≤ CRALP.Coefficients.bm (n+1) ^ 2 - 1/4 := {PG}.q_big n
  have hD0 : 0 < CRALP.Coefficients.bm (n+1) ^ 2 - 1/4 := by linarith
  have hB : 1 ≤ CRALP.Coefficients.bm (n+1) ^ 2 + u ^ 2 := by nlinarith [sq_nonneg u]
  have hB0 : 0 < CRALP.Coefficients.bm (n+1) ^ 2 + u ^ 2 := by linarith
  have hq := q4_bounds
  have hs : |CRALP.Entries.sg e| = 1 := by cases e <;> simp [CRALP.Entries.sg]
  have hr : |(CRALP.Coefficients.bm (n+1) * {PG}.b0 e - {PG}.b1 e)
      / (CRALP.Coefficients.bm (n+1) ^ 2 - 1/4)| ≤ 2 := by
    rw [abs_div, abs_of_pos hD0, div_le_iff₀ hD0]; linarith
  have key : |CRALP.Entries.sg e * ((CRALP.Coefficients.bm (n+1) * {PG}.b0 e - {PG}.b1 e)
      / (CRALP.Coefficients.bm (n+1) ^ 2 - 1/4)) / (CRALP.Coefficients.bm (n+1) ^ 2 + u ^ 2)| ≤ 2 := by
    rw [abs_div, abs_mul, hs, one_mul, abs_of_pos hB0, div_le_iff₀ hB0]
    linarith
  unfold ce
  rw [abs_mul, abs_of_nonneg hq.1]
  nlinarith [abs_nonneg (CRALP.Entries.sg e * ((CRALP.Coefficients.bm (n+1) * {PG}.b0 e - {PG}.b1 e)
      / (CRALP.Coefficients.bm (n+1) ^ 2 - 1/4)) / (CRALP.Coefficients.bm (n+1) ^ 2 + u ^ 2))]

def ceB (e : Bool) (U : Grid) (n : ℕ) : Grid :=
  gmul q4B (gdiv (gmul (sgBox e) (gdiv (xB e n) (dB (n+1)))) (den U (n+1)))

theorem ceB_encl (e : Bool) {{U : Grid}} {{u : ℝ}} (hU : Encl U u) (h0 : 0 ≤ U.lo) (n : ℕ) :
    Encl (ceB e U n) (ce e u n) :=
  gmulSound q4B_encl (gdivSound (gmulSound (sg_encl e) (gdivSound (xB_encl e n) (dB_encl (n+1))
    (dB_pos n))) (den_encl hU (n+1)) (den_pos hU h0 (n+1)))

def ecsB (e : Bool) (U : Grid) : Grid := plus (gsum (fun m => gmul (qp m) (ceB e U m)) 256) tailBox

theorem ecs_encl (e : Bool) {{U : Grid}} {{u : ℝ}} (hU : Encl U u) (h0 : 0 ≤ U.lo) :
    Encl (ecsB e U) (∑' n, {PG}.ec e n / (CRALP.Coefficients.bm (n+1) ^ 2 + u ^ 2)) := by
  obtain ⟨t, ht, he⟩ := split (ce e u) (ce_le e u)
  have hf : (fun n => {PG}.ec e n / (CRALP.Coefficients.bm (n+1) ^ 2 + u ^ 2))
      = fun n => CRALP.Coefficients.q ^ (4*n+1) * ce e u n := funext (ec_eq e u)
  rw [hf, he]
  apply plusSound _ (tailBox_encl ht)
  apply gsumSound
  intro m _
  exact gmulSound (qp_encl m) (ceB_encl e hU h0 m)

/-! ## jtail -/

def jtB (e : Bool) : Grid :=
  minus (plus (plus (gmul (half (negative (bmBox e))) s2cBox)
      (gmul (gmul (point 2) (gmul (pNeg e) (pNeg e))) s1cBox))
      (gmul (gmul (point 2) (minus (gdiv (gmul (pNeg e) (pNeg e)) (point 4)) (gmul (pdNeg e) (pdNeg e)))) s4cBox))
    (gmul (gmul (point 2) (sgBox e)) (gsB e))

theorem jt_encl (e : Bool) : Encl (jtB e) ({PG}.jtail e) := by
  have hb0 := b0_encl e
  have hb1 := b1_encl e
  have h := minusSound (plusSound (plusSound
      (gmulSound (half_encl (negativeSound (bm_encl e))) s2c_encl)
      (gmulSound (gmulSound (pointSound 2) (gmulSound hb0 hb0)) s1c_encl))
      (gmulSound (gmulSound (pointSound 2) (minusSound (gdivSound (gmulSound hb0 hb0) (pointSound 4)
        ⟨by decide +kernel, by decide +kernel⟩) (gmulSound hb1 hb1))) s4c_encl))
    (gmulSound (gmulSound (pointSound 2) (sg_encl e)) (gs_encl e))
  convert h using 1
  · rfl
  · (unfold {PG}.jtail; push_cast) <;> ring

/-! ## EsP e j -/

def vq (j : ℕ) : Grid := plus (gmul (vBox j) (vBox j)) quarter

theorem vq_encl (j : ℕ) : Encl (vq j) ({V} j ^ 2 + 1/4) := by
  have h := plusSound (gmulSound (vBox_encl j) (vBox_encl j)) quarter_encl
  rw [show {V} j * {V} j = {V} j ^ 2 by ring] at h
  exact h

def esB (e : Bool) (j : ℕ) (rs lam : Grid) : Grid :=
  minus (gdiv (plus (plus (minus (ibBox e) (gmul (point 2) (pNeg e)))
      (gmul (pdNeg e) (minus s1cBox (minus rs (gdiv (point 1) (vq j))))))
      (gmul (gdiv (pNeg e) (point 4)) (minus s2cBox (minus (gdiv lam (gmul (point 2) (gmul (vBox j) (vBox j))))
        (gdiv (point 2) (vq j)))))) (vq j))
    (ecsB e (vBox j))

theorem es_box (e : Bool) {{j : ℕ}} {{rs lam : Grid}} (hrs : Encl rs (CRALP.GammaEntries.Rs ({V} j)))
    (hlam : Encl lam ({PG}.Lam j)) (hq : 0 < (vq j).lo)
    (hv : 0 < (gmul (point 2) (gmul (vBox j) (vBox j))).lo) :
    Encl (esB e j rs lam) ({PG}.EsP e j) := by
  have hvq := vq_encl j
  have hvq' : 0 < (vq j).lo ∧ 0 < (vq j).hi := ⟨hq, hi_pos hvq hq⟩
  have h2v := gmulSound (pointSound 2) (gmulSound (vBox_encl j) (vBox_encl j))
  have h2v' := And.intro hv (hi_pos h2v hv)
  have h := minusSound (gdivSound (plusSound (plusSound
      (minusSound (ib_encl e) (gmulSound (pointSound 2) (b0_encl e)))
      (gmulSound (b1_encl e) (minusSound s1c_encl (minusSound hrs (gdivSound (pointSound 1) hvq hvq')))))
      (gmulSound (gdivSound (b0_encl e) (pointSound 4) ⟨by decide +kernel, by decide +kernel⟩)
        (minusSound s2c_encl (minusSound (gdivSound hlam h2v h2v') (gdivSound (pointSound 2) hvq hvq')))))
      hvq hvq')
    (ecs_encl e (vBox_encl j) (vBox_lo_nonneg j))
  convert h using 1
  · rfl
  · (unfold {PG}.EsP; push_cast) <;> ring

"""
snames=["encl_abs","b0_le","b1_le","q4_bounds","X_le","bmB_encl","dB_encl","dB_pos","ddB_encl","ddB_pos","q4B_encl","xB_encl",
 "gpp_eq","cg_le","cgB_encl","gs_encl","ec_eq","ce_le","ceB_encl","ecs_encl","jt_encl","vq_encl","es_box"]
for j in JS:
    t=f"{j:03d}"
    ser+=f"theorem vqPos{t} : 0 < (vq {j}).lo := by decide +kernel\ntheorem v2Pos{t} : 0 < (gmul (point 2) (gmul (vBox {j}) (vBox {j}))).lo := by decide +kernel\n"
    for e,E in (("true","T"),("false","F")):
        ser+=f"""theorem es{E}{t} : Encl (esB {e} {j} (gdiv d{t}.im (twoV {j})) lamBox{t}) ({PG}.EsP {e} {j}) :=
  es_box {e} rs{t} lam{t} vqPos{t} v2Pos{t}
"""
        snames.append(f"es{E}{t}")
ser+="theorem jtT : Encl (jtB true) (CRALP.PoleGamma.jtail true) := jt_encl true\ntheorem jtF : Encl (jtB false) (CRALP.PoleGamma.jtail false) := jt_encl false\n"
snames+=["jtT","jtF"]
ser+="\nend CRALP.PoleSeries\n\n"+"".join(f"#print axioms CRALP.PoleSeries.{n}\n" for n in snames)
(out/"PoleSeries.lean").write_text(ser)
print(len(cnames),"PoleConst declarations;",len(snames),"PoleSeries declarations")
