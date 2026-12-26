import PoleConst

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

theorem encl_abs {b : Grid} {x : ℝ} (h : Encl b x) (K : ℤ) (hl : -(K * logScale) ≤ b.lo)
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

theorem b0_le (e : Bool) : |CRALP.PoleGamma.b0 e| ≤ 2 := by
  have h := encl_abs (b0_encl e) 2 (by cases e <;> decide +kernel) (by cases e <;> decide +kernel)
  exact_mod_cast h

theorem b1_le (e : Bool) : |CRALP.PoleGamma.b1 e| ≤ 2 := by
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
    |CRALP.Coefficients.bm (n+1) * CRALP.PoleGamma.b0 e - CRALP.PoleGamma.b1 e|
      ≤ 2 * (CRALP.Coefficients.bm (n+1) ^ 2 - 1/4) := by
  have hb := CRALP.PoleGamma.bm_big n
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
    Encl (xB e n) (CRALP.Coefficients.bm (n+1) * CRALP.PoleGamma.b0 e - CRALP.PoleGamma.b1 e) :=
  minusSound (gmulSound (bmB_encl (n+1)) (b0_encl e)) (b1_encl e)

/-! ## The pole-pole series -/

noncomputable def cg (e : Bool) (n : ℕ) : ℝ :=
  CRALP.Coefficients.q * CRALP.Coefficients.q * (CRALP.Coefficients.q * CRALP.Coefficients.q)
    * ((CRALP.Coefficients.bm (n+1) * CRALP.PoleGamma.b0 e - CRALP.PoleGamma.b1 e)
      * (CRALP.Coefficients.bm (n+1) * CRALP.PoleGamma.b0 e - CRALP.PoleGamma.b1 e)
      / ((CRALP.Coefficients.bm (n+1) ^ 2 - 1/4) * (CRALP.Coefficients.bm (n+1) ^ 2 - 1/4)))

theorem gpp_eq (e : Bool) (n : ℕ) :
    CRALP.PoleGamma.gpp e n = CRALP.Coefficients.q ^ (4*n+1) * cg e n := by
  unfold CRALP.PoleGamma.gpp CRALP.PoleGamma.ex cg
  rw [row_eq (n+1)]
  ring

theorem cg_le (e : Bool) (n : ℕ) : |cg e n| ≤ 100 := by
  have hX := abs_le.mp (X_le e n)
  have hD : 6 ≤ CRALP.Coefficients.bm (n+1) ^ 2 - 1/4 := CRALP.PoleGamma.q_big n
  have hDD : 0 < (CRALP.Coefficients.bm (n+1) ^ 2 - 1/4) * (CRALP.Coefficients.bm (n+1) ^ 2 - 1/4) :=
    mul_pos (by linarith) (by linarith)
  have hXX : (CRALP.Coefficients.bm (n+1) * CRALP.PoleGamma.b0 e - CRALP.PoleGamma.b1 e)
      * (CRALP.Coefficients.bm (n+1) * CRALP.PoleGamma.b0 e - CRALP.PoleGamma.b1 e)
      ≤ 4 * ((CRALP.Coefficients.bm (n+1) ^ 2 - 1/4) * (CRALP.Coefficients.bm (n+1) ^ 2 - 1/4)) := by
    nlinarith
  have hr : (CRALP.Coefficients.bm (n+1) * CRALP.PoleGamma.b0 e - CRALP.PoleGamma.b1 e)
      * (CRALP.Coefficients.bm (n+1) * CRALP.PoleGamma.b0 e - CRALP.PoleGamma.b1 e)
      / ((CRALP.Coefficients.bm (n+1) ^ 2 - 1/4) * (CRALP.Coefficients.bm (n+1) ^ 2 - 1/4)) ≤ 4 := by
    rw [div_le_iff₀ hDD]; linarith
  have hr0 : 0 ≤ (CRALP.Coefficients.bm (n+1) * CRALP.PoleGamma.b0 e - CRALP.PoleGamma.b1 e)
      * (CRALP.Coefficients.bm (n+1) * CRALP.PoleGamma.b0 e - CRALP.PoleGamma.b1 e)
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

theorem gs_encl (e : Bool) : Encl (gsB e) (∑' n, CRALP.PoleGamma.gpp e n) := by
  obtain ⟨t, ht, he⟩ := split (cg e) (cg_le e)
  have hf : (fun n => CRALP.PoleGamma.gpp e n) = fun n => CRALP.Coefficients.q ^ (4*n+1) * cg e n :=
    funext (gpp_eq e)
  rw [hf, he]
  apply plusSound _ (tailBox_encl ht)
  apply gsumSound
  intro m _
  exact gmulSound (qp_encl m) (cgB_encl e m)

/-! ## The mode-pole series at a frequency -/

noncomputable def ce (e : Bool) (u : ℝ) (n : ℕ) : ℝ :=
  CRALP.Coefficients.q * CRALP.Coefficients.q * (CRALP.Coefficients.q * CRALP.Coefficients.q)
    * (CRALP.Entries.sg e * ((CRALP.Coefficients.bm (n+1) * CRALP.PoleGamma.b0 e - CRALP.PoleGamma.b1 e)
      / (CRALP.Coefficients.bm (n+1) ^ 2 - 1/4)) / (CRALP.Coefficients.bm (n+1) ^ 2 + u ^ 2))

theorem ec_eq (e : Bool) (u : ℝ) (n : ℕ) :
    CRALP.PoleGamma.ec e n / (CRALP.Coefficients.bm (n+1) ^ 2 + u ^ 2)
      = CRALP.Coefficients.q ^ (4*n+1) * ce e u n := by
  unfold CRALP.PoleGamma.ec CRALP.PoleGamma.ex ce
  rw [row_eq (n+1)]
  ring

theorem ce_le (e : Bool) (u : ℝ) (n : ℕ) : |ce e u n| ≤ 100 := by
  have hX := X_le e n
  have hD : 6 ≤ CRALP.Coefficients.bm (n+1) ^ 2 - 1/4 := CRALP.PoleGamma.q_big n
  have hD0 : 0 < CRALP.Coefficients.bm (n+1) ^ 2 - 1/4 := by linarith
  have hB : 1 ≤ CRALP.Coefficients.bm (n+1) ^ 2 + u ^ 2 := by nlinarith [sq_nonneg u]
  have hB0 : 0 < CRALP.Coefficients.bm (n+1) ^ 2 + u ^ 2 := by linarith
  have hq := q4_bounds
  have hs : |CRALP.Entries.sg e| = 1 := by cases e <;> simp [CRALP.Entries.sg]
  have hr : |(CRALP.Coefficients.bm (n+1) * CRALP.PoleGamma.b0 e - CRALP.PoleGamma.b1 e)
      / (CRALP.Coefficients.bm (n+1) ^ 2 - 1/4)| ≤ 2 := by
    rw [abs_div, abs_of_pos hD0, div_le_iff₀ hD0]; linarith
  have key : |CRALP.Entries.sg e * ((CRALP.Coefficients.bm (n+1) * CRALP.PoleGamma.b0 e - CRALP.PoleGamma.b1 e)
      / (CRALP.Coefficients.bm (n+1) ^ 2 - 1/4)) / (CRALP.Coefficients.bm (n+1) ^ 2 + u ^ 2)| ≤ 2 := by
    rw [abs_div, abs_mul, hs, one_mul, abs_of_pos hB0, div_le_iff₀ hB0]
    linarith
  unfold ce
  rw [abs_mul, abs_of_nonneg hq.1]
  nlinarith [abs_nonneg (CRALP.Entries.sg e * ((CRALP.Coefficients.bm (n+1) * CRALP.PoleGamma.b0 e - CRALP.PoleGamma.b1 e)
      / (CRALP.Coefficients.bm (n+1) ^ 2 - 1/4)) / (CRALP.Coefficients.bm (n+1) ^ 2 + u ^ 2))]

def ceB (e : Bool) (U : Grid) (n : ℕ) : Grid :=
  gmul q4B (gdiv (gmul (sgBox e) (gdiv (xB e n) (dB (n+1)))) (den U (n+1)))

theorem ceB_encl (e : Bool) {U : Grid} {u : ℝ} (hU : Encl U u) (h0 : 0 ≤ U.lo) (n : ℕ) :
    Encl (ceB e U n) (ce e u n) :=
  gmulSound q4B_encl (gdivSound (gmulSound (sg_encl e) (gdivSound (xB_encl e n) (dB_encl (n+1))
    (dB_pos n))) (den_encl hU (n+1)) (den_pos hU h0 (n+1)))

def ecsB (e : Bool) (U : Grid) : Grid := plus (gsum (fun m => gmul (qp m) (ceB e U m)) 256) tailBox

theorem ecs_encl (e : Bool) {U : Grid} {u : ℝ} (hU : Encl U u) (h0 : 0 ≤ U.lo) :
    Encl (ecsB e U) (∑' n, CRALP.PoleGamma.ec e n / (CRALP.Coefficients.bm (n+1) ^ 2 + u ^ 2)) := by
  obtain ⟨t, ht, he⟩ := split (ce e u) (ce_le e u)
  have hf : (fun n => CRALP.PoleGamma.ec e n / (CRALP.Coefficients.bm (n+1) ^ 2 + u ^ 2))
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

theorem jt_encl (e : Bool) : Encl (jtB e) (CRALP.PoleGamma.jtail e) := by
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
  · (unfold CRALP.PoleGamma.jtail; push_cast) <;> ring

/-! ## EsP e j -/

def vq (j : ℕ) : Grid := plus (gmul (vBox j) (vBox j)) quarter

theorem vq_encl (j : ℕ) : Encl (vq j) (CRALP.GammaSine.v j ^ 2 + 1/4) := by
  have h := plusSound (gmulSound (vBox_encl j) (vBox_encl j)) quarter_encl
  rw [show CRALP.GammaSine.v j * CRALP.GammaSine.v j = CRALP.GammaSine.v j ^ 2 by ring] at h
  exact h

def esB (e : Bool) (j : ℕ) (rs lam : Grid) : Grid :=
  minus (gdiv (plus (plus (minus (ibBox e) (gmul (point 2) (pNeg e)))
      (gmul (pdNeg e) (minus s1cBox (minus rs (gdiv (point 1) (vq j))))))
      (gmul (gdiv (pNeg e) (point 4)) (minus s2cBox (minus (gdiv lam (gmul (point 2) (gmul (vBox j) (vBox j))))
        (gdiv (point 2) (vq j)))))) (vq j))
    (ecsB e (vBox j))

theorem es_box (e : Bool) {j : ℕ} {rs lam : Grid} (hrs : Encl rs (CRALP.GammaEntries.Rs (CRALP.GammaSine.v j)))
    (hlam : Encl lam (CRALP.PoleGamma.Lam j)) (hq : 0 < (vq j).lo)
    (hv : 0 < (gmul (point 2) (gmul (vBox j) (vBox j))).lo) :
    Encl (esB e j rs lam) (CRALP.PoleGamma.EsP e j) := by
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
  · (unfold CRALP.PoleGamma.EsP; push_cast) <;> ring

theorem vqPos001 : 0 < (vq 1).lo := by decide +kernel
theorem v2Pos001 : 0 < (gmul (point 2) (gmul (vBox 1) (vBox 1))).lo := by decide +kernel
theorem esT001 : Encl (esB true 1 (gdiv d001.im (twoV 1)) lamBox001) (CRALP.PoleGamma.EsP true 1) :=
  es_box true rs001 lam001 vqPos001 v2Pos001
theorem esF001 : Encl (esB false 1 (gdiv d001.im (twoV 1)) lamBox001) (CRALP.PoleGamma.EsP false 1) :=
  es_box false rs001 lam001 vqPos001 v2Pos001
theorem vqPos002 : 0 < (vq 2).lo := by decide +kernel
theorem v2Pos002 : 0 < (gmul (point 2) (gmul (vBox 2) (vBox 2))).lo := by decide +kernel
theorem esT002 : Encl (esB true 2 (gdiv d002.im (twoV 2)) lamBox002) (CRALP.PoleGamma.EsP true 2) :=
  es_box true rs002 lam002 vqPos002 v2Pos002
theorem esF002 : Encl (esB false 2 (gdiv d002.im (twoV 2)) lamBox002) (CRALP.PoleGamma.EsP false 2) :=
  es_box false rs002 lam002 vqPos002 v2Pos002
theorem vqPos003 : 0 < (vq 3).lo := by decide +kernel
theorem v2Pos003 : 0 < (gmul (point 2) (gmul (vBox 3) (vBox 3))).lo := by decide +kernel
theorem esT003 : Encl (esB true 3 (gdiv d003.im (twoV 3)) lamBox003) (CRALP.PoleGamma.EsP true 3) :=
  es_box true rs003 lam003 vqPos003 v2Pos003
theorem esF003 : Encl (esB false 3 (gdiv d003.im (twoV 3)) lamBox003) (CRALP.PoleGamma.EsP false 3) :=
  es_box false rs003 lam003 vqPos003 v2Pos003
theorem vqPos004 : 0 < (vq 4).lo := by decide +kernel
theorem v2Pos004 : 0 < (gmul (point 2) (gmul (vBox 4) (vBox 4))).lo := by decide +kernel
theorem esT004 : Encl (esB true 4 (gdiv d004.im (twoV 4)) lamBox004) (CRALP.PoleGamma.EsP true 4) :=
  es_box true rs004 lam004 vqPos004 v2Pos004
theorem esF004 : Encl (esB false 4 (gdiv d004.im (twoV 4)) lamBox004) (CRALP.PoleGamma.EsP false 4) :=
  es_box false rs004 lam004 vqPos004 v2Pos004
theorem vqPos005 : 0 < (vq 5).lo := by decide +kernel
theorem v2Pos005 : 0 < (gmul (point 2) (gmul (vBox 5) (vBox 5))).lo := by decide +kernel
theorem esT005 : Encl (esB true 5 (gdiv d005.im (twoV 5)) lamBox005) (CRALP.PoleGamma.EsP true 5) :=
  es_box true rs005 lam005 vqPos005 v2Pos005
theorem esF005 : Encl (esB false 5 (gdiv d005.im (twoV 5)) lamBox005) (CRALP.PoleGamma.EsP false 5) :=
  es_box false rs005 lam005 vqPos005 v2Pos005
theorem vqPos006 : 0 < (vq 6).lo := by decide +kernel
theorem v2Pos006 : 0 < (gmul (point 2) (gmul (vBox 6) (vBox 6))).lo := by decide +kernel
theorem esT006 : Encl (esB true 6 (gdiv d006.im (twoV 6)) lamBox006) (CRALP.PoleGamma.EsP true 6) :=
  es_box true rs006 lam006 vqPos006 v2Pos006
theorem esF006 : Encl (esB false 6 (gdiv d006.im (twoV 6)) lamBox006) (CRALP.PoleGamma.EsP false 6) :=
  es_box false rs006 lam006 vqPos006 v2Pos006
theorem vqPos007 : 0 < (vq 7).lo := by decide +kernel
theorem v2Pos007 : 0 < (gmul (point 2) (gmul (vBox 7) (vBox 7))).lo := by decide +kernel
theorem esT007 : Encl (esB true 7 (gdiv d007.im (twoV 7)) lamBox007) (CRALP.PoleGamma.EsP true 7) :=
  es_box true rs007 lam007 vqPos007 v2Pos007
theorem esF007 : Encl (esB false 7 (gdiv d007.im (twoV 7)) lamBox007) (CRALP.PoleGamma.EsP false 7) :=
  es_box false rs007 lam007 vqPos007 v2Pos007
theorem vqPos008 : 0 < (vq 8).lo := by decide +kernel
theorem v2Pos008 : 0 < (gmul (point 2) (gmul (vBox 8) (vBox 8))).lo := by decide +kernel
theorem esT008 : Encl (esB true 8 (gdiv d008.im (twoV 8)) lamBox008) (CRALP.PoleGamma.EsP true 8) :=
  es_box true rs008 lam008 vqPos008 v2Pos008
theorem esF008 : Encl (esB false 8 (gdiv d008.im (twoV 8)) lamBox008) (CRALP.PoleGamma.EsP false 8) :=
  es_box false rs008 lam008 vqPos008 v2Pos008
theorem vqPos009 : 0 < (vq 9).lo := by decide +kernel
theorem v2Pos009 : 0 < (gmul (point 2) (gmul (vBox 9) (vBox 9))).lo := by decide +kernel
theorem esT009 : Encl (esB true 9 (gdiv d009.im (twoV 9)) lamBox009) (CRALP.PoleGamma.EsP true 9) :=
  es_box true rs009 lam009 vqPos009 v2Pos009
theorem esF009 : Encl (esB false 9 (gdiv d009.im (twoV 9)) lamBox009) (CRALP.PoleGamma.EsP false 9) :=
  es_box false rs009 lam009 vqPos009 v2Pos009
theorem vqPos010 : 0 < (vq 10).lo := by decide +kernel
theorem v2Pos010 : 0 < (gmul (point 2) (gmul (vBox 10) (vBox 10))).lo := by decide +kernel
theorem esT010 : Encl (esB true 10 (gdiv d010.im (twoV 10)) lamBox010) (CRALP.PoleGamma.EsP true 10) :=
  es_box true rs010 lam010 vqPos010 v2Pos010
theorem esF010 : Encl (esB false 10 (gdiv d010.im (twoV 10)) lamBox010) (CRALP.PoleGamma.EsP false 10) :=
  es_box false rs010 lam010 vqPos010 v2Pos010
theorem vqPos011 : 0 < (vq 11).lo := by decide +kernel
theorem v2Pos011 : 0 < (gmul (point 2) (gmul (vBox 11) (vBox 11))).lo := by decide +kernel
theorem esT011 : Encl (esB true 11 (gdiv d011.im (twoV 11)) lamBox011) (CRALP.PoleGamma.EsP true 11) :=
  es_box true rs011 lam011 vqPos011 v2Pos011
theorem esF011 : Encl (esB false 11 (gdiv d011.im (twoV 11)) lamBox011) (CRALP.PoleGamma.EsP false 11) :=
  es_box false rs011 lam011 vqPos011 v2Pos011
theorem vqPos012 : 0 < (vq 12).lo := by decide +kernel
theorem v2Pos012 : 0 < (gmul (point 2) (gmul (vBox 12) (vBox 12))).lo := by decide +kernel
theorem esT012 : Encl (esB true 12 (gdiv d012.im (twoV 12)) lamBox012) (CRALP.PoleGamma.EsP true 12) :=
  es_box true rs012 lam012 vqPos012 v2Pos012
theorem esF012 : Encl (esB false 12 (gdiv d012.im (twoV 12)) lamBox012) (CRALP.PoleGamma.EsP false 12) :=
  es_box false rs012 lam012 vqPos012 v2Pos012
theorem vqPos013 : 0 < (vq 13).lo := by decide +kernel
theorem v2Pos013 : 0 < (gmul (point 2) (gmul (vBox 13) (vBox 13))).lo := by decide +kernel
theorem esT013 : Encl (esB true 13 (gdiv d013.im (twoV 13)) lamBox013) (CRALP.PoleGamma.EsP true 13) :=
  es_box true rs013 lam013 vqPos013 v2Pos013
theorem esF013 : Encl (esB false 13 (gdiv d013.im (twoV 13)) lamBox013) (CRALP.PoleGamma.EsP false 13) :=
  es_box false rs013 lam013 vqPos013 v2Pos013
theorem vqPos014 : 0 < (vq 14).lo := by decide +kernel
theorem v2Pos014 : 0 < (gmul (point 2) (gmul (vBox 14) (vBox 14))).lo := by decide +kernel
theorem esT014 : Encl (esB true 14 (gdiv d014.im (twoV 14)) lamBox014) (CRALP.PoleGamma.EsP true 14) :=
  es_box true rs014 lam014 vqPos014 v2Pos014
theorem esF014 : Encl (esB false 14 (gdiv d014.im (twoV 14)) lamBox014) (CRALP.PoleGamma.EsP false 14) :=
  es_box false rs014 lam014 vqPos014 v2Pos014
theorem vqPos015 : 0 < (vq 15).lo := by decide +kernel
theorem v2Pos015 : 0 < (gmul (point 2) (gmul (vBox 15) (vBox 15))).lo := by decide +kernel
theorem esT015 : Encl (esB true 15 (gdiv d015.im (twoV 15)) lamBox015) (CRALP.PoleGamma.EsP true 15) :=
  es_box true rs015 lam015 vqPos015 v2Pos015
theorem esF015 : Encl (esB false 15 (gdiv d015.im (twoV 15)) lamBox015) (CRALP.PoleGamma.EsP false 15) :=
  es_box false rs015 lam015 vqPos015 v2Pos015
theorem vqPos016 : 0 < (vq 16).lo := by decide +kernel
theorem v2Pos016 : 0 < (gmul (point 2) (gmul (vBox 16) (vBox 16))).lo := by decide +kernel
theorem esT016 : Encl (esB true 16 (gdiv d016.im (twoV 16)) lamBox016) (CRALP.PoleGamma.EsP true 16) :=
  es_box true rs016 lam016 vqPos016 v2Pos016
theorem esF016 : Encl (esB false 16 (gdiv d016.im (twoV 16)) lamBox016) (CRALP.PoleGamma.EsP false 16) :=
  es_box false rs016 lam016 vqPos016 v2Pos016
theorem vqPos017 : 0 < (vq 17).lo := by decide +kernel
theorem v2Pos017 : 0 < (gmul (point 2) (gmul (vBox 17) (vBox 17))).lo := by decide +kernel
theorem esT017 : Encl (esB true 17 (gdiv d017.im (twoV 17)) lamBox017) (CRALP.PoleGamma.EsP true 17) :=
  es_box true rs017 lam017 vqPos017 v2Pos017
theorem esF017 : Encl (esB false 17 (gdiv d017.im (twoV 17)) lamBox017) (CRALP.PoleGamma.EsP false 17) :=
  es_box false rs017 lam017 vqPos017 v2Pos017
theorem vqPos018 : 0 < (vq 18).lo := by decide +kernel
theorem v2Pos018 : 0 < (gmul (point 2) (gmul (vBox 18) (vBox 18))).lo := by decide +kernel
theorem esT018 : Encl (esB true 18 (gdiv d018.im (twoV 18)) lamBox018) (CRALP.PoleGamma.EsP true 18) :=
  es_box true rs018 lam018 vqPos018 v2Pos018
theorem esF018 : Encl (esB false 18 (gdiv d018.im (twoV 18)) lamBox018) (CRALP.PoleGamma.EsP false 18) :=
  es_box false rs018 lam018 vqPos018 v2Pos018
theorem vqPos019 : 0 < (vq 19).lo := by decide +kernel
theorem v2Pos019 : 0 < (gmul (point 2) (gmul (vBox 19) (vBox 19))).lo := by decide +kernel
theorem esT019 : Encl (esB true 19 (gdiv d019.im (twoV 19)) lamBox019) (CRALP.PoleGamma.EsP true 19) :=
  es_box true rs019 lam019 vqPos019 v2Pos019
theorem esF019 : Encl (esB false 19 (gdiv d019.im (twoV 19)) lamBox019) (CRALP.PoleGamma.EsP false 19) :=
  es_box false rs019 lam019 vqPos019 v2Pos019
theorem vqPos020 : 0 < (vq 20).lo := by decide +kernel
theorem v2Pos020 : 0 < (gmul (point 2) (gmul (vBox 20) (vBox 20))).lo := by decide +kernel
theorem esT020 : Encl (esB true 20 (gdiv d020.im (twoV 20)) lamBox020) (CRALP.PoleGamma.EsP true 20) :=
  es_box true rs020 lam020 vqPos020 v2Pos020
theorem esF020 : Encl (esB false 20 (gdiv d020.im (twoV 20)) lamBox020) (CRALP.PoleGamma.EsP false 20) :=
  es_box false rs020 lam020 vqPos020 v2Pos020
theorem vqPos021 : 0 < (vq 21).lo := by decide +kernel
theorem v2Pos021 : 0 < (gmul (point 2) (gmul (vBox 21) (vBox 21))).lo := by decide +kernel
theorem esT021 : Encl (esB true 21 (gdiv d021.im (twoV 21)) lamBox021) (CRALP.PoleGamma.EsP true 21) :=
  es_box true rs021 lam021 vqPos021 v2Pos021
theorem esF021 : Encl (esB false 21 (gdiv d021.im (twoV 21)) lamBox021) (CRALP.PoleGamma.EsP false 21) :=
  es_box false rs021 lam021 vqPos021 v2Pos021
theorem vqPos022 : 0 < (vq 22).lo := by decide +kernel
theorem v2Pos022 : 0 < (gmul (point 2) (gmul (vBox 22) (vBox 22))).lo := by decide +kernel
theorem esT022 : Encl (esB true 22 (gdiv d022.im (twoV 22)) lamBox022) (CRALP.PoleGamma.EsP true 22) :=
  es_box true rs022 lam022 vqPos022 v2Pos022
theorem esF022 : Encl (esB false 22 (gdiv d022.im (twoV 22)) lamBox022) (CRALP.PoleGamma.EsP false 22) :=
  es_box false rs022 lam022 vqPos022 v2Pos022
theorem vqPos023 : 0 < (vq 23).lo := by decide +kernel
theorem v2Pos023 : 0 < (gmul (point 2) (gmul (vBox 23) (vBox 23))).lo := by decide +kernel
theorem esT023 : Encl (esB true 23 (gdiv d023.im (twoV 23)) lamBox023) (CRALP.PoleGamma.EsP true 23) :=
  es_box true rs023 lam023 vqPos023 v2Pos023
theorem esF023 : Encl (esB false 23 (gdiv d023.im (twoV 23)) lamBox023) (CRALP.PoleGamma.EsP false 23) :=
  es_box false rs023 lam023 vqPos023 v2Pos023
theorem vqPos024 : 0 < (vq 24).lo := by decide +kernel
theorem v2Pos024 : 0 < (gmul (point 2) (gmul (vBox 24) (vBox 24))).lo := by decide +kernel
theorem esT024 : Encl (esB true 24 (gdiv d024.im (twoV 24)) lamBox024) (CRALP.PoleGamma.EsP true 24) :=
  es_box true rs024 lam024 vqPos024 v2Pos024
theorem esF024 : Encl (esB false 24 (gdiv d024.im (twoV 24)) lamBox024) (CRALP.PoleGamma.EsP false 24) :=
  es_box false rs024 lam024 vqPos024 v2Pos024
theorem vqPos025 : 0 < (vq 25).lo := by decide +kernel
theorem v2Pos025 : 0 < (gmul (point 2) (gmul (vBox 25) (vBox 25))).lo := by decide +kernel
theorem esT025 : Encl (esB true 25 (gdiv d025.im (twoV 25)) lamBox025) (CRALP.PoleGamma.EsP true 25) :=
  es_box true rs025 lam025 vqPos025 v2Pos025
theorem esF025 : Encl (esB false 25 (gdiv d025.im (twoV 25)) lamBox025) (CRALP.PoleGamma.EsP false 25) :=
  es_box false rs025 lam025 vqPos025 v2Pos025
theorem vqPos026 : 0 < (vq 26).lo := by decide +kernel
theorem v2Pos026 : 0 < (gmul (point 2) (gmul (vBox 26) (vBox 26))).lo := by decide +kernel
theorem esT026 : Encl (esB true 26 (gdiv d026.im (twoV 26)) lamBox026) (CRALP.PoleGamma.EsP true 26) :=
  es_box true rs026 lam026 vqPos026 v2Pos026
theorem esF026 : Encl (esB false 26 (gdiv d026.im (twoV 26)) lamBox026) (CRALP.PoleGamma.EsP false 26) :=
  es_box false rs026 lam026 vqPos026 v2Pos026
theorem vqPos027 : 0 < (vq 27).lo := by decide +kernel
theorem v2Pos027 : 0 < (gmul (point 2) (gmul (vBox 27) (vBox 27))).lo := by decide +kernel
theorem esT027 : Encl (esB true 27 (gdiv d027.im (twoV 27)) lamBox027) (CRALP.PoleGamma.EsP true 27) :=
  es_box true rs027 lam027 vqPos027 v2Pos027
theorem esF027 : Encl (esB false 27 (gdiv d027.im (twoV 27)) lamBox027) (CRALP.PoleGamma.EsP false 27) :=
  es_box false rs027 lam027 vqPos027 v2Pos027
theorem vqPos028 : 0 < (vq 28).lo := by decide +kernel
theorem v2Pos028 : 0 < (gmul (point 2) (gmul (vBox 28) (vBox 28))).lo := by decide +kernel
theorem esT028 : Encl (esB true 28 (gdiv d028.im (twoV 28)) lamBox028) (CRALP.PoleGamma.EsP true 28) :=
  es_box true rs028 lam028 vqPos028 v2Pos028
theorem esF028 : Encl (esB false 28 (gdiv d028.im (twoV 28)) lamBox028) (CRALP.PoleGamma.EsP false 28) :=
  es_box false rs028 lam028 vqPos028 v2Pos028
theorem vqPos029 : 0 < (vq 29).lo := by decide +kernel
theorem v2Pos029 : 0 < (gmul (point 2) (gmul (vBox 29) (vBox 29))).lo := by decide +kernel
theorem esT029 : Encl (esB true 29 (gdiv d029.im (twoV 29)) lamBox029) (CRALP.PoleGamma.EsP true 29) :=
  es_box true rs029 lam029 vqPos029 v2Pos029
theorem esF029 : Encl (esB false 29 (gdiv d029.im (twoV 29)) lamBox029) (CRALP.PoleGamma.EsP false 29) :=
  es_box false rs029 lam029 vqPos029 v2Pos029
theorem vqPos030 : 0 < (vq 30).lo := by decide +kernel
theorem v2Pos030 : 0 < (gmul (point 2) (gmul (vBox 30) (vBox 30))).lo := by decide +kernel
theorem esT030 : Encl (esB true 30 (gdiv d030.im (twoV 30)) lamBox030) (CRALP.PoleGamma.EsP true 30) :=
  es_box true rs030 lam030 vqPos030 v2Pos030
theorem esF030 : Encl (esB false 30 (gdiv d030.im (twoV 30)) lamBox030) (CRALP.PoleGamma.EsP false 30) :=
  es_box false rs030 lam030 vqPos030 v2Pos030
theorem vqPos031 : 0 < (vq 31).lo := by decide +kernel
theorem v2Pos031 : 0 < (gmul (point 2) (gmul (vBox 31) (vBox 31))).lo := by decide +kernel
theorem esT031 : Encl (esB true 31 (gdiv d031.im (twoV 31)) lamBox031) (CRALP.PoleGamma.EsP true 31) :=
  es_box true rs031 lam031 vqPos031 v2Pos031
theorem esF031 : Encl (esB false 31 (gdiv d031.im (twoV 31)) lamBox031) (CRALP.PoleGamma.EsP false 31) :=
  es_box false rs031 lam031 vqPos031 v2Pos031
theorem vqPos032 : 0 < (vq 32).lo := by decide +kernel
theorem v2Pos032 : 0 < (gmul (point 2) (gmul (vBox 32) (vBox 32))).lo := by decide +kernel
theorem esT032 : Encl (esB true 32 (gdiv d032.im (twoV 32)) lamBox032) (CRALP.PoleGamma.EsP true 32) :=
  es_box true rs032 lam032 vqPos032 v2Pos032
theorem esF032 : Encl (esB false 32 (gdiv d032.im (twoV 32)) lamBox032) (CRALP.PoleGamma.EsP false 32) :=
  es_box false rs032 lam032 vqPos032 v2Pos032
theorem vqPos033 : 0 < (vq 33).lo := by decide +kernel
theorem v2Pos033 : 0 < (gmul (point 2) (gmul (vBox 33) (vBox 33))).lo := by decide +kernel
theorem esT033 : Encl (esB true 33 (gdiv d033.im (twoV 33)) lamBox033) (CRALP.PoleGamma.EsP true 33) :=
  es_box true rs033 lam033 vqPos033 v2Pos033
theorem esF033 : Encl (esB false 33 (gdiv d033.im (twoV 33)) lamBox033) (CRALP.PoleGamma.EsP false 33) :=
  es_box false rs033 lam033 vqPos033 v2Pos033
theorem vqPos034 : 0 < (vq 34).lo := by decide +kernel
theorem v2Pos034 : 0 < (gmul (point 2) (gmul (vBox 34) (vBox 34))).lo := by decide +kernel
theorem esT034 : Encl (esB true 34 (gdiv d034.im (twoV 34)) lamBox034) (CRALP.PoleGamma.EsP true 34) :=
  es_box true rs034 lam034 vqPos034 v2Pos034
theorem esF034 : Encl (esB false 34 (gdiv d034.im (twoV 34)) lamBox034) (CRALP.PoleGamma.EsP false 34) :=
  es_box false rs034 lam034 vqPos034 v2Pos034
theorem vqPos035 : 0 < (vq 35).lo := by decide +kernel
theorem v2Pos035 : 0 < (gmul (point 2) (gmul (vBox 35) (vBox 35))).lo := by decide +kernel
theorem esT035 : Encl (esB true 35 (gdiv d035.im (twoV 35)) lamBox035) (CRALP.PoleGamma.EsP true 35) :=
  es_box true rs035 lam035 vqPos035 v2Pos035
theorem esF035 : Encl (esB false 35 (gdiv d035.im (twoV 35)) lamBox035) (CRALP.PoleGamma.EsP false 35) :=
  es_box false rs035 lam035 vqPos035 v2Pos035
theorem vqPos036 : 0 < (vq 36).lo := by decide +kernel
theorem v2Pos036 : 0 < (gmul (point 2) (gmul (vBox 36) (vBox 36))).lo := by decide +kernel
theorem esT036 : Encl (esB true 36 (gdiv d036.im (twoV 36)) lamBox036) (CRALP.PoleGamma.EsP true 36) :=
  es_box true rs036 lam036 vqPos036 v2Pos036
theorem esF036 : Encl (esB false 36 (gdiv d036.im (twoV 36)) lamBox036) (CRALP.PoleGamma.EsP false 36) :=
  es_box false rs036 lam036 vqPos036 v2Pos036
theorem vqPos037 : 0 < (vq 37).lo := by decide +kernel
theorem v2Pos037 : 0 < (gmul (point 2) (gmul (vBox 37) (vBox 37))).lo := by decide +kernel
theorem esT037 : Encl (esB true 37 (gdiv d037.im (twoV 37)) lamBox037) (CRALP.PoleGamma.EsP true 37) :=
  es_box true rs037 lam037 vqPos037 v2Pos037
theorem esF037 : Encl (esB false 37 (gdiv d037.im (twoV 37)) lamBox037) (CRALP.PoleGamma.EsP false 37) :=
  es_box false rs037 lam037 vqPos037 v2Pos037
theorem vqPos038 : 0 < (vq 38).lo := by decide +kernel
theorem v2Pos038 : 0 < (gmul (point 2) (gmul (vBox 38) (vBox 38))).lo := by decide +kernel
theorem esT038 : Encl (esB true 38 (gdiv d038.im (twoV 38)) lamBox038) (CRALP.PoleGamma.EsP true 38) :=
  es_box true rs038 lam038 vqPos038 v2Pos038
theorem esF038 : Encl (esB false 38 (gdiv d038.im (twoV 38)) lamBox038) (CRALP.PoleGamma.EsP false 38) :=
  es_box false rs038 lam038 vqPos038 v2Pos038
theorem vqPos039 : 0 < (vq 39).lo := by decide +kernel
theorem v2Pos039 : 0 < (gmul (point 2) (gmul (vBox 39) (vBox 39))).lo := by decide +kernel
theorem esT039 : Encl (esB true 39 (gdiv d039.im (twoV 39)) lamBox039) (CRALP.PoleGamma.EsP true 39) :=
  es_box true rs039 lam039 vqPos039 v2Pos039
theorem esF039 : Encl (esB false 39 (gdiv d039.im (twoV 39)) lamBox039) (CRALP.PoleGamma.EsP false 39) :=
  es_box false rs039 lam039 vqPos039 v2Pos039
theorem vqPos040 : 0 < (vq 40).lo := by decide +kernel
theorem v2Pos040 : 0 < (gmul (point 2) (gmul (vBox 40) (vBox 40))).lo := by decide +kernel
theorem esT040 : Encl (esB true 40 (gdiv d040.im (twoV 40)) lamBox040) (CRALP.PoleGamma.EsP true 40) :=
  es_box true rs040 lam040 vqPos040 v2Pos040
theorem esF040 : Encl (esB false 40 (gdiv d040.im (twoV 40)) lamBox040) (CRALP.PoleGamma.EsP false 40) :=
  es_box false rs040 lam040 vqPos040 v2Pos040
theorem vqPos041 : 0 < (vq 41).lo := by decide +kernel
theorem v2Pos041 : 0 < (gmul (point 2) (gmul (vBox 41) (vBox 41))).lo := by decide +kernel
theorem esT041 : Encl (esB true 41 (gdiv d041.im (twoV 41)) lamBox041) (CRALP.PoleGamma.EsP true 41) :=
  es_box true rs041 lam041 vqPos041 v2Pos041
theorem esF041 : Encl (esB false 41 (gdiv d041.im (twoV 41)) lamBox041) (CRALP.PoleGamma.EsP false 41) :=
  es_box false rs041 lam041 vqPos041 v2Pos041
theorem vqPos042 : 0 < (vq 42).lo := by decide +kernel
theorem v2Pos042 : 0 < (gmul (point 2) (gmul (vBox 42) (vBox 42))).lo := by decide +kernel
theorem esT042 : Encl (esB true 42 (gdiv d042.im (twoV 42)) lamBox042) (CRALP.PoleGamma.EsP true 42) :=
  es_box true rs042 lam042 vqPos042 v2Pos042
theorem esF042 : Encl (esB false 42 (gdiv d042.im (twoV 42)) lamBox042) (CRALP.PoleGamma.EsP false 42) :=
  es_box false rs042 lam042 vqPos042 v2Pos042
theorem vqPos043 : 0 < (vq 43).lo := by decide +kernel
theorem v2Pos043 : 0 < (gmul (point 2) (gmul (vBox 43) (vBox 43))).lo := by decide +kernel
theorem esT043 : Encl (esB true 43 (gdiv d043.im (twoV 43)) lamBox043) (CRALP.PoleGamma.EsP true 43) :=
  es_box true rs043 lam043 vqPos043 v2Pos043
theorem esF043 : Encl (esB false 43 (gdiv d043.im (twoV 43)) lamBox043) (CRALP.PoleGamma.EsP false 43) :=
  es_box false rs043 lam043 vqPos043 v2Pos043
theorem vqPos044 : 0 < (vq 44).lo := by decide +kernel
theorem v2Pos044 : 0 < (gmul (point 2) (gmul (vBox 44) (vBox 44))).lo := by decide +kernel
theorem esT044 : Encl (esB true 44 (gdiv d044.im (twoV 44)) lamBox044) (CRALP.PoleGamma.EsP true 44) :=
  es_box true rs044 lam044 vqPos044 v2Pos044
theorem esF044 : Encl (esB false 44 (gdiv d044.im (twoV 44)) lamBox044) (CRALP.PoleGamma.EsP false 44) :=
  es_box false rs044 lam044 vqPos044 v2Pos044
theorem vqPos045 : 0 < (vq 45).lo := by decide +kernel
theorem v2Pos045 : 0 < (gmul (point 2) (gmul (vBox 45) (vBox 45))).lo := by decide +kernel
theorem esT045 : Encl (esB true 45 (gdiv d045.im (twoV 45)) lamBox045) (CRALP.PoleGamma.EsP true 45) :=
  es_box true rs045 lam045 vqPos045 v2Pos045
theorem esF045 : Encl (esB false 45 (gdiv d045.im (twoV 45)) lamBox045) (CRALP.PoleGamma.EsP false 45) :=
  es_box false rs045 lam045 vqPos045 v2Pos045
theorem vqPos046 : 0 < (vq 46).lo := by decide +kernel
theorem v2Pos046 : 0 < (gmul (point 2) (gmul (vBox 46) (vBox 46))).lo := by decide +kernel
theorem esT046 : Encl (esB true 46 (gdiv d046.im (twoV 46)) lamBox046) (CRALP.PoleGamma.EsP true 46) :=
  es_box true rs046 lam046 vqPos046 v2Pos046
theorem esF046 : Encl (esB false 46 (gdiv d046.im (twoV 46)) lamBox046) (CRALP.PoleGamma.EsP false 46) :=
  es_box false rs046 lam046 vqPos046 v2Pos046
theorem vqPos047 : 0 < (vq 47).lo := by decide +kernel
theorem v2Pos047 : 0 < (gmul (point 2) (gmul (vBox 47) (vBox 47))).lo := by decide +kernel
theorem esT047 : Encl (esB true 47 (gdiv d047.im (twoV 47)) lamBox047) (CRALP.PoleGamma.EsP true 47) :=
  es_box true rs047 lam047 vqPos047 v2Pos047
theorem esF047 : Encl (esB false 47 (gdiv d047.im (twoV 47)) lamBox047) (CRALP.PoleGamma.EsP false 47) :=
  es_box false rs047 lam047 vqPos047 v2Pos047
theorem vqPos048 : 0 < (vq 48).lo := by decide +kernel
theorem v2Pos048 : 0 < (gmul (point 2) (gmul (vBox 48) (vBox 48))).lo := by decide +kernel
theorem esT048 : Encl (esB true 48 (gdiv d048.im (twoV 48)) lamBox048) (CRALP.PoleGamma.EsP true 48) :=
  es_box true rs048 lam048 vqPos048 v2Pos048
theorem esF048 : Encl (esB false 48 (gdiv d048.im (twoV 48)) lamBox048) (CRALP.PoleGamma.EsP false 48) :=
  es_box false rs048 lam048 vqPos048 v2Pos048
theorem vqPos049 : 0 < (vq 49).lo := by decide +kernel
theorem v2Pos049 : 0 < (gmul (point 2) (gmul (vBox 49) (vBox 49))).lo := by decide +kernel
theorem esT049 : Encl (esB true 49 (gdiv d049.im (twoV 49)) lamBox049) (CRALP.PoleGamma.EsP true 49) :=
  es_box true rs049 lam049 vqPos049 v2Pos049
theorem esF049 : Encl (esB false 49 (gdiv d049.im (twoV 49)) lamBox049) (CRALP.PoleGamma.EsP false 49) :=
  es_box false rs049 lam049 vqPos049 v2Pos049
theorem vqPos050 : 0 < (vq 50).lo := by decide +kernel
theorem v2Pos050 : 0 < (gmul (point 2) (gmul (vBox 50) (vBox 50))).lo := by decide +kernel
theorem esT050 : Encl (esB true 50 (gdiv d050.im (twoV 50)) lamBox050) (CRALP.PoleGamma.EsP true 50) :=
  es_box true rs050 lam050 vqPos050 v2Pos050
theorem esF050 : Encl (esB false 50 (gdiv d050.im (twoV 50)) lamBox050) (CRALP.PoleGamma.EsP false 50) :=
  es_box false rs050 lam050 vqPos050 v2Pos050
theorem vqPos051 : 0 < (vq 51).lo := by decide +kernel
theorem v2Pos051 : 0 < (gmul (point 2) (gmul (vBox 51) (vBox 51))).lo := by decide +kernel
theorem esT051 : Encl (esB true 51 (gdiv d051.im (twoV 51)) lamBox051) (CRALP.PoleGamma.EsP true 51) :=
  es_box true rs051 lam051 vqPos051 v2Pos051
theorem esF051 : Encl (esB false 51 (gdiv d051.im (twoV 51)) lamBox051) (CRALP.PoleGamma.EsP false 51) :=
  es_box false rs051 lam051 vqPos051 v2Pos051
theorem vqPos052 : 0 < (vq 52).lo := by decide +kernel
theorem v2Pos052 : 0 < (gmul (point 2) (gmul (vBox 52) (vBox 52))).lo := by decide +kernel
theorem esT052 : Encl (esB true 52 (gdiv d052.im (twoV 52)) lamBox052) (CRALP.PoleGamma.EsP true 52) :=
  es_box true rs052 lam052 vqPos052 v2Pos052
theorem esF052 : Encl (esB false 52 (gdiv d052.im (twoV 52)) lamBox052) (CRALP.PoleGamma.EsP false 52) :=
  es_box false rs052 lam052 vqPos052 v2Pos052
theorem vqPos053 : 0 < (vq 53).lo := by decide +kernel
theorem v2Pos053 : 0 < (gmul (point 2) (gmul (vBox 53) (vBox 53))).lo := by decide +kernel
theorem esT053 : Encl (esB true 53 (gdiv d053.im (twoV 53)) lamBox053) (CRALP.PoleGamma.EsP true 53) :=
  es_box true rs053 lam053 vqPos053 v2Pos053
theorem esF053 : Encl (esB false 53 (gdiv d053.im (twoV 53)) lamBox053) (CRALP.PoleGamma.EsP false 53) :=
  es_box false rs053 lam053 vqPos053 v2Pos053
theorem vqPos054 : 0 < (vq 54).lo := by decide +kernel
theorem v2Pos054 : 0 < (gmul (point 2) (gmul (vBox 54) (vBox 54))).lo := by decide +kernel
theorem esT054 : Encl (esB true 54 (gdiv d054.im (twoV 54)) lamBox054) (CRALP.PoleGamma.EsP true 54) :=
  es_box true rs054 lam054 vqPos054 v2Pos054
theorem esF054 : Encl (esB false 54 (gdiv d054.im (twoV 54)) lamBox054) (CRALP.PoleGamma.EsP false 54) :=
  es_box false rs054 lam054 vqPos054 v2Pos054
theorem vqPos055 : 0 < (vq 55).lo := by decide +kernel
theorem v2Pos055 : 0 < (gmul (point 2) (gmul (vBox 55) (vBox 55))).lo := by decide +kernel
theorem esT055 : Encl (esB true 55 (gdiv d055.im (twoV 55)) lamBox055) (CRALP.PoleGamma.EsP true 55) :=
  es_box true rs055 lam055 vqPos055 v2Pos055
theorem esF055 : Encl (esB false 55 (gdiv d055.im (twoV 55)) lamBox055) (CRALP.PoleGamma.EsP false 55) :=
  es_box false rs055 lam055 vqPos055 v2Pos055
theorem vqPos056 : 0 < (vq 56).lo := by decide +kernel
theorem v2Pos056 : 0 < (gmul (point 2) (gmul (vBox 56) (vBox 56))).lo := by decide +kernel
theorem esT056 : Encl (esB true 56 (gdiv d056.im (twoV 56)) lamBox056) (CRALP.PoleGamma.EsP true 56) :=
  es_box true rs056 lam056 vqPos056 v2Pos056
theorem esF056 : Encl (esB false 56 (gdiv d056.im (twoV 56)) lamBox056) (CRALP.PoleGamma.EsP false 56) :=
  es_box false rs056 lam056 vqPos056 v2Pos056
theorem vqPos057 : 0 < (vq 57).lo := by decide +kernel
theorem v2Pos057 : 0 < (gmul (point 2) (gmul (vBox 57) (vBox 57))).lo := by decide +kernel
theorem esT057 : Encl (esB true 57 (gdiv d057.im (twoV 57)) lamBox057) (CRALP.PoleGamma.EsP true 57) :=
  es_box true rs057 lam057 vqPos057 v2Pos057
theorem esF057 : Encl (esB false 57 (gdiv d057.im (twoV 57)) lamBox057) (CRALP.PoleGamma.EsP false 57) :=
  es_box false rs057 lam057 vqPos057 v2Pos057
theorem vqPos058 : 0 < (vq 58).lo := by decide +kernel
theorem v2Pos058 : 0 < (gmul (point 2) (gmul (vBox 58) (vBox 58))).lo := by decide +kernel
theorem esT058 : Encl (esB true 58 (gdiv d058.im (twoV 58)) lamBox058) (CRALP.PoleGamma.EsP true 58) :=
  es_box true rs058 lam058 vqPos058 v2Pos058
theorem esF058 : Encl (esB false 58 (gdiv d058.im (twoV 58)) lamBox058) (CRALP.PoleGamma.EsP false 58) :=
  es_box false rs058 lam058 vqPos058 v2Pos058
theorem vqPos059 : 0 < (vq 59).lo := by decide +kernel
theorem v2Pos059 : 0 < (gmul (point 2) (gmul (vBox 59) (vBox 59))).lo := by decide +kernel
theorem esT059 : Encl (esB true 59 (gdiv d059.im (twoV 59)) lamBox059) (CRALP.PoleGamma.EsP true 59) :=
  es_box true rs059 lam059 vqPos059 v2Pos059
theorem esF059 : Encl (esB false 59 (gdiv d059.im (twoV 59)) lamBox059) (CRALP.PoleGamma.EsP false 59) :=
  es_box false rs059 lam059 vqPos059 v2Pos059
theorem vqPos060 : 0 < (vq 60).lo := by decide +kernel
theorem v2Pos060 : 0 < (gmul (point 2) (gmul (vBox 60) (vBox 60))).lo := by decide +kernel
theorem esT060 : Encl (esB true 60 (gdiv d060.im (twoV 60)) lamBox060) (CRALP.PoleGamma.EsP true 60) :=
  es_box true rs060 lam060 vqPos060 v2Pos060
theorem esF060 : Encl (esB false 60 (gdiv d060.im (twoV 60)) lamBox060) (CRALP.PoleGamma.EsP false 60) :=
  es_box false rs060 lam060 vqPos060 v2Pos060
theorem vqPos061 : 0 < (vq 61).lo := by decide +kernel
theorem v2Pos061 : 0 < (gmul (point 2) (gmul (vBox 61) (vBox 61))).lo := by decide +kernel
theorem esT061 : Encl (esB true 61 (gdiv d061.im (twoV 61)) lamBox061) (CRALP.PoleGamma.EsP true 61) :=
  es_box true rs061 lam061 vqPos061 v2Pos061
theorem esF061 : Encl (esB false 61 (gdiv d061.im (twoV 61)) lamBox061) (CRALP.PoleGamma.EsP false 61) :=
  es_box false rs061 lam061 vqPos061 v2Pos061
theorem vqPos062 : 0 < (vq 62).lo := by decide +kernel
theorem v2Pos062 : 0 < (gmul (point 2) (gmul (vBox 62) (vBox 62))).lo := by decide +kernel
theorem esT062 : Encl (esB true 62 (gdiv d062.im (twoV 62)) lamBox062) (CRALP.PoleGamma.EsP true 62) :=
  es_box true rs062 lam062 vqPos062 v2Pos062
theorem esF062 : Encl (esB false 62 (gdiv d062.im (twoV 62)) lamBox062) (CRALP.PoleGamma.EsP false 62) :=
  es_box false rs062 lam062 vqPos062 v2Pos062
theorem vqPos063 : 0 < (vq 63).lo := by decide +kernel
theorem v2Pos063 : 0 < (gmul (point 2) (gmul (vBox 63) (vBox 63))).lo := by decide +kernel
theorem esT063 : Encl (esB true 63 (gdiv d063.im (twoV 63)) lamBox063) (CRALP.PoleGamma.EsP true 63) :=
  es_box true rs063 lam063 vqPos063 v2Pos063
theorem esF063 : Encl (esB false 63 (gdiv d063.im (twoV 63)) lamBox063) (CRALP.PoleGamma.EsP false 63) :=
  es_box false rs063 lam063 vqPos063 v2Pos063
theorem vqPos064 : 0 < (vq 64).lo := by decide +kernel
theorem v2Pos064 : 0 < (gmul (point 2) (gmul (vBox 64) (vBox 64))).lo := by decide +kernel
theorem esT064 : Encl (esB true 64 (gdiv d064.im (twoV 64)) lamBox064) (CRALP.PoleGamma.EsP true 64) :=
  es_box true rs064 lam064 vqPos064 v2Pos064
theorem esF064 : Encl (esB false 64 (gdiv d064.im (twoV 64)) lamBox064) (CRALP.PoleGamma.EsP false 64) :=
  es_box false rs064 lam064 vqPos064 v2Pos064
theorem vqPos065 : 0 < (vq 65).lo := by decide +kernel
theorem v2Pos065 : 0 < (gmul (point 2) (gmul (vBox 65) (vBox 65))).lo := by decide +kernel
theorem esT065 : Encl (esB true 65 (gdiv d065.im (twoV 65)) lamBox065) (CRALP.PoleGamma.EsP true 65) :=
  es_box true rs065 lam065 vqPos065 v2Pos065
theorem esF065 : Encl (esB false 65 (gdiv d065.im (twoV 65)) lamBox065) (CRALP.PoleGamma.EsP false 65) :=
  es_box false rs065 lam065 vqPos065 v2Pos065
theorem vqPos066 : 0 < (vq 66).lo := by decide +kernel
theorem v2Pos066 : 0 < (gmul (point 2) (gmul (vBox 66) (vBox 66))).lo := by decide +kernel
theorem esT066 : Encl (esB true 66 (gdiv d066.im (twoV 66)) lamBox066) (CRALP.PoleGamma.EsP true 66) :=
  es_box true rs066 lam066 vqPos066 v2Pos066
theorem esF066 : Encl (esB false 66 (gdiv d066.im (twoV 66)) lamBox066) (CRALP.PoleGamma.EsP false 66) :=
  es_box false rs066 lam066 vqPos066 v2Pos066
theorem vqPos067 : 0 < (vq 67).lo := by decide +kernel
theorem v2Pos067 : 0 < (gmul (point 2) (gmul (vBox 67) (vBox 67))).lo := by decide +kernel
theorem esT067 : Encl (esB true 67 (gdiv d067.im (twoV 67)) lamBox067) (CRALP.PoleGamma.EsP true 67) :=
  es_box true rs067 lam067 vqPos067 v2Pos067
theorem esF067 : Encl (esB false 67 (gdiv d067.im (twoV 67)) lamBox067) (CRALP.PoleGamma.EsP false 67) :=
  es_box false rs067 lam067 vqPos067 v2Pos067
theorem vqPos068 : 0 < (vq 68).lo := by decide +kernel
theorem v2Pos068 : 0 < (gmul (point 2) (gmul (vBox 68) (vBox 68))).lo := by decide +kernel
theorem esT068 : Encl (esB true 68 (gdiv d068.im (twoV 68)) lamBox068) (CRALP.PoleGamma.EsP true 68) :=
  es_box true rs068 lam068 vqPos068 v2Pos068
theorem esF068 : Encl (esB false 68 (gdiv d068.im (twoV 68)) lamBox068) (CRALP.PoleGamma.EsP false 68) :=
  es_box false rs068 lam068 vqPos068 v2Pos068
theorem vqPos069 : 0 < (vq 69).lo := by decide +kernel
theorem v2Pos069 : 0 < (gmul (point 2) (gmul (vBox 69) (vBox 69))).lo := by decide +kernel
theorem esT069 : Encl (esB true 69 (gdiv d069.im (twoV 69)) lamBox069) (CRALP.PoleGamma.EsP true 69) :=
  es_box true rs069 lam069 vqPos069 v2Pos069
theorem esF069 : Encl (esB false 69 (gdiv d069.im (twoV 69)) lamBox069) (CRALP.PoleGamma.EsP false 69) :=
  es_box false rs069 lam069 vqPos069 v2Pos069
theorem vqPos070 : 0 < (vq 70).lo := by decide +kernel
theorem v2Pos070 : 0 < (gmul (point 2) (gmul (vBox 70) (vBox 70))).lo := by decide +kernel
theorem esT070 : Encl (esB true 70 (gdiv d070.im (twoV 70)) lamBox070) (CRALP.PoleGamma.EsP true 70) :=
  es_box true rs070 lam070 vqPos070 v2Pos070
theorem esF070 : Encl (esB false 70 (gdiv d070.im (twoV 70)) lamBox070) (CRALP.PoleGamma.EsP false 70) :=
  es_box false rs070 lam070 vqPos070 v2Pos070
theorem vqPos071 : 0 < (vq 71).lo := by decide +kernel
theorem v2Pos071 : 0 < (gmul (point 2) (gmul (vBox 71) (vBox 71))).lo := by decide +kernel
theorem esT071 : Encl (esB true 71 (gdiv d071.im (twoV 71)) lamBox071) (CRALP.PoleGamma.EsP true 71) :=
  es_box true rs071 lam071 vqPos071 v2Pos071
theorem esF071 : Encl (esB false 71 (gdiv d071.im (twoV 71)) lamBox071) (CRALP.PoleGamma.EsP false 71) :=
  es_box false rs071 lam071 vqPos071 v2Pos071
theorem vqPos072 : 0 < (vq 72).lo := by decide +kernel
theorem v2Pos072 : 0 < (gmul (point 2) (gmul (vBox 72) (vBox 72))).lo := by decide +kernel
theorem esT072 : Encl (esB true 72 (gdiv d072.im (twoV 72)) lamBox072) (CRALP.PoleGamma.EsP true 72) :=
  es_box true rs072 lam072 vqPos072 v2Pos072
theorem esF072 : Encl (esB false 72 (gdiv d072.im (twoV 72)) lamBox072) (CRALP.PoleGamma.EsP false 72) :=
  es_box false rs072 lam072 vqPos072 v2Pos072
theorem vqPos073 : 0 < (vq 73).lo := by decide +kernel
theorem v2Pos073 : 0 < (gmul (point 2) (gmul (vBox 73) (vBox 73))).lo := by decide +kernel
theorem esT073 : Encl (esB true 73 (gdiv d073.im (twoV 73)) lamBox073) (CRALP.PoleGamma.EsP true 73) :=
  es_box true rs073 lam073 vqPos073 v2Pos073
theorem esF073 : Encl (esB false 73 (gdiv d073.im (twoV 73)) lamBox073) (CRALP.PoleGamma.EsP false 73) :=
  es_box false rs073 lam073 vqPos073 v2Pos073
theorem vqPos074 : 0 < (vq 74).lo := by decide +kernel
theorem v2Pos074 : 0 < (gmul (point 2) (gmul (vBox 74) (vBox 74))).lo := by decide +kernel
theorem esT074 : Encl (esB true 74 (gdiv d074.im (twoV 74)) lamBox074) (CRALP.PoleGamma.EsP true 74) :=
  es_box true rs074 lam074 vqPos074 v2Pos074
theorem esF074 : Encl (esB false 74 (gdiv d074.im (twoV 74)) lamBox074) (CRALP.PoleGamma.EsP false 74) :=
  es_box false rs074 lam074 vqPos074 v2Pos074
theorem vqPos075 : 0 < (vq 75).lo := by decide +kernel
theorem v2Pos075 : 0 < (gmul (point 2) (gmul (vBox 75) (vBox 75))).lo := by decide +kernel
theorem esT075 : Encl (esB true 75 (gdiv d075.im (twoV 75)) lamBox075) (CRALP.PoleGamma.EsP true 75) :=
  es_box true rs075 lam075 vqPos075 v2Pos075
theorem esF075 : Encl (esB false 75 (gdiv d075.im (twoV 75)) lamBox075) (CRALP.PoleGamma.EsP false 75) :=
  es_box false rs075 lam075 vqPos075 v2Pos075
theorem vqPos076 : 0 < (vq 76).lo := by decide +kernel
theorem v2Pos076 : 0 < (gmul (point 2) (gmul (vBox 76) (vBox 76))).lo := by decide +kernel
theorem esT076 : Encl (esB true 76 (gdiv d076.im (twoV 76)) lamBox076) (CRALP.PoleGamma.EsP true 76) :=
  es_box true rs076 lam076 vqPos076 v2Pos076
theorem esF076 : Encl (esB false 76 (gdiv d076.im (twoV 76)) lamBox076) (CRALP.PoleGamma.EsP false 76) :=
  es_box false rs076 lam076 vqPos076 v2Pos076
theorem vqPos077 : 0 < (vq 77).lo := by decide +kernel
theorem v2Pos077 : 0 < (gmul (point 2) (gmul (vBox 77) (vBox 77))).lo := by decide +kernel
theorem esT077 : Encl (esB true 77 (gdiv d077.im (twoV 77)) lamBox077) (CRALP.PoleGamma.EsP true 77) :=
  es_box true rs077 lam077 vqPos077 v2Pos077
theorem esF077 : Encl (esB false 77 (gdiv d077.im (twoV 77)) lamBox077) (CRALP.PoleGamma.EsP false 77) :=
  es_box false rs077 lam077 vqPos077 v2Pos077
theorem vqPos078 : 0 < (vq 78).lo := by decide +kernel
theorem v2Pos078 : 0 < (gmul (point 2) (gmul (vBox 78) (vBox 78))).lo := by decide +kernel
theorem esT078 : Encl (esB true 78 (gdiv d078.im (twoV 78)) lamBox078) (CRALP.PoleGamma.EsP true 78) :=
  es_box true rs078 lam078 vqPos078 v2Pos078
theorem esF078 : Encl (esB false 78 (gdiv d078.im (twoV 78)) lamBox078) (CRALP.PoleGamma.EsP false 78) :=
  es_box false rs078 lam078 vqPos078 v2Pos078
theorem vqPos079 : 0 < (vq 79).lo := by decide +kernel
theorem v2Pos079 : 0 < (gmul (point 2) (gmul (vBox 79) (vBox 79))).lo := by decide +kernel
theorem esT079 : Encl (esB true 79 (gdiv d079.im (twoV 79)) lamBox079) (CRALP.PoleGamma.EsP true 79) :=
  es_box true rs079 lam079 vqPos079 v2Pos079
theorem esF079 : Encl (esB false 79 (gdiv d079.im (twoV 79)) lamBox079) (CRALP.PoleGamma.EsP false 79) :=
  es_box false rs079 lam079 vqPos079 v2Pos079
theorem vqPos080 : 0 < (vq 80).lo := by decide +kernel
theorem v2Pos080 : 0 < (gmul (point 2) (gmul (vBox 80) (vBox 80))).lo := by decide +kernel
theorem esT080 : Encl (esB true 80 (gdiv d080.im (twoV 80)) lamBox080) (CRALP.PoleGamma.EsP true 80) :=
  es_box true rs080 lam080 vqPos080 v2Pos080
theorem esF080 : Encl (esB false 80 (gdiv d080.im (twoV 80)) lamBox080) (CRALP.PoleGamma.EsP false 80) :=
  es_box false rs080 lam080 vqPos080 v2Pos080
theorem vqPos081 : 0 < (vq 81).lo := by decide +kernel
theorem v2Pos081 : 0 < (gmul (point 2) (gmul (vBox 81) (vBox 81))).lo := by decide +kernel
theorem esT081 : Encl (esB true 81 (gdiv d081.im (twoV 81)) lamBox081) (CRALP.PoleGamma.EsP true 81) :=
  es_box true rs081 lam081 vqPos081 v2Pos081
theorem esF081 : Encl (esB false 81 (gdiv d081.im (twoV 81)) lamBox081) (CRALP.PoleGamma.EsP false 81) :=
  es_box false rs081 lam081 vqPos081 v2Pos081
theorem vqPos082 : 0 < (vq 82).lo := by decide +kernel
theorem v2Pos082 : 0 < (gmul (point 2) (gmul (vBox 82) (vBox 82))).lo := by decide +kernel
theorem esT082 : Encl (esB true 82 (gdiv d082.im (twoV 82)) lamBox082) (CRALP.PoleGamma.EsP true 82) :=
  es_box true rs082 lam082 vqPos082 v2Pos082
theorem esF082 : Encl (esB false 82 (gdiv d082.im (twoV 82)) lamBox082) (CRALP.PoleGamma.EsP false 82) :=
  es_box false rs082 lam082 vqPos082 v2Pos082
theorem vqPos083 : 0 < (vq 83).lo := by decide +kernel
theorem v2Pos083 : 0 < (gmul (point 2) (gmul (vBox 83) (vBox 83))).lo := by decide +kernel
theorem esT083 : Encl (esB true 83 (gdiv d083.im (twoV 83)) lamBox083) (CRALP.PoleGamma.EsP true 83) :=
  es_box true rs083 lam083 vqPos083 v2Pos083
theorem esF083 : Encl (esB false 83 (gdiv d083.im (twoV 83)) lamBox083) (CRALP.PoleGamma.EsP false 83) :=
  es_box false rs083 lam083 vqPos083 v2Pos083
theorem vqPos084 : 0 < (vq 84).lo := by decide +kernel
theorem v2Pos084 : 0 < (gmul (point 2) (gmul (vBox 84) (vBox 84))).lo := by decide +kernel
theorem esT084 : Encl (esB true 84 (gdiv d084.im (twoV 84)) lamBox084) (CRALP.PoleGamma.EsP true 84) :=
  es_box true rs084 lam084 vqPos084 v2Pos084
theorem esF084 : Encl (esB false 84 (gdiv d084.im (twoV 84)) lamBox084) (CRALP.PoleGamma.EsP false 84) :=
  es_box false rs084 lam084 vqPos084 v2Pos084
theorem vqPos085 : 0 < (vq 85).lo := by decide +kernel
theorem v2Pos085 : 0 < (gmul (point 2) (gmul (vBox 85) (vBox 85))).lo := by decide +kernel
theorem esT085 : Encl (esB true 85 (gdiv d085.im (twoV 85)) lamBox085) (CRALP.PoleGamma.EsP true 85) :=
  es_box true rs085 lam085 vqPos085 v2Pos085
theorem esF085 : Encl (esB false 85 (gdiv d085.im (twoV 85)) lamBox085) (CRALP.PoleGamma.EsP false 85) :=
  es_box false rs085 lam085 vqPos085 v2Pos085
theorem jtT : Encl (jtB true) (CRALP.PoleGamma.jtail true) := jt_encl true
theorem jtF : Encl (jtB false) (CRALP.PoleGamma.jtail false) := jt_encl false

end CRALP.PoleSeries

#print axioms CRALP.PoleSeries.encl_abs
#print axioms CRALP.PoleSeries.b0_le
#print axioms CRALP.PoleSeries.b1_le
#print axioms CRALP.PoleSeries.q4_bounds
#print axioms CRALP.PoleSeries.X_le
#print axioms CRALP.PoleSeries.bmB_encl
#print axioms CRALP.PoleSeries.dB_encl
#print axioms CRALP.PoleSeries.dB_pos
#print axioms CRALP.PoleSeries.ddB_encl
#print axioms CRALP.PoleSeries.ddB_pos
#print axioms CRALP.PoleSeries.q4B_encl
#print axioms CRALP.PoleSeries.xB_encl
#print axioms CRALP.PoleSeries.gpp_eq
#print axioms CRALP.PoleSeries.cg_le
#print axioms CRALP.PoleSeries.cgB_encl
#print axioms CRALP.PoleSeries.gs_encl
#print axioms CRALP.PoleSeries.ec_eq
#print axioms CRALP.PoleSeries.ce_le
#print axioms CRALP.PoleSeries.ceB_encl
#print axioms CRALP.PoleSeries.ecs_encl
#print axioms CRALP.PoleSeries.jt_encl
#print axioms CRALP.PoleSeries.vq_encl
#print axioms CRALP.PoleSeries.es_box
#print axioms CRALP.PoleSeries.esT001
#print axioms CRALP.PoleSeries.esF001
#print axioms CRALP.PoleSeries.esT002
#print axioms CRALP.PoleSeries.esF002
#print axioms CRALP.PoleSeries.esT003
#print axioms CRALP.PoleSeries.esF003
#print axioms CRALP.PoleSeries.esT004
#print axioms CRALP.PoleSeries.esF004
#print axioms CRALP.PoleSeries.esT005
#print axioms CRALP.PoleSeries.esF005
#print axioms CRALP.PoleSeries.esT006
#print axioms CRALP.PoleSeries.esF006
#print axioms CRALP.PoleSeries.esT007
#print axioms CRALP.PoleSeries.esF007
#print axioms CRALP.PoleSeries.esT008
#print axioms CRALP.PoleSeries.esF008
#print axioms CRALP.PoleSeries.esT009
#print axioms CRALP.PoleSeries.esF009
#print axioms CRALP.PoleSeries.esT010
#print axioms CRALP.PoleSeries.esF010
#print axioms CRALP.PoleSeries.esT011
#print axioms CRALP.PoleSeries.esF011
#print axioms CRALP.PoleSeries.esT012
#print axioms CRALP.PoleSeries.esF012
#print axioms CRALP.PoleSeries.esT013
#print axioms CRALP.PoleSeries.esF013
#print axioms CRALP.PoleSeries.esT014
#print axioms CRALP.PoleSeries.esF014
#print axioms CRALP.PoleSeries.esT015
#print axioms CRALP.PoleSeries.esF015
#print axioms CRALP.PoleSeries.esT016
#print axioms CRALP.PoleSeries.esF016
#print axioms CRALP.PoleSeries.esT017
#print axioms CRALP.PoleSeries.esF017
#print axioms CRALP.PoleSeries.esT018
#print axioms CRALP.PoleSeries.esF018
#print axioms CRALP.PoleSeries.esT019
#print axioms CRALP.PoleSeries.esF019
#print axioms CRALP.PoleSeries.esT020
#print axioms CRALP.PoleSeries.esF020
#print axioms CRALP.PoleSeries.esT021
#print axioms CRALP.PoleSeries.esF021
#print axioms CRALP.PoleSeries.esT022
#print axioms CRALP.PoleSeries.esF022
#print axioms CRALP.PoleSeries.esT023
#print axioms CRALP.PoleSeries.esF023
#print axioms CRALP.PoleSeries.esT024
#print axioms CRALP.PoleSeries.esF024
#print axioms CRALP.PoleSeries.esT025
#print axioms CRALP.PoleSeries.esF025
#print axioms CRALP.PoleSeries.esT026
#print axioms CRALP.PoleSeries.esF026
#print axioms CRALP.PoleSeries.esT027
#print axioms CRALP.PoleSeries.esF027
#print axioms CRALP.PoleSeries.esT028
#print axioms CRALP.PoleSeries.esF028
#print axioms CRALP.PoleSeries.esT029
#print axioms CRALP.PoleSeries.esF029
#print axioms CRALP.PoleSeries.esT030
#print axioms CRALP.PoleSeries.esF030
#print axioms CRALP.PoleSeries.esT031
#print axioms CRALP.PoleSeries.esF031
#print axioms CRALP.PoleSeries.esT032
#print axioms CRALP.PoleSeries.esF032
#print axioms CRALP.PoleSeries.esT033
#print axioms CRALP.PoleSeries.esF033
#print axioms CRALP.PoleSeries.esT034
#print axioms CRALP.PoleSeries.esF034
#print axioms CRALP.PoleSeries.esT035
#print axioms CRALP.PoleSeries.esF035
#print axioms CRALP.PoleSeries.esT036
#print axioms CRALP.PoleSeries.esF036
#print axioms CRALP.PoleSeries.esT037
#print axioms CRALP.PoleSeries.esF037
#print axioms CRALP.PoleSeries.esT038
#print axioms CRALP.PoleSeries.esF038
#print axioms CRALP.PoleSeries.esT039
#print axioms CRALP.PoleSeries.esF039
#print axioms CRALP.PoleSeries.esT040
#print axioms CRALP.PoleSeries.esF040
#print axioms CRALP.PoleSeries.esT041
#print axioms CRALP.PoleSeries.esF041
#print axioms CRALP.PoleSeries.esT042
#print axioms CRALP.PoleSeries.esF042
#print axioms CRALP.PoleSeries.esT043
#print axioms CRALP.PoleSeries.esF043
#print axioms CRALP.PoleSeries.esT044
#print axioms CRALP.PoleSeries.esF044
#print axioms CRALP.PoleSeries.esT045
#print axioms CRALP.PoleSeries.esF045
#print axioms CRALP.PoleSeries.esT046
#print axioms CRALP.PoleSeries.esF046
#print axioms CRALP.PoleSeries.esT047
#print axioms CRALP.PoleSeries.esF047
#print axioms CRALP.PoleSeries.esT048
#print axioms CRALP.PoleSeries.esF048
#print axioms CRALP.PoleSeries.esT049
#print axioms CRALP.PoleSeries.esF049
#print axioms CRALP.PoleSeries.esT050
#print axioms CRALP.PoleSeries.esF050
#print axioms CRALP.PoleSeries.esT051
#print axioms CRALP.PoleSeries.esF051
#print axioms CRALP.PoleSeries.esT052
#print axioms CRALP.PoleSeries.esF052
#print axioms CRALP.PoleSeries.esT053
#print axioms CRALP.PoleSeries.esF053
#print axioms CRALP.PoleSeries.esT054
#print axioms CRALP.PoleSeries.esF054
#print axioms CRALP.PoleSeries.esT055
#print axioms CRALP.PoleSeries.esF055
#print axioms CRALP.PoleSeries.esT056
#print axioms CRALP.PoleSeries.esF056
#print axioms CRALP.PoleSeries.esT057
#print axioms CRALP.PoleSeries.esF057
#print axioms CRALP.PoleSeries.esT058
#print axioms CRALP.PoleSeries.esF058
#print axioms CRALP.PoleSeries.esT059
#print axioms CRALP.PoleSeries.esF059
#print axioms CRALP.PoleSeries.esT060
#print axioms CRALP.PoleSeries.esF060
#print axioms CRALP.PoleSeries.esT061
#print axioms CRALP.PoleSeries.esF061
#print axioms CRALP.PoleSeries.esT062
#print axioms CRALP.PoleSeries.esF062
#print axioms CRALP.PoleSeries.esT063
#print axioms CRALP.PoleSeries.esF063
#print axioms CRALP.PoleSeries.esT064
#print axioms CRALP.PoleSeries.esF064
#print axioms CRALP.PoleSeries.esT065
#print axioms CRALP.PoleSeries.esF065
#print axioms CRALP.PoleSeries.esT066
#print axioms CRALP.PoleSeries.esF066
#print axioms CRALP.PoleSeries.esT067
#print axioms CRALP.PoleSeries.esF067
#print axioms CRALP.PoleSeries.esT068
#print axioms CRALP.PoleSeries.esF068
#print axioms CRALP.PoleSeries.esT069
#print axioms CRALP.PoleSeries.esF069
#print axioms CRALP.PoleSeries.esT070
#print axioms CRALP.PoleSeries.esF070
#print axioms CRALP.PoleSeries.esT071
#print axioms CRALP.PoleSeries.esF071
#print axioms CRALP.PoleSeries.esT072
#print axioms CRALP.PoleSeries.esF072
#print axioms CRALP.PoleSeries.esT073
#print axioms CRALP.PoleSeries.esF073
#print axioms CRALP.PoleSeries.esT074
#print axioms CRALP.PoleSeries.esF074
#print axioms CRALP.PoleSeries.esT075
#print axioms CRALP.PoleSeries.esF075
#print axioms CRALP.PoleSeries.esT076
#print axioms CRALP.PoleSeries.esF076
#print axioms CRALP.PoleSeries.esT077
#print axioms CRALP.PoleSeries.esF077
#print axioms CRALP.PoleSeries.esT078
#print axioms CRALP.PoleSeries.esF078
#print axioms CRALP.PoleSeries.esT079
#print axioms CRALP.PoleSeries.esF079
#print axioms CRALP.PoleSeries.esT080
#print axioms CRALP.PoleSeries.esF080
#print axioms CRALP.PoleSeries.esT081
#print axioms CRALP.PoleSeries.esF081
#print axioms CRALP.PoleSeries.esT082
#print axioms CRALP.PoleSeries.esF082
#print axioms CRALP.PoleSeries.esT083
#print axioms CRALP.PoleSeries.esF083
#print axioms CRALP.PoleSeries.esT084
#print axioms CRALP.PoleSeries.esF084
#print axioms CRALP.PoleSeries.esT085
#print axioms CRALP.PoleSeries.esF085
#print axioms CRALP.PoleSeries.jtT
#print axioms CRALP.PoleSeries.jtF
