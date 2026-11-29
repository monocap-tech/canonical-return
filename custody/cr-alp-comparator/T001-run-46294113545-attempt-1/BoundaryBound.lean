import Mathlib
import GammaSine

/-! Upper bound for the boundary series of the Gamma term on pole-null one-parity sine
combinations with all frequencies j >= 86 (the CR-ALP-066/068 penalty). -/

namespace CRALP.Boundary

open MeasureTheory Real Filter Topology Finset CRALP.Assembly CRALP.Coefficients CRALP.GammaSine
open scoped Real Topology BigOperators

/-! ## Two primitives -/

noncomputable def A (u : ℝ) : ℝ := arctan (√2 * u + 1) + arctan (√2 * u - 1)

noncomputable def Lg (u : ℝ) : ℝ := log (u ^ 2 + √2 * u + 1) - log (u ^ 2 - √2 * u + 1)

noncomputable def Phi0 (u : ℝ) : ℝ := A u / (2 * √2) + Lg u / (4 * √2)

noncomputable def Phi1 (u : ℝ) : ℝ := A u / (2 * √2) - Lg u / (4 * √2)

lemma s2sq : √2 ^ 2 = (2:ℝ) := sq_sqrt (by norm_num)
lemma s2pos : (0:ℝ) < √2 := sqrt_pos.mpr (by norm_num)

lemma qp_pos (u : ℝ) : 0 < u ^ 2 + √2 * u + 1 := by
  nlinarith [sq_nonneg (u + √2 / 2), s2sq]

lemma qm_pos (u : ℝ) : 0 < u ^ 2 - √2 * u + 1 := by
  nlinarith [sq_nonneg (u - √2 / 2), s2sq]

lemma quartic (u : ℝ) : (u ^ 2 + √2 * u + 1) * (u ^ 2 - √2 * u + 1) = 1 + u ^ 4 := by
  linear_combination (-(u ^ 2)) * s2sq

lemma A_deriv (u : ℝ) : HasDerivAt A (√2 * (u ^ 2 + 1) / (1 + u ^ 4)) u := by
  have h1 : HasDerivAt (fun u => √2 * u + 1) (√2) u := by
    simpa using ((hasDerivAt_id u).const_mul √2).add_const 1
  have h2 : HasDerivAt (fun u => √2 * u - 1) (√2) u := by
    simpa using ((hasDerivAt_id u).const_mul √2).sub_const 1
  have h := h1.arctan.add h2.arctan
  have e1 : 1 + (√2 * u + 1) ^ 2 = 2 * (u ^ 2 + √2 * u + 1) := by
    linear_combination (u ^ 2) * s2sq
  have e2 : 1 + (√2 * u - 1) ^ 2 = 2 * (u ^ 2 - √2 * u + 1) := by
    linear_combination (u ^ 2) * s2sq
  have e : √2 * (u ^ 2 + 1) / (1 + u ^ 4)
      = 1 / (1 + (√2 * u + 1) ^ 2) * √2 + 1 / (1 + (√2 * u - 1) ^ 2) * √2 := by
    have key : ∀ P Q : ℝ, P ≠ 0 → Q ≠ 0 →
        √2 * ((P + Q) / 2) / (P * Q) = 1 / (2 * P) * √2 + 1 / (2 * Q) * √2 := by
      intro P Q hP hQ
      field_simp
      try ring
    rw [e1, e2, ← quartic u, show u ^ 2 + 1
      = ((u ^ 2 + √2 * u + 1) + (u ^ 2 - √2 * u + 1)) / 2 by ring]
    exact key _ _ (qp_pos u).ne' (qm_pos u).ne'
  rw [e]
  exact h

lemma Lg_deriv (u : ℝ) : HasDerivAt Lg (2 * √2 * (1 - u ^ 2) / (1 + u ^ 4)) u := by
  have h1 : HasDerivAt (fun u => u ^ 2 + √2 * u + 1) (2 * u + √2) u := by
    simpa using ((hasDerivAt_pow 2 u).add ((hasDerivAt_id u).const_mul √2)).add_const 1
  have h2 : HasDerivAt (fun u => u ^ 2 - √2 * u + 1) (2 * u - √2) u := by
    simpa using ((hasDerivAt_pow 2 u).sub ((hasDerivAt_id u).const_mul √2)).add_const 1
  have h := (h1.log (qp_pos u).ne').sub (h2.log (qm_pos u).ne')
  have e : 2 * √2 * (1 - u ^ 2) / (1 + u ^ 4)
      = (2 * u + √2) / (u ^ 2 + √2 * u + 1) - (2 * u - √2) / (u ^ 2 - √2 * u + 1) := by
    have hn : (2 * u + √2) * (u ^ 2 - √2 * u + 1) - (u ^ 2 + √2 * u + 1) * (2 * u - √2)
        = 2 * √2 * (1 - u ^ 2) := by ring
    rw [div_sub_div _ _ (qp_pos u).ne' (qm_pos u).ne', hn, quartic u]
  rw [e]
  exact h

lemma quart_pos (u : ℝ) : (0:ℝ) < 1 + u ^ 4 := by positivity

lemma Phi0_deriv (u : ℝ) : HasDerivAt Phi0 (1 / (1 + u ^ 4)) u := by
  have h := ((A_deriv u).div_const (2 * √2)).add ((Lg_deriv u).div_const (4 * √2))
  have e : (1:ℝ) / (1 + u ^ 4)
      = √2 * (u ^ 2 + 1) / (1 + u ^ 4) / (2 * √2)
        + 2 * √2 * (1 - u ^ 2) / (1 + u ^ 4) / (4 * √2) := by
    have := s2pos.ne'
    have := (quart_pos u).ne'
    field_simp
    ring
  rw [e]
  exact h

lemma Phi1_deriv (u : ℝ) : HasDerivAt Phi1 (u ^ 2 / (1 + u ^ 4)) u := by
  have h := ((A_deriv u).div_const (2 * √2)).sub ((Lg_deriv u).div_const (4 * √2))
  have e : u ^ 2 / (1 + u ^ 4)
      = √2 * (u ^ 2 + 1) / (1 + u ^ 4) / (2 * √2)
        - 2 * √2 * (1 - u ^ 2) / (1 + u ^ 4) / (4 * √2) := by
    have := s2pos.ne'
    have := (quart_pos u).ne'
    field_simp
    ring
  rw [e]
  exact h

lemma Phi_zero : Phi0 0 = 0 ∧ Phi1 0 = 0 := by
  have hA : A 0 = 0 := by
    unfold A
    rw [mul_zero, zero_add, zero_sub, arctan_neg, add_neg_cancel]
  have hL : Lg 0 = 0 := by simp [Lg]
  simp [Phi0, Phi1, hA, hL]

lemma A_lim : Tendsto A atTop (𝓝 π) := by
  have a1 : Tendsto (fun u : ℝ => √2 * u + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop s2pos)
  have a2 : Tendsto (fun u : ℝ => √2 * u - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-1 : ℝ) (tendsto_id.const_mul_atTop s2pos)
  have t : Tendsto arctan atTop (𝓝 (π / 2)) :=
    tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have h := (t.comp a1).add (t.comp a2)
  rwa [add_halves] at h

lemma Lg_lim : Tendsto Lg atTop (𝓝 0) := by
  have i : Tendsto (fun u : ℝ => u⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have p : Tendsto (fun u : ℝ => 1 + √2 * u⁻¹ + u⁻¹ ^ 2) atTop (𝓝 1) := by
    simpa using ((i.const_mul √2).const_add 1).add (i.pow 2)
  have m : Tendsto (fun u : ℝ => 1 - √2 * u⁻¹ + u⁻¹ ^ 2) atTop (𝓝 1) := by
    simpa using ((i.const_mul √2).const_sub 1).add (i.pow 2)
  have h := (p.log one_ne_zero).sub (m.log one_ne_zero)
  rw [log_one, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  have e1 : 1 + √2 * u⁻¹ + u⁻¹ ^ 2 = (u ^ 2 + √2 * u + 1) / u ^ 2 := by
    field_simp
  have e2 : 1 - √2 * u⁻¹ + u⁻¹ ^ 2 = (u ^ 2 - √2 * u + 1) / u ^ 2 := by
    field_simp
  unfold Lg
  rw [e1, e2, log_div (qp_pos u).ne' (by positivity), log_div (qm_pos u).ne' (by positivity)]
  ring

lemma Phi_lim : Tendsto Phi0 atTop (𝓝 (π / (2 * √2))) ∧
    Tendsto Phi1 atTop (𝓝 (π / (2 * √2))) := by
  constructor
  · have h := (A_lim.div_const (2 * √2)).add (Lg_lim.div_const (4 * √2))
    rw [zero_div, add_zero] at h
    exact h
  · have h := (A_lim.div_const (2 * √2)).sub (Lg_lim.div_const (4 * √2))
    rw [zero_div, sub_zero] at h
    exact h

lemma mono_of_deriv {F D : ℝ → ℝ} (h : ∀ u, HasDerivAt F (D u) u) (h0 : ∀ u, 0 ≤ D u) :
    Monotone F :=
  monotone_of_deriv_nonneg (fun u => (h u).differentiableAt) (fun u => by
    rw [(h u).deriv]; exact h0 u)

lemma Phi_range (u : ℝ) (hu : 0 ≤ u) :
    (0 ≤ Phi0 u ∧ Phi0 u ≤ π / (2 * √2)) ∧ (0 ≤ Phi1 u ∧ Phi1 u ≤ π / (2 * √2)) := by
  have m0 : Monotone Phi0 := mono_of_deriv Phi0_deriv (fun u => (div_pos one_pos (quart_pos u)).le)
  have m1 : Monotone Phi1 :=
    mono_of_deriv Phi1_deriv (fun u => div_nonneg (sq_nonneg _) (quart_pos u).le)
  refine ⟨⟨?_, m0.ge_of_tendsto Phi_lim.1 u⟩, ⟨?_, m1.ge_of_tendsto Phi_lim.2 u⟩⟩
  · rw [← Phi_zero.1]; exact m0 hu
  · rw [← Phi_zero.2]; exact m1 hu

lemma cont_Phi : Continuous Phi0 ∧ Continuous Phi1 :=
  ⟨continuous_iff_continuousAt.mpr fun u => (Phi0_deriv u).continuousAt,
    continuous_iff_continuousAt.mpr fun u => (Phi1_deriv u).continuousAt⟩

/-! ## Rectangles under a primitive -/

lemma step_le {P D : ℝ → ℝ} {p r k : ℝ} (hpr : p ≤ r) (hc : ContinuousOn P (Set.Icc p r))
    (hd : ∀ y ∈ Set.Ioo p r, HasDerivAt P (D y) y) (hk : ∀ y ∈ Set.Ioo p r, k ≤ D y) :
    k * (r - p) ≤ P r - P p := by
  refine (convex_Icc p r).mul_sub_le_image_sub_of_le_deriv hc ?_ ?_ p
    (Set.left_mem_Icc.mpr hpr) r (Set.right_mem_Icc.mpr hpr) hpr
  · rw [interior_Icc]
    exact fun y hy => (hd y hy).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro y hy
    rw [(hd y hy).deriv]
    exact hk y hy

/-- A quasi-concave summand on an arithmetic progression: integral plus one maximal rectangle. -/
lemma sum_unimodal {φ P : ℝ → ℝ} {L M x0 h : ℝ} (hx0 : 0 < x0) (hh : 0 < h)
    (hc : Continuous P) (hd : ∀ y, 0 < y → HasDerivAt P (φ y) y) (hP0 : 0 ≤ P x0)
    (hPL : ∀ y, 0 ≤ y → P y ≤ L) (hM : ∀ y, 0 ≤ y → φ y ≤ M) (hM0 : 0 ≤ M)
    (hq : ∀ p y r, 0 < p → p ≤ y → y ≤ r → min (φ p) (φ r) ≤ φ y) (N : ℕ) :
    ∑ n ∈ range N, φ (x0 + n * h) * h ≤ L + h * M := by
  have L0 : 0 ≤ L := le_trans hP0 (hPL x0 hx0.le)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using add_nonneg L0 (mul_nonneg hh.le hM0)
  set x : ℕ → ℝ := fun n => x0 + n * h with hx
  have xpos : ∀ n, 0 < x n := fun n => by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hh.le
    simp only [hx]; linarith
  have xmono : ∀ m n, m ≤ n → x m ≤ x n := fun m n hmn => by
    have : (m:ℝ) ≤ n := by exact_mod_cast hmn
    have := mul_le_mul_of_nonneg_right this hh.le
    simp only [hx]; linarith
  have xs : ∀ n, x (n + 1) - x n = h := fun n => by simp only [hx]; push_cast; ring
  obtain ⟨k, hk, hmax⟩ := exists_max_image (range N) (fun n => φ (x n))
    ⟨0, mem_range.mpr hN⟩
  rw [mem_range] at hk
  have rect : ∀ m, ∀ κ : ℝ, (∀ y ∈ Set.Ioo (x m) (x (m+1)), κ ≤ φ y) →
      κ * h ≤ P (x (m+1)) - P (x m) := by
    intro m κ hκ
    have := step_le (P := P) (D := φ) (xmono m (m+1) (by omega)) hc.continuousOn
      (fun y hy => hd y (lt_trans (xpos m) hy.1)) hκ
    rwa [xs] at this
  have left : ∑ n ∈ range k, φ (x n) * h ≤ P (x k) - P (x 0) := by
    rw [← sum_range_sub (fun n => P (x n))]
    refine sum_le_sum fun n hn => ?_
    rw [mem_range] at hn
    refine rect n _ fun y hy => ?_
    have h1 := hq (x n) y (x k) (xpos n) hy.1.le (le_trans hy.2.le (xmono _ _ (by omega)))
    have h2 := hmax n (mem_range.mpr (by omega))
    rwa [min_eq_left h2] at h1
  have right : ∑ n ∈ Ico (k+1) N, φ (x n) * h ≤ P (x (N-1)) - P (x k) := by
    rw [sum_Ico_eq_sum_range]
    have e : P (x (N-1)) - P (x k)
        = ∑ i ∈ range (N - (k+1)), (P (x (k + (i+1))) - P (x (k + i))) := by
      rw [sum_range_sub (fun i => P (x (k + i)))]
      rw [show k + (N - (k+1)) = N - 1 by omega, add_zero]
    rw [e]
    refine sum_le_sum fun i hi => ?_
    rw [mem_range] at hi
    rw [show k + 1 + i = (k + i) + 1 by omega, show k + (i+1) = (k+i) + 1 by omega]
    refine rect (k+i) _ fun y hy => ?_
    have h1 := hq (x k) y (x (k+i+1)) (xpos k) (le_trans (xmono _ _ (by omega)) hy.1.le) hy.2.le
    have h2 := hmax (k+i+1) (mem_range.mpr (by omega))
    rwa [min_eq_right h2] at h1
  have split : ∑ n ∈ range N, φ (x n) * h
      = ∑ n ∈ range k, φ (x n) * h + φ (x k) * h + ∑ n ∈ Ico (k+1) N, φ (x n) * h := by
    rw [← sum_range_succ, sum_range_add_sum_Ico _ (by omega : k+1 ≤ N)]
  have mid : φ (x k) * h ≤ h * M := by
    rw [mul_comm h]
    exact mul_le_mul_of_nonneg_right (hM _ (xpos k).le) hh.le
  have p0 : 0 ≤ P (x 0) := by simpa [hx] using hP0
  have pN := hPL (x (N-1)) (xpos _).le
  show ∑ n ∈ range N, φ (x n) * h ≤ L + h * M
  rw [split]
  linarith

/-! ## The lattice sum over modes -/

noncomputable def phiB (β y : ℝ) : ℝ := √y / (β ^ 2 + y ^ 2)

lemma phiB_quasi {β : ℝ} (hβ : 0 < β) (p y r : ℝ) (hp : 0 < p) (hpy : p ≤ y) (hyr : y ≤ r) :
    min (phiB β p) (phiB β r) ≤ phiB β y := by
  have key : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      (s * t * (s ^ 2 + s * t + t ^ 2) ≤ β ^ 2 → s / (β ^ 2 + s ^ 4) ≤ t / (β ^ 2 + t ^ 4)) ∧
      (β ^ 2 ≤ s * t * (s ^ 2 + s * t + t ^ 2) → t / (β ^ 2 + t ^ 4) ≤ s / (β ^ 2 + s ^ 4)) := by
    intro s t _ hst
    have D : ∀ w : ℝ, 0 < β ^ 2 + w ^ 4 := fun w => by positivity
    have e : t * (β ^ 2 + s ^ 4) - s * (β ^ 2 + t ^ 4)
        = (t - s) * (β ^ 2 - s * t * (s ^ 2 + s * t + t ^ 2)) := by ring
    constructor
    · intro h
      rw [div_le_div_iff₀ (D s) (D t)]
      have := mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr h)
      linarith
    · intro h
      rw [div_le_div_iff₀ (D t) (D s)]
      have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hst) (sub_nonpos.mpr h)
      linarith
  have conv : ∀ w, 0 ≤ w → phiB β w = √w / (β ^ 2 + √w ^ 4) := by
    intro w hw
    unfold phiB
    rw [show √w ^ 4 = (√w ^ 2) ^ 2 by ring, sq_sqrt hw]
  have hy : 0 < y := lt_of_lt_of_le hp hpy
  have hr : 0 < r := lt_of_lt_of_le hy hyr
  rw [conv p hp.le, conv y hy.le, conv r hr.le]
  have sp := sqrt_nonneg p
  have sy := sqrt_nonneg y
  have spy := sqrt_le_sqrt hpy
  have syr := sqrt_le_sqrt hyr
  rcases le_total (√p * √y * (√p ^ 2 + √p * √y + √y ^ 2)) (β ^ 2) with h | h
  · exact le_trans (min_le_left _ _) ((key _ _ sp spy).1 h)
  · have mono : √p * √y * (√p ^ 2 + √p * √y + √y ^ 2)
        ≤ √y * √r * (√y ^ 2 + √y * √r + √r ^ 2) := by
      have a : √p * √y ≤ √y * √r := mul_le_mul spy syr sy sy
      refine mul_le_mul a ?_ (by positivity) (by positivity)
      have b := pow_le_pow_left₀ sp spy 2
      have c := pow_le_pow_left₀ sy syr 2
      linarith
    exact le_trans (min_le_right _ _) ((key _ _ sy syr).2 (le_trans h mono))

lemma phiB_max {β y : ℝ} (hβ : 0 < β) (hy : 0 ≤ y) : phiB β y ≤ 1 / (β * √β) := by
  unfold phiB
  rw [div_le_div_iff₀ (by positivity) (mul_pos hβ (sqrt_pos.mpr hβ)), one_mul]
  have s := sq_sqrt hy
  have r := sq_sqrt hβ.le
  have s0 := sqrt_nonneg y
  have r0 := sqrt_nonneg β
  have key : √y * √β ^ 3 ≤ √β ^ 4 + √y ^ 4 := by
    nlinarith [sq_nonneg (√y - √β), sq_nonneg (√y ^ 2 - √β ^ 2), mul_nonneg s0 r0,
      sq_nonneg (√β ^ 2 - √y * √β)]
  have e1 : √β ^ 3 = β * √β := by rw [pow_succ, r]
  have e2 : √β ^ 4 = β ^ 2 := by rw [show √β ^ 4 = (√β ^ 2) ^ 2 by ring, r]
  have e3 : √y ^ 4 = y ^ 2 := by rw [show √y ^ 4 = (√y ^ 2) ^ 2 by ring, s]
  rwa [e1, e2, e3] at key

noncomputable def PB (β y : ℝ) : ℝ := 2 / √β * Phi1 √(y / β)

lemma PB_deriv {β y : ℝ} (hβ : 0 < β) (hy : 0 < y) : HasDerivAt (PB β) (phiB β y) y := by
  have hyb : 0 < y / β := div_pos hy hβ
  have h1 : HasDerivAt (fun y => √(y / β)) (1 / β / (2 * √(y / β))) y :=
    ((hasDerivAt_id y).div_const β).sqrt hyb.ne'
  have h := ((Phi1_deriv _).comp y h1).const_mul (2 / √β)
  have e : phiB β y = 2 / √β * (√(y / β) ^ 2 / (1 + √(y / β) ^ 4)
      * (1 / β / (2 * √(y / β)))) := by
    have s4 : √(y / β) ^ 4 = (y / β) ^ 2 := by
      rw [show √(y / β) ^ 4 = (√(y / β) ^ 2) ^ 2 by ring, sq_sqrt hyb.le]
    have sy : √(y / β) = √y / √β := sqrt_div hy.le β
    rw [s4, sq_sqrt hyb.le, sy]
    unfold phiB
    have a := (sqrt_pos.mpr hβ).ne'
    have b := (sqrt_pos.mpr hy).ne'
    have c := hβ.ne'
    have d : β ^ 2 + y ^ 2 ≠ 0 := by positivity
    have ss : √y * √y = y := mul_self_sqrt hy.le
    field_simp
    linear_combination (norm := ring_nf) (β ^ 2 + y ^ 2) * ss
    simp only [sq_sqrt hβ.le, sq_sqrt hy.le]
    ring
  rw [e]
  exact h

lemma sum_phiB {β x0 h : ℝ} (hβ : 0 < β) (hx0 : 0 < x0) (hh : 0 < h) (N : ℕ) :
    ∑ n ∈ range N, phiB β (x0 + n * h) ≤ π / (√2 * √β * h) + 1 / (β * √β) := by
  have sb : 0 < √β := sqrt_pos.mpr hβ
  have c : Continuous (PB β) := by
    unfold PB
    exact continuous_const.mul (cont_Phi.2.comp (by fun_prop))
  have key := sum_unimodal (φ := phiB β) (P := PB β) (L := 2 / √β * (π / (2 * √2)))
    (M := 1 / (β * √β)) hx0 hh c (fun y hy => PB_deriv hβ hy)
    (mul_nonneg (div_nonneg two_pos.le sb.le) (Phi_range _ (sqrt_nonneg _)).2.1)
    (fun y _ => mul_le_mul_of_nonneg_left (Phi_range _ (sqrt_nonneg _)).2.2
      (div_nonneg two_pos.le sb.le))
    (fun y hy => phiB_max hβ hy) (div_nonneg one_pos.le (mul_pos hβ sb).le)
    (phiB_quasi hβ) N
  rw [← sum_mul] at key
  have e : 2 / √β * (π / (2 * √2)) + h * (1 / (β * √β))
      = (π / (√2 * √β * h) + 1 / (β * √β)) * h := by
    have := s2pos.ne'
    have := sb.ne'
    have := hh.ne'
    have := hβ.ne'
    field_simp
  rw [e] at key
  exact le_of_mul_le_mul_right key hh

/-- Small frequencies: first term plus the integral of y^(-3/2). -/
lemma sum_cube {x0 h : ℝ} (hx0 : 0 < x0) (hh : 0 < h) (N : ℕ) :
    ∑ n ∈ range N, 1 / ((x0 + n * h) * √(x0 + n * h)) ≤ 1 / (x0 * √x0) + 2 / (h * √x0) := by
  set x : ℕ → ℝ := fun n => x0 + n * h with hx
  have xpos : ∀ n, 0 < x n := fun n => by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hh.le
    simp only [hx]; linarith
  have xs : ∀ n, x (n + 1) - x n = h := fun n => by simp only [hx]; push_cast; ring
  have x00 : x 0 = x0 := by simp [hx]
  set P : ℝ → ℝ := fun y => -2 / √y with hP
  have step : ∀ n, 1 / (x (n+1) * √(x (n+1))) * h ≤ P (x (n+1)) - P (x n) := by
    intro n
    have hle : x n ≤ x (n+1) := by linarith [xs n]
    have pos : ∀ y ∈ Set.Icc (x n) (x (n+1)), 0 < y := fun y hy => lt_of_lt_of_le (xpos n) hy.1
    have dP : ∀ y, 0 < y → HasDerivAt P (1 / (y * √y)) y := by
      intro y hy
      have sy := (sqrt_pos.mpr hy).ne'
      have h1 := ((hasDerivAt_id y).sqrt hy.ne').inv sy
      have h2 := h1.const_mul (-2)
      have e : 1 / (y * √y) = -2 * (-(1 / (2 * √y)) / √y ^ 2) := by
        rw [sq_sqrt hy.le]
        have := hy.ne'
        field_simp
      simp only [id] at h2
      rw [e]
      exact h2
    have := step_le (P := P) (D := fun y => 1 / (y * √y)) (k := 1 / (x (n+1) * √(x (n+1)))) hle
      (fun y hy => (dP y (pos y hy)).continuousAt.continuousWithinAt)
      (fun y hy => dP y (pos y (Set.Ioo_subset_Icc_self hy)))
      (fun y hy => by
        have y0 := pos y (Set.Ioo_subset_Icc_self hy)
        exact one_div_le_one_div_of_le (mul_pos y0 (sqrt_pos.mpr y0))
          (mul_le_mul hy.2.le (sqrt_le_sqrt hy.2.le) (sqrt_nonneg _) (xpos _).le))
    rwa [xs] at this
  rcases N with _ | N
  · simp only [range_zero, sum_empty]
    positivity
  rw [sum_range_succ']
  have x00' : x0 + ((0:ℕ):ℝ) * h = x0 := by simp
  rw [x00', add_comm]
  refine add_le_add le_rfl ?_
  have tel : ∑ n ∈ range N, 1 / (x (n+1) * √(x (n+1))) * h ≤ P (x N) - P (x 0) := by
    rw [← sum_range_sub (fun n => P (x n))]
    exact sum_le_sum fun n _ => step n
  rw [← sum_mul] at tel
  have top : P (x N) - P (x 0) ≤ 2 / √x0 := by
    have : P (x N) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (sqrt_nonneg _)
    have e : P (x 0) = -(2 / √x0) := by simp only [hP, x00, neg_div]
    linarith
  have e : 2 / (h * √x0) = (2 / √x0) / h := by rw [div_div, mul_comm]
  rw [e, le_div_iff₀ hh]
  exact le_trans tel top

lemma v_ge {j : ℕ} (hj : 86 ≤ j) : 120 ≤ v j := by
  unfold v a
  rw [le_div_iff₀ (by norm_num)]
  have h1 : (86:ℝ) ≤ j := by exact_mod_cast hj
  have h2 := pi_gt_d2
  nlinarith [mul_le_mul h2.le h1 (by norm_num) pi_pos.le]

lemma v_step (j0 n : ℕ) : v (j0 + 2 * n) = v j0 + n * (π / a) := by
  have := a_pos.ne'
  unfold v
  push_cast
  field_simp
  try ring

lemma spacing : (285:ℝ) / 100 ≤ π / a := by
  unfold a
  rw [le_div_iff₀ (by norm_num)]
  have := pi_gt_d2
  linarith

/-- A sum over same-parity modes is at most the sum over the whole progression. -/
lemma sum_to_progression {J : Finset ℕ} {p : ℕ} (hp : p < 2) (hJ : ∀ j ∈ J, 86 ≤ j)
    (hpar : ∀ j ∈ J, j % 2 = p) (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) :
    ∃ N, ∑ j ∈ J, g j ≤ ∑ n ∈ range N, g (86 + p + 2 * n) := by
  refine ⟨J.sup id + 1, ?_⟩
  have sub : J ⊆ (range (J.sup id + 1)).image (fun n => 86 + p + 2 * n) := by
    intro j hj
    rw [mem_image]
    have h1 := hJ j hj
    have h2 := hpar j hj
    have h3 : j ≤ J.sup id := le_sup (f := id) hj
    exact ⟨(j - (86 + p)) / 2, mem_range.mpr (by omega), by omega⟩
  refine (sum_le_sum_of_subset_of_nonneg sub fun j _ _ => hg j).trans (le_of_eq ?_)
  rw [sum_image]
  intro x _ y _ h
  simp only at h
  omega

noncomputable def Lam (J : Finset ℕ) (β : ℝ) : ℝ := ∑ j ∈ J, phiB β (v j)

lemma phiB_nonneg (β y : ℝ) : 0 ≤ phiB β y :=
  div_nonneg (sqrt_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))

noncomputable def LamS : ℝ := (1 / 120 + 2 / (285 / 100)) / (109 / 10)

lemma rt120 : (109:ℝ) / 10 ≤ √120 := by
  rw [show (109:ℝ) / 10 = √((109 / 10) ^ 2) by rw [sqrt_sq (by norm_num)]]
  exact sqrt_le_sqrt (by norm_num)

lemma Lam_small {J : Finset ℕ} {p : ℕ} (hp : p < 2) (hJ : ∀ j ∈ J, 86 ≤ j)
    (hpar : ∀ j ∈ J, j % 2 = p) (β : ℝ) : Lam J β ≤ LamS := by
  obtain ⟨N, hN⟩ := sum_to_progression hp hJ hpar (fun j => phiB β (v j))
    (fun j => phiB_nonneg _ _)
  refine hN.trans ?_
  have x120 : 120 ≤ v (86 + p) := v_ge (by omega)
  have x0 : 0 < v (86 + p) := lt_of_lt_of_le (by norm_num) x120
  have hh : 0 < π / a := div_pos pi_pos a_pos
  have term : ∀ n ∈ range N, phiB β (v (86 + p + 2 * n))
      ≤ 1 / ((v (86+p) + n * (π / a)) * √(v (86+p) + n * (π / a))) := by
    intro n _
    rw [v_step]
    have y0 : 0 < v (86+p) + n * (π / a) :=
      add_pos_of_pos_of_nonneg x0 (mul_nonneg (Nat.cast_nonneg _) hh.le)
    set y := v (86+p) + n * (π / a)
    unfold phiB
    have sy := sqrt_pos.mpr y0
    rw [div_le_div_iff₀ (by positivity) (mul_pos y0 sy), one_mul]
    have : √y * (y * √y) = y ^ 2 := by
      linear_combination y * (mul_self_sqrt y0.le)
    rw [this]
    nlinarith [sq_nonneg β]
  refine (sum_le_sum term).trans ((sum_cube x0 hh N).trans ?_)
  unfold LamS
  have s := le_trans rt120 (sqrt_le_sqrt x120)
  have sp : (0:ℝ) < √(v (86+p)) := lt_of_lt_of_le (by norm_num) s
  have e : (1 / 120 + 2 / (285 / 100)) / (109 / 10 : ℝ)
      = 1 / (120 * (109 / 10)) + 2 / ((285 / 100) * (109 / 10)) := by norm_num
  rw [e]
  refine add_le_add (one_div_le_one_div_of_le (by norm_num)
    (mul_le_mul x120 s (by norm_num) x0.le)) ?_
  exact div_le_div_of_nonneg_left two_pos.le (by norm_num)
    (mul_le_mul spacing s (by norm_num) hh.le)

noncomputable def KL : ℝ := a / (7/5) + 1/32

lemma sqrt2_ge : (7:ℝ)/5 ≤ √2 := by
  rw [show (7:ℝ) / 5 = √((7 / 5) ^ 2) by rw [sqrt_sq (by norm_num)]]
  exact sqrt_le_sqrt (by norm_num)

lemma Lam_large {J : Finset ℕ} {p : ℕ} (hp : p < 2) (hJ : ∀ j ∈ J, 86 ≤ j)
    (hpar : ∀ j ∈ J, j % 2 = p) {β : ℝ} (hβ : 32 ≤ β) : Lam J β ≤ KL / √β := by
  have b0 : 0 < β := by linarith
  obtain ⟨N, hN⟩ := sum_to_progression hp hJ hpar (fun j => phiB β (v j))
    (fun j => phiB_nonneg _ _)
  refine hN.trans ?_
  have x0 : 0 < v (86 + p) := lt_of_lt_of_le (by norm_num) (v_ge (by omega))
  have hh : 0 < π / a := div_pos pi_pos a_pos
  simp only [v_step]
  refine (sum_phiB b0 x0 hh N).trans ?_
  have sb := sqrt_pos.mpr b0
  have e : π / (√2 * √β * (π / a)) + 1 / (β * √β) = (a / √2 + 1 / β) / √β := by
    have := pi_ne_zero
    have := a_pos.ne'
    have := s2pos.ne'
    have := sb.ne'
    have := b0.ne'
    field_simp
  rw [e]
  unfold KL
  refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) sb.le
  · exact div_le_div_of_nonneg_left a_pos.le (by norm_num) sqrt2_ge
  · exact one_div_le_one_div_of_le (by norm_num) hβ

/-! ## The sum over resolvent parameters -/

noncomputable def u (y β : ℝ) : ℝ := y * √y / (√β * (β ^ 2 + y ^ 2))

lemma u_nonneg {y : ℝ} (hy : 0 ≤ y) (β : ℝ) : 0 ≤ u y β :=
  div_nonneg (mul_nonneg hy (sqrt_nonneg _))
    (mul_nonneg (sqrt_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))

lemma u_anti {y p r : ℝ} (hy : 0 < y) (hp : 0 < p) (hpr : p ≤ r) : u y r ≤ u y p := by
  unfold u
  refine div_le_div_of_nonneg_left (mul_nonneg hy.le (sqrt_nonneg _))
    (mul_pos (sqrt_pos.mpr hp) (by positivity)) ?_
  exact mul_le_mul (sqrt_le_sqrt hpr)
    (add_le_add (pow_le_pow_left₀ hp.le hpr 2) le_rfl) (by positivity) (sqrt_nonneg _)

noncomputable def PU (y x : ℝ) : ℝ := 2 * Phi0 √(x / y)

lemma PU_deriv {y x : ℝ} (hy : 0 < y) (hx : 0 < x) : HasDerivAt (PU y) (u y x) x := by
  have hxy : 0 < x / y := div_pos hx hy
  have h1 : HasDerivAt (fun x => √(x / y)) (1 / y / (2 * √(x / y))) x :=
    ((hasDerivAt_id x).div_const y).sqrt hxy.ne'
  have h := ((Phi0_deriv _).comp x h1).const_mul 2
  have e : u y x = 2 * (1 / (1 + √(x / y) ^ 4) * (1 / y / (2 * √(x / y)))) := by
    have s4 : √(x / y) ^ 4 = (x / y) ^ 2 := by
      rw [show √(x / y) ^ 4 = (√(x / y) ^ 2) ^ 2 by ring, sq_sqrt hxy.le]
    have sx : √(x / y) = √x / √y := sqrt_div hx.le y
    rw [s4, sx]
    unfold u
    have a := (sqrt_pos.mpr hx).ne'
    have b := (sqrt_pos.mpr hy).ne'
    have c := hy.ne'
    have d : x ^ 2 + y ^ 2 ≠ 0 := by positivity
    have d' : y ^ 2 + x ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [e]
  exact h

lemma bm_succ (m : ℕ) : bm (m + 1) - bm m = 2 := by
  unfold bm; push_cast; ring

lemma bm_mono {m n : ℕ} (h : m ≤ n) : bm m ≤ bm n := by
  have : (m:ℝ) ≤ n := by exact_mod_cast h
  unfold bm; linarith

/-- Step-two sum of a decreasing function against its primitive, from index m0 + 1. -/
lemma sum_anti {f P : ℝ → ℝ} (m0 : ℕ) (hd : ∀ x, 0 < x → HasDerivAt P (f x) x)
    (hf : ∀ p r, 0 < p → p ≤ r → f r ≤ f p) (N : ℕ) :
    ∑ m ∈ Ico (m0+1) N, f (bm m) * 2 ≤ P (bm (max m0 (N-1))) - P (bm m0) := by
  have step : ∀ m, f (bm (m+1)) * 2 ≤ P (bm (m+1)) - P (bm m) := by
    intro m
    have hle : bm m ≤ bm (m+1) := bm_mono (by omega)
    have pos : ∀ x ∈ Set.Icc (bm m) (bm (m+1)), 0 < x := fun x hx =>
      lt_of_lt_of_le (bm_pos m) hx.1
    have := step_le (P := P) (D := f) (k := f (bm (m+1))) hle
      (fun x hx => (hd x (pos x hx)).continuousAt.continuousWithinAt)
      (fun x hx => hd x (pos x (Set.Ioo_subset_Icc_self hx)))
      (fun x hx => hf x _ (pos x (Set.Ioo_subset_Icc_self hx)) hx.2.le)
    rwa [bm_succ] at this
  rw [sum_Ico_eq_sum_range]
  have e : P (bm (max m0 (N-1))) - P (bm m0)
      = ∑ i ∈ range (N - (m0+1)), (P (bm (m0 + (i+1))) - P (bm (m0 + i))) := by
    rw [sum_range_sub (fun i => P (bm (m0 + i)))]
    rw [show m0 + (N - (m0+1)) = max m0 (N-1) by omega, add_zero]
  rw [e]
  refine sum_le_sum fun i _ => ?_
  rw [show m0 + 1 + i = (m0 + i) + 1 by omega, show m0 + (i+1) = (m0+i) + 1 by omega]
  exact step (m0+i)

noncomputable def Imax : ℝ := (22/7) / (2 * (7/5))

lemma pi_const : π / (2 * √2) ≤ Imax := by
  unfold Imax
  have h1 : π ≤ 22/7 := by
    have := pi_lt_d4
    norm_num at this ⊢; linarith
  exact div_le_div₀ (by norm_num) h1 (by norm_num)
    (mul_le_mul_of_nonneg_left sqrt2_ge (by norm_num))

lemma sum_u_all {y : ℝ} (hy : 0 < y) (N : ℕ) : ∑ m ∈ Ico 16 N, u y (bm m) ≤ Imax := by
  have h := sum_anti (f := u y) (P := PU y) 15 (fun x hx => PU_deriv hy hx)
    (fun p r hp hpr => u_anti hy hp hpr) N
  rw [← sum_mul] at h
  have top : PU y (bm (max 15 (N-1))) ≤ π / √2 := by
    unfold PU
    have := (Phi_range _ (sqrt_nonneg (bm (max 15 (N-1)) / y))).1.2
    have e : π / √2 = 2 * (π / (2 * √2)) := by
      have := s2pos.ne'
      field_simp
    rw [e]
    linarith
  have bot : 0 ≤ PU y (bm 15) := by
    unfold PU
    have := (Phi_range _ (sqrt_nonneg (bm 15 / y))).1.1
    linarith
  have e : π / √2 = (π / (2 * √2)) * 2 := by
    have := s2pos.ne'
    field_simp
  have : (∑ m ∈ Ico (15+1) N, u y (bm m)) * 2 ≤ (π / (2 * √2)) * 2 := by
    rw [← e]; linarith
  exact le_trans (le_of_mul_le_mul_right this two_pos) pi_const

lemma sum_u_tail {y B : ℝ} (hy : 0 < y) (hB : 64 ≤ B) (N : ℕ) :
    ∑ m ∈ (Ico 16 N).filter (fun m => B < bm m), u y (bm m)
      ≤ y * √y / (3 * ((B - 2) * √(B - 2))) := by
  have ex : ∃ m, B < bm m := by
    obtain ⟨n, hn⟩ := exists_nat_gt B
    refine ⟨n, lt_of_lt_of_le hn ?_⟩
    unfold bm
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  set k := Nat.find ex with hk
  have hk1 : B < bm k := Nat.find_spec ex
  have k1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h] at hk1
      unfold bm at hk1
      push_cast at hk1
      linarith
    · exact h
  set m0 := k - 1 with hm0
  have km : m0 + 1 = k := by omega
  have low : B - 2 ≤ bm m0 := by
    have := bm_succ m0
    rw [km] at this
    linarith
  have sub : (Ico 16 N).filter (fun m => B < bm m) ⊆ Ico (m0+1) N := by
    intro m hm
    rw [mem_filter, mem_Ico] at hm
    rw [mem_Ico, km]
    exact ⟨Nat.find_min' ex hm.2, hm.1.2⟩
  refine (sum_le_sum_of_subset_of_nonneg sub fun m _ _ => u_nonneg hy.le _).trans ?_
  set Q : ℝ → ℝ := fun x => -(2/3) * (y * √y) / (x * √x) with hQ
  set f : ℝ → ℝ := fun x => y * √y / (x ^ 2 * √x) with hf
  have dQ : ∀ x, 0 < x → HasDerivAt Q (f x) x := by
    intro x hx
    have sx := (sqrt_pos.mpr hx).ne'
    have h1 : HasDerivAt (fun x => x * √x) (1 * √x + x * (1 / (2 * √x))) x :=
      (hasDerivAt_id x).mul ((hasDerivAt_id x).sqrt hx.ne')
    have h2 := (h1.inv (mul_ne_zero hx.ne' sx)).const_mul (-(2/3) * (y * √y))
    have e : f x = -(2/3) * (y * √y) * (-(1 * √x + x * (1 / (2 * √x))) / (x * √x) ^ 2) := by
      have ss : √x * √x = x := mul_self_sqrt hx.le
      have half : 1 * √x + x * (1 / (2 * √x)) = 3/2 * √x := by
        have : x * (1 / (2 * √x)) = √x / 2 := by
          field_simp
          rw [sq_sqrt hx.le]
        rw [this]; ring
      rw [half]
      simp only [hf]
      have := hx.ne'
      rw [mul_pow, sq_sqrt hx.le]
      field_simp
      try rw [sq_sqrt hx.le]
      try ring
    rw [e]
    exact h2
  have fanti : ∀ p r, 0 < p → p ≤ r → f r ≤ f p := by
    intro p r hp hpr
    simp only [hf]
    refine div_le_div_of_nonneg_left (mul_nonneg hy.le (sqrt_nonneg _))
      (mul_pos (pow_pos hp 2) (sqrt_pos.mpr hp)) ?_
    exact mul_le_mul (pow_le_pow_left₀ hp.le hpr 2) (sqrt_le_sqrt hpr) (sqrt_nonneg _)
      (sq_nonneg _)
  have uf : ∀ m, u y (bm m) ≤ f (bm m) := by
    intro m
    have b0 := bm_pos m
    simp only [u, hf]
    refine div_le_div_of_nonneg_left (mul_nonneg hy.le (sqrt_nonneg _))
      (mul_pos (pow_pos b0 2) (sqrt_pos.mpr b0)) ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sqrt_nonneg _)
  have h := sum_anti (f := f) (P := Q) m0 dQ fanti N
  rw [← sum_mul] at h
  have b2 : 0 < B - 2 := by linarith
  have top : Q (bm (max m0 (N-1))) ≤ 0 := by
    simp only [hQ]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (mul_nonneg (bm_pos _).le (sqrt_nonneg _))
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (mul_nonneg hy.le (sqrt_nonneg _))
  have bot : -Q (bm m0) ≤ (y * √y / (3 * ((B - 2) * √(B - 2)))) * 2 := by
    have d1 : 0 < (B - 2) * √(B - 2) := mul_pos b2 (sqrt_pos.mpr b2)
    have d2 : (B - 2) * √(B - 2) ≤ bm m0 * √(bm m0) :=
      mul_le_mul low (sqrt_le_sqrt low) (sqrt_nonneg _) (bm_pos _).le
    have e1 : -Q (bm m0) = (2/3) * (y * √y) / (bm m0 * √(bm m0)) := by
      simp only [hQ]; ring
    have e2 : (y * √y / (3 * ((B - 2) * √(B - 2)))) * 2
        = (2/3) * (y * √y) / ((B - 2) * √(B - 2)) := by
      have := d1.ne'
      field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_left
      (mul_nonneg (by norm_num) (mul_nonneg hy.le (sqrt_nonneg _))) d1 d2
  have : (∑ m ∈ Ico (m0+1) N, f (bm m)) * 2 ≤ (y * √y / (3 * ((B - 2) * √(B - 2)))) * 2 := by
    linarith
  exact (sum_le_sum fun m _ => uf m).trans (le_of_mul_le_mul_right this two_pos)

/-! ## Pole centering and weighted Cauchy-Schwarz -/

noncomputable def bf (β : ℝ) : ℝ := (β ^ 2 - 1/4) / (120 ^ 2 + β ^ 2)

noncomputable def tf (y : ℝ) : ℝ := (y ^ 2 - 120 ^ 2) / (y ^ 2 + 1/4)

lemma centered (J : Finset ℕ) (c : ℕ → ℝ) (hpole : rowSum J c (1/2) = 0) (β : ℝ) :
    rowSum J c β = bf β * ∑ j ∈ J, c j * (v j / (β ^ 2 + v j ^ 2)) * tf (v j) := by
  set α : ℝ := (120 ^ 2 + 1/4) / (120 ^ 2 + β ^ 2) with hα
  have h0 : rowSum J c β = rowSum J c β - α * rowSum J c (1/2) := by
    rw [hpole, mul_zero, sub_zero]
  rw [h0]
  unfold rowSum
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have d1 : β ^ 2 + v j ^ 2 ≠ 0 ∨ v j = 0 := by
    rcases eq_or_ne (v j) 0 with h | h
    · exact Or.inr h
    · exact Or.inl (by positivity)
  rcases d1 with d1 | d1
  swap
  · simp [d1]
  have d2 : (120:ℝ) ^ 2 + β ^ 2 ≠ 0 := by positivity
  have d3 : v j ^ 2 + 1/4 ≠ 0 := by positivity
  have d4 : (1/2:ℝ) ^ 2 + v j ^ 2 ≠ 0 := by positivity
  simp only [hα, bf, tf]
  field_simp
  ring

lemma cauchy (J : Finset ℕ) (c : ℕ → ℝ) (hJ : ∀ j ∈ J, 86 ≤ j) (β : ℝ) :
    (∑ j ∈ J, c j * (v j / (β ^ 2 + v j ^ 2)) * tf (v j)) ^ 2
      ≤ Lam J β * ∑ j ∈ J, c j ^ 2 * tf (v j) ^ 2 * (v j * √(v j) / (β ^ 2 + v j ^ 2)) := by
  set F : ℕ → ℝ := fun j => √(phiB β (v j)) with hF
  set G : ℕ → ℝ := fun j => √(v j) * √(phiB β (v j)) * c j * tf (v j) with hG
  have v0 : ∀ j ∈ J, 0 < v j := fun j hj => lt_of_lt_of_le (by norm_num) (v_ge (hJ j hj))
  have e1 : ∑ j ∈ J, c j * (v j / (β ^ 2 + v j ^ 2)) * tf (v j) = ∑ j ∈ J, F j * G j := by
    refine sum_congr rfl fun j hj => ?_
    have h1 : √(phiB β (v j)) * √(phiB β (v j)) = phiB β (v j) :=
      mul_self_sqrt (phiB_nonneg _ _)
    have h2 : √(v j) * √(v j) = v j := mul_self_sqrt (v0 j hj).le
    have h3 : √(v j) * phiB β (v j) = v j / (β ^ 2 + v j ^ 2) := by
      unfold phiB
      rw [mul_div_assoc', h2]
    simp only [hF, hG]
    rw [← h3]
    linear_combination (-(√(v j) * c j * tf (v j))) * h1
  have e2 : Lam J β = ∑ j ∈ J, F j ^ 2 := by
    refine sum_congr rfl fun j _ => ?_
    simp only [hF]
    rw [sq_sqrt (phiB_nonneg _ _)]
  have e3 : ∑ j ∈ J, c j ^ 2 * tf (v j) ^ 2 * (v j * √(v j) / (β ^ 2 + v j ^ 2))
      = ∑ j ∈ J, G j ^ 2 := by
    refine sum_congr rfl fun j hj => ?_
    simp only [hG]
    rw [mul_pow, mul_pow, mul_pow, sq_sqrt (v0 j hj).le, sq_sqrt (phiB_nonneg _ _)]
    unfold phiB
    ring
  rw [e1, e2, e3]
  exact sum_mul_sq_le_sq_mul_sq J F G

/-! ## The bound -/

noncomputable def S0 : ℝ := 2 / a * 24 * LamS * (10 / 109) * (32 / 120) ^ 4

noncomputable def CB : ℝ := 2 / a * (101/100) * KL

noncomputable def alpha (B : ℝ) : ℝ := (B ^ 2 / (120 ^ 2 + B ^ 2)) ^ 2

/-- The penalty of CR-ALP-068 with split point B, before the factor tf^2. -/
noncomputable def pen (y B : ℝ) : ℝ :=
  S0 + CB * (alpha B * Imax
    + (1 - alpha B) * min Imax (y * √y / (3 * ((B - 2) * √(B - 2)))))

lemma exp_small {β : ℝ} (hβ : 1/2 ≤ β) : exp (-β * (2 * a)) ≤ 1/2 := by
  have h : -β * (2 * a) ≤ -log 2 := by
    have l := log_two_lt_d9
    unfold a
    nlinarith
  refine (exp_le_exp.mpr h).trans (le_of_eq ?_)
  rw [exp_neg, exp_log two_pos, one_div]

lemma exp_large {β : ℝ} (hβ : 32 ≤ β) : exp (-β * (2 * a)) ≤ 1/100 := by
  have x : 70 ≤ β * (2 * a) := by unfold a; linarith
  have h := quadratic_le_exp_of_nonneg (le_trans (by norm_num) x : (0:ℝ) ≤ β * (2 * a))
  have h100 : 100 ≤ exp (β * (2 * a)) := by nlinarith
  rw [show -β * (2 * a) = -(β * (2 * a)) by ring, exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h100

lemma factor_le {ε K β : ℝ} (hε2 : ε ^ 2 = 1) (h : exp (-β * (2 * a)) ≤ K) :
    0 ≤ 1 + K ∧ 1 - ε * exp (-β * (2 * a)) ≤ 1 + K := by
  have e0 := exp_pos (-β * (2 * a))
  have hε : -1 ≤ ε ∧ ε ≤ 1 := by constructor <;> nlinarith
  constructor
  · linarith
  · nlinarith [mul_nonneg (by linarith [hε.1] : 0 ≤ ε + 1) e0.le]

lemma bdry_nonneg (J : Finset ℕ) (c : ℕ → ℝ) {ε : ℝ} (hε2 : ε ^ 2 = 1) {β : ℝ} (hβ : 0 < β) :
    0 ≤ bdry J c ε β := by
  have e0 := exp_pos (-β * (2 * a))
  have e1 : exp (-β * (2 * a)) ≤ 1 := by
    refine exp_le_one_iff.mpr ?_
    have := mul_pos hβ a_pos
    linarith
  have hε : -1 ≤ ε ∧ ε ≤ 1 := by constructor <;> nlinarith
  unfold bdry
  refine mul_nonneg (mul_nonneg (div_pos two_pos a_pos).le ?_) (sq_nonneg _)
  nlinarith [mul_nonneg (by linarith [hε.2] : 0 ≤ 1 - ε) e0.le]

section
variable {J : Finset ℕ} {c : ℕ → ℝ} {p : ℕ} {ε : ℝ}

/-- One resolvent term, with an abstract lattice bound and exponential bound. -/
lemma term_le (hJ : ∀ j ∈ J, 86 ≤ j) (hε2 : ε ^ 2 = 1) (hpole : rowSum J c (1/2) = 0)
    {β K Λ : ℝ} (hK : exp (-β * (2 * a)) ≤ K) (hΛ : Lam J β ≤ Λ) :
    bdry J c ε β ≤ 2 / a * (1 + K) * bf β ^ 2 * Λ
      * ∑ j ∈ J, c j ^ 2 * tf (v j) ^ 2 * (v j * √(v j) / (β ^ 2 + v j ^ 2)) := by
  obtain ⟨f0, f1⟩ := factor_le hε2 hK
  set T := ∑ j ∈ J, c j ^ 2 * tf (v j) ^ 2 * (v j * √(v j) / (β ^ 2 + v j ^ 2)) with hT
  have T0 : 0 ≤ T := by
    refine sum_nonneg fun j hj => mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
    have : 0 ≤ v j := le_trans (by norm_num) (v_ge (hJ j hj))
    exact div_nonneg (mul_nonneg this (sqrt_nonneg _)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have Λ0 : 0 ≤ Λ := le_trans (sum_nonneg fun j _ => phiB_nonneg _ _) hΛ
  have row : rowSum J c β ^ 2 ≤ bf β ^ 2 * (Λ * T) := by
    rw [centered J c hpole β, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact (cauchy J c hJ β).trans (mul_le_mul_of_nonneg_right hΛ T0)
  have a2 : (0:ℝ) ≤ 2 / a := (div_pos two_pos a_pos).le
  unfold bdry
  have h := mul_le_mul (mul_le_mul_of_nonneg_left f1 a2) row (sq_nonneg _) (mul_nonneg a2 f0)
  refine h.trans (le_of_eq ?_)
  ring

lemma bf_nonneg {β : ℝ} (hβ : 1/2 ≤ β) : 0 ≤ bf β :=
  div_nonneg (by nlinarith) (by positivity)

lemma bf_le_one (β : ℝ) : bf β ≤ 1 := by
  unfold bf
  rw [div_le_one (by positivity)]
  linarith

/-- The sixteen smallest resolvent parameters. -/
lemma small_part (hp : p < 2) (hJ : ∀ j ∈ J, 86 ≤ j) (hpar : ∀ j ∈ J, j % 2 = p)
    (hε2 : ε ^ 2 = 1) (hpole : rowSum J c (1/2) = 0) :
    ∑ m ∈ range 16, bdry J c ε (bm m) ≤ S0 * ∑ j ∈ J, c j ^ 2 * tf (v j) ^ 2 := by
  set W := ∑ j ∈ J, c j ^ 2 * tf (v j) ^ 2 with hW
  have W0 : 0 ≤ W := sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have each : ∀ m ∈ range 16, bdry J c ε (bm m)
      ≤ 2 / a * (1 + 1/2) * (32/120) ^ 4 * LamS * (W * (10/109)) := by
    intro m hm
    rw [mem_range] at hm
    have b1 : 1/2 ≤ bm m := bm_ge m
    have b32 : bm m ≤ 32 := by
      have : (m:ℝ) ≤ 15 := by exact_mod_cast Nat.le_of_lt_succ hm
      unfold bm; linarith
    refine (term_le hJ hε2 hpole (exp_small b1) (Lam_small hp hJ hpar _)).trans ?_
    have bfb : bf (bm m) ^ 2 ≤ (32/120) ^ 4 := by
      have h1 : bf (bm m) ≤ (32/120) ^ 2 := by
        unfold bf
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul b32 b32 (bm_pos m).le (by norm_num : (0:ℝ) ≤ 32)]
      refine (pow_le_pow_left₀ (bf_nonneg b1) h1 2).trans (le_of_eq (by ring))
    have T : ∑ j ∈ J, c j ^ 2 * tf (v j) ^ 2 * (v j * √(v j) / (bm m ^ 2 + v j ^ 2))
        ≤ W * (10/109) := by
      rw [hW, sum_mul]
      refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      have y120 := v_ge (hJ j hj)
      have y0 : 0 < v j := lt_of_lt_of_le (by norm_num) y120
      have s := le_trans rt120 (sqrt_le_sqrt y120)
      have ss : √(v j) * √(v j) = v j := mul_self_sqrt y0.le
      rw [div_le_iff₀ (by positivity)]
      have h2 : v j * √(v j) * (109/10) ≤ v j * v j := by
        have := mul_le_mul_of_nonneg_left s (mul_nonneg y0.le (sqrt_nonneg (v j)))
        refine this.trans (le_of_eq ?_)
        linear_combination (v j) * ss
      nlinarith [sq_nonneg (bm m)]
    have a2 : (0:ℝ) ≤ 2 / a := (div_pos two_pos a_pos).le
    have L0 : (0:ℝ) ≤ LamS := by unfold LamS; norm_num
    have T0 : 0 ≤ ∑ j ∈ J, c j ^ 2 * tf (v j) ^ 2
        * (v j * √(v j) / (bm m ^ 2 + v j ^ 2)) := by
      refine sum_nonneg fun j hj => mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
      have : 0 ≤ v j := le_trans (by norm_num) (v_ge (hJ j hj))
      exact div_nonneg (mul_nonneg this (sqrt_nonneg _))
        (add_nonneg (sq_nonneg _) (sq_nonneg _))
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left bfb (mul_nonneg a2 (by norm_num))) L0) T T0
      (mul_nonneg (mul_nonneg (mul_nonneg a2 (by norm_num)) (by positivity)) L0)
  refine (sum_le_sum each).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]
  unfold S0
  push_cast
  ring

/-- All larger resolvent parameters. -/
lemma large_part (hp : p < 2) (hJ : ∀ j ∈ J, 86 ≤ j) (hpar : ∀ j ∈ J, j % 2 = p)
    (hε2 : ε ^ 2 = 1) (hpole : rowSum J c (1/2) = 0) (B : ℕ → ℝ) (hB : ∀ j ∈ J, 64 ≤ B j)
    (N : ℕ) :
    ∑ m ∈ Ico 16 N, bdry J c ε (bm m)
      ≤ ∑ j ∈ J, c j ^ 2 * tf (v j) ^ 2 * (CB * (alpha (B j) * Imax
          + (1 - alpha (B j)) * min Imax (v j * √(v j) / (3 * ((B j - 2) * √(B j - 2)))))) := by
  have a2 : (0:ℝ) ≤ 2 / a := (div_pos two_pos a_pos).le
  have KL0 : (0:ℝ) ≤ KL := by unfold KL a; norm_num
  have CB0 : 0 ≤ CB := mul_nonneg (mul_nonneg a2 (by norm_num)) KL0
  have each : ∀ m ∈ Ico 16 N, bdry J c ε (bm m)
      ≤ ∑ j ∈ J, c j ^ 2 * tf (v j) ^ 2 * (CB * (bf (bm m) ^ 2 * u (v j) (bm m))) := by
    intro m hm
    rw [mem_Ico] at hm
    have b32 : 32 ≤ bm m := by
      have : (16:ℝ) ≤ m := by exact_mod_cast hm.1
      unfold bm; linarith
    refine (term_le hJ hε2 hpole (exp_large b32) (Lam_large hp hJ hpar b32)).trans
      (le_of_eq ?_)
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have sb := (sqrt_pos.mpr (bm_pos m)).ne'
    have d : bm m ^ 2 + v j ^ 2 ≠ 0 := by
      have := bm_pos m
      positivity
    unfold CB u
    field_simp
    ring
  refine (sum_le_sum each).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun j hj => ?_
  rw [← mul_sum, ← mul_sum]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ CB0)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have y0 : 0 < v j := lt_of_lt_of_le (by norm_num) (v_ge (hJ j hj))
  have B64 := hB j hj
  set α := alpha (B j) with hα
  have α0 : 0 ≤ α := sq_nonneg _
  have α1 : α ≤ 1 := by
    have h1 : B j ^ 2 / (120 ^ 2 + B j ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    exact pow_le_one₀ (by positivity) h1
  have pt : ∀ m ∈ Ico 16 N, bf (bm m) ^ 2 * u (v j) (bm m)
      ≤ α * u (v j) (bm m) + (1 - α) * (if B j < bm m then u (v j) (bm m) else 0) := by
    intro m _
    have u0 := u_nonneg y0.le (bm m)
    have b1 : 1/2 ≤ bm m := bm_ge m
    have bf0 := bf_nonneg b1
    have bf1 : bf (bm m) ^ 2 ≤ 1 := pow_le_one₀ bf0 (bf_le_one _)
    split_ifs with h
    · have := mul_le_mul_of_nonneg_right bf1 u0
      linarith
    · have hle : bm m ≤ B j := not_lt.mp h
      have bfα : bf (bm m) ^ 2 ≤ α := by
        have h1 : bf (bm m) ≤ B j ^ 2 / (120 ^ 2 + B j ^ 2) := by
          unfold bf
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h2 := pow_le_pow_left₀ (bm_pos m).le hle 2
          nlinarith [sq_nonneg (bm m), sq_nonneg (B j)]
        exact pow_le_pow_left₀ bf0 h1 2
      have := mul_le_mul_of_nonneg_right bfα u0
      linarith
  refine (sum_le_sum pt).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter]
  have all := sum_u_all y0 N
  have tail := sum_u_tail y0 B64 N
  have tail' : ∑ m ∈ (Ico 16 N).filter (fun m => B j < bm m), u (v j) (bm m) ≤ Imax :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ => u_nonneg y0.le _).trans all
  exact add_le_add (mul_le_mul_of_nonneg_left all α0)
    (mul_le_mul_of_nonneg_left (le_min tail' tail) (by linarith))

/-- **Boundary bound.** On pole-null one-parity combinations with all j >= 86 the boundary
series is at most the penalty of CR-ALP-068, mode by mode, for any split points B j >= 64. -/
theorem boundary_bound (hp : p < 2) (hJ : ∀ j ∈ J, 86 ≤ j) (hpar : ∀ j ∈ J, j % 2 = p)
    (hε2 : ε ^ 2 = 1) (hpole : rowSum J c (1/2) = 0) (B : ℕ → ℝ) (hB : ∀ j ∈ J, 64 ≤ B j) :
    ∑' m, bdry J c ε (bm m)
      ≤ ∑ j ∈ J, c j ^ 2 * (tf (v j) ^ 2 * pen (v j) (B j)) := by
  have nn : ∀ m, 0 ≤ bdry J c ε (bm m) := fun m => bdry_nonneg J c hε2 (bm_pos m)
  refine Real.tsum_le_of_sum_range_le nn fun n => ?_
  have mono : ∑ m ∈ range n, bdry J c ε (bm m)
      ≤ ∑ m ∈ range (max n 16), bdry J c ε (bm m) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left _ _)) fun m _ _ => nn m
  refine mono.trans ?_
  rw [← sum_range_add_sum_Ico _ (le_max_right n 16)]
  refine (add_le_add (small_part hp hJ hpar hε2 hpole)
    (large_part hp hJ hpar hε2 hpole B hB _)).trans (le_of_eq ?_)
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold pen
  ring

end

/-! ## The pole condition and the Gamma term -/

lemma mode_pole (j : ℕ) (even : Bool) {ε : ℝ} (hε : (-1:ℝ) ^ j = ε) :
    ∫ t in (0:ℝ)..2 * a, Real.sin (v j * t) * (if even then cosh ((t - a) / 2)
        else sinh ((t - a) / 2))
      = exp (a / 2) / 2 * (v j / ((1/2) ^ 2 + v j ^ 2))
        * (if even then (1 - ε) * (1 + exp (-(1/2) * (2 * a)))
            else (1 + ε) * (exp (-(1/2) * (2 * a)) - 1)) := by
  have h2 : (0:ℝ) < 1/2 := by norm_num
  have e1 : ∀ t, exp ((t - a) / 2) = exp (a / 2) * exp (-(1/2) * (2 * a - t)) := by
    intro t; rw [← exp_add]; congr 1; ring
  have e2 : ∀ t, exp (-((t - a) / 2)) = exp (a / 2) * exp (-(1/2) * t) := by
    intro t; rw [← exp_add]; congr 1; ring
  have i1 : IntervalIntegrable (fun t => Real.sin (v j * t) * exp (-(1/2) * (2 * a - t)))
      volume 0 (2 * a) := Continuous.intervalIntegrable (by fun_prop) _ _
  have i2 : IntervalIntegrable (fun t => Real.sin (v j * t) * exp (-(1/2) * t))
      volume 0 (2 * a) := Continuous.intervalIntegrable (by fun_prop) _ _
  have R := pair_right (L := 2 * a) h2 (sin_v j)
  have L := pair_left (L := 2 * a) h2 (sin_v j)
  rw [cos_v, hε] at R L
  cases even
  · simp only [Bool.false_eq_true, if_false]
    have e : ∀ t, Real.sin (v j * t) * sinh ((t - a) / 2)
        = exp (a / 2) / 2 * (Real.sin (v j * t) * exp (-(1/2) * (2 * a - t)))
          - exp (a / 2) / 2 * (Real.sin (v j * t) * exp (-(1/2) * t)) := by
      intro t; rw [sinh_eq, e1, e2]; ring
    simp_rw [e]
    rw [intervalIntegral.integral_sub (i1.const_mul _) (i2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, R, L]
    ring
  · simp only [if_true]
    have e : ∀ t, Real.sin (v j * t) * cosh ((t - a) / 2)
        = exp (a / 2) / 2 * (Real.sin (v j * t) * exp (-(1/2) * (2 * a - t)))
          + exp (a / 2) / 2 * (Real.sin (v j * t) * exp (-(1/2) * t)) := by
      intro t; rw [cosh_eq, e1, e2]; ring
    simp_rw [e]
    rw [intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, R, L]
    ring

/-- The pole moment of Assembly vanishes exactly when the centred row vanishes. The even sector
uses odd j and the odd sector even j. -/
theorem pole_null (J : Finset ℕ) (c : ℕ → ℝ) (even : Bool) {ε : ℝ}
    (hε : ∀ j ∈ J, (-1:ℝ) ^ j = ε) (hs : ε = if even then -1 else 1)
    (h : ∫ x, q J c x * poleFn even x = 0) : rowSum J c (1/2) = 0 := by
  set g : ℝ → ℝ := fun t => if even then cosh ((t - a) / 2) else sinh ((t - a) / 2) with hg
  have gc : Continuous g := by
    rw [hg]; cases even <;> simp <;> fun_prop
  set K : ℝ := exp (a / 2) / 2 * (if even then (1 - ε) * (1 + exp (-(1/2) * (2 * a)))
      else (1 + ε) * (exp (-(1/2) * (2 * a)) - 1)) with hK
  have value : ∫ x, q J c x * poleFn even x = K * rowSum J c (1/2) / Real.sqrt a := by
    rw [int_q_mul]
    have e1 : ∫ x in (-a)..a, smooth J c x * poleFn even x
        = ∫ x in (-a)..a, phi J c (x + a) * g (x + a) / Real.sqrt a := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith [a_pos])] at hx
      have p : poleFn even x = g (x + a) := by
        unfold poleFn
        rw [Set.indicator_of_mem hx]
        simp only [hg, add_sub_cancel_right]
      rw [p, smooth_phi]
      ring
    rw [e1, shift (fun t => phi J c t * g t / Real.sqrt a), intervalIntegral.integral_div,
      int_phi_mul J c gc]
    congr 1
    unfold rowSum
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mode_pole j even (hε j hj), hK]
    ring
  have K0 : K ≠ 0 := by
    have e0 := exp_pos (a / 2)
    have e1 := exp_pos (-(1/2) * (2 * a))
    have e2 : exp (-(1/2) * (2 * a)) < 1 := by
      refine exp_lt_one_iff.mpr ?_
      have := a_pos
      linarith
    rw [hK, hs]
    refine mul_ne_zero (by positivity) ?_
    cases even
    · simp only [Bool.false_eq_true, if_false]
      refine mul_ne_zero (by norm_num) (ne_of_lt (by linarith))
    · simp only [if_true]
      refine mul_ne_zero (by norm_num) (ne_of_gt (by linarith))
  rw [value] at h
  have sa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr a_pos).ne'
  rcases div_eq_zero_iff.mp h with h | h
  · exact (mul_eq_zero.mp h).resolve_left K0
  · exact absurd h sa

/-- **Lower bound for the Gamma term** on a pole-null one-parity sine combination with j >= 86. -/
theorem gamma_lower (J : Finset ℕ) (c : ℕ → ℝ) (even : Bool) (hJ : ∀ j ∈ J, 86 ≤ j)
    (hpar : ∀ j ∈ J, j % 2 = if even then 1 else 0)
    (hpole : ∫ x, q J c x * poleFn even x = 0) (B : ℕ → ℝ) (hB : ∀ j ∈ J, 64 ≤ B j) :
    ∑ j ∈ J, c j ^ 2 * (gammaBracket (v j) - tf (v j) ^ 2 * pen (v j) (B j))
      ≤ (1 / (2 * π)) * ∫ r : ℝ, ‖FT (q J c) r‖ ^ 2 * gammaBracket r := by
  set ε : ℝ := if even then -1 else 1 with hεd
  have hε2 : ε ^ 2 = 1 := by rw [hεd]; cases even <;> norm_num
  have hε : ∀ j ∈ J, (-1:ℝ) ^ j = ε := by
    intro j hj
    have h := hpar j hj
    rw [hεd, neg_one_pow_eq_pow_mod_two, h]
    cases even <;> norm_num
  have h1 : ∀ j ∈ J, 1 ≤ j := fun j hj => le_trans (by norm_num) (hJ j hj)
  have row := pole_null J c even hε hεd hpole
  have bb := boundary_bound (p := if even then 1 else 0) (by cases even <;> norm_num) hJ hpar
    hε2 row B hB
  rw [(gamma_sine J c h1 hε hε2).2.2]
  have e : ∑ j ∈ J, c j ^ 2 * (gammaBracket (v j) - tf (v j) ^ 2 * pen (v j) (B j))
      = (∑ j ∈ J, c j ^ 2 * gammaBracket (v j))
        - ∑ j ∈ J, c j ^ 2 * (tf (v j) ^ 2 * pen (v j) (B j)) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [e]
  linarith

end CRALP.Boundary

#print axioms CRALP.Boundary.sum_unimodal
#print axioms CRALP.Boundary.boundary_bound
#print axioms CRALP.Boundary.pole_null
#print axioms CRALP.Boundary.gamma_lower
