import Mathlib
import Assembly
import CoefficientSeries

/-! The Gamma term of the literal form on finite sine combinations of one parity:
the symbol at the mode frequencies minus a nonnegative-weighted boundary series. -/

namespace CRALP.GammaSine

open MeasureTheory Real Filter Topology Finset CRALP.Assembly CRALP.Coefficients
open scoped Real Topology BigOperators FourierTransform

/-! ## Elementary integrals -/

noncomputable def prim (γ w s : ℝ) : ℝ :=
  Real.exp (γ * s) * (γ * Real.sin (w * s) - w * Real.cos (w * s)) / (γ ^ 2 + w ^ 2)

lemma prim_deriv {γ : ℝ} (hγ : γ ≠ 0) (w s : ℝ) :
    HasDerivAt (prim γ w) (Real.exp (γ * s) * Real.sin (w * s)) s := by
  have hD : γ ^ 2 + w ^ 2 ≠ 0 := by
    have : 0 < γ ^ 2 := by positivity
    nlinarith [sq_nonneg w]
  have h1 : HasDerivAt (fun s => Real.exp (γ * s)) (Real.exp (γ * s) * γ) s := by
    simpa using ((hasDerivAt_id s).const_mul γ).exp
  have h2 : HasDerivAt (fun s => Real.sin (w * s)) (Real.cos (w * s) * w) s := by
    simpa using ((hasDerivAt_id s).const_mul w).sin
  have h3 : HasDerivAt (fun s => Real.cos (w * s)) (-Real.sin (w * s) * w) s := by
    simpa using ((hasDerivAt_id s).const_mul w).cos
  have h := (h1.mul ((h2.const_mul γ).sub (h3.const_mul w))).div_const (γ ^ 2 + w ^ 2)
  have e : Real.exp (γ * s) * Real.sin (w * s)
      = (Real.exp (γ * s) * γ * (γ * Real.sin (w * s) - w * Real.cos (w * s))
          + Real.exp (γ * s)
            * (γ * (Real.cos (w * s) * w) - w * (-Real.sin (w * s) * w)))
        / (γ ^ 2 + w ^ 2) := by
    rw [eq_div_iff hD]; ring
  rw [e]
  exact h

lemma int_exp_sin {γ : ℝ} (hγ : γ ≠ 0) (w p q : ℝ) :
    ∫ s in p..q, Real.exp (γ * s) * Real.sin (w * s) = prim γ w q - prim γ w p :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => prim_deriv hγ w s)
    (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- The exponential kernel applied to a sine that vanishes at both ends. -/
lemma conv_sine {β w L t : ℝ} (hβ : 0 < β) (ht0 : 0 ≤ t) (htL : t ≤ L)
    (hs : Real.sin (w * L) = 0) :
    ∫ s in (0:ℝ)..L, Real.sin (w * s) * Real.exp (-β * |t - s|)
      = 2 * β / (β ^ 2 + w ^ 2) * Real.sin (w * t)
        + w / (β ^ 2 + w ^ 2)
          * (Real.exp (-β * t) - Real.cos (w * L) * Real.exp (-β * (L - t))) := by
  have hc : Continuous fun s => Real.sin (w * s) * Real.exp (-β * |t - s|) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := t)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have e1 : ∫ s in (0:ℝ)..t, Real.sin (w * s) * Real.exp (-β * |t - s|)
      = Real.exp (-β * t) * ∫ s in (0:ℝ)..t, Real.exp (β * s) * Real.sin (w * s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs' => ?_
    rw [Set.uIcc_of_le ht0] at hs'
    rw [abs_of_nonneg (by linarith [hs'.2] : 0 ≤ t - s),
      show -β * (t - s) = -β * t + β * s by ring, Real.exp_add]
    ring
  have e2 : ∫ s in t..L, Real.sin (w * s) * Real.exp (-β * |t - s|)
      = Real.exp (β * t) * ∫ s in t..L, Real.exp (-β * s) * Real.sin (w * s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs' => ?_
    rw [Set.uIcc_of_le htL] at hs'
    rw [abs_of_nonpos (by linarith [hs'.1] : t - s ≤ 0),
      show -β * -(t - s) = β * t + -β * s by ring, Real.exp_add]
    ring
  rw [e1, e2, int_exp_sin hβ.ne', int_exp_sin (neg_ne_zero.mpr hβ.ne')]
  have hD : β ^ 2 + w ^ 2 ≠ 0 := by
    have : 0 < β ^ 2 := by positivity
    nlinarith [sq_nonneg w]
  have x1 : Real.exp (-β * t) * Real.exp (β * t) = 1 := by
    rw [← Real.exp_add, show -β * t + β * t = 0 by ring, Real.exp_zero]
  have x3 : Real.exp (-β * (L - t)) = Real.exp (β * t) * Real.exp (-β * L) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold prim
  rw [x3, hs]
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, Real.exp_zero, neg_sq]
  linear_combination (2 * β * Real.sin (w * t) / (β ^ 2 + w ^ 2)) * x1

lemma pair_left {β w L : ℝ} (hβ : 0 < β) (hs : Real.sin (w * L) = 0) :
    ∫ t in (0:ℝ)..L, Real.sin (w * t) * Real.exp (-β * t)
      = w / (β ^ 2 + w ^ 2) * (1 - Real.cos (w * L) * Real.exp (-β * L)) := by
  have e : ∫ t in (0:ℝ)..L, Real.sin (w * t) * Real.exp (-β * t)
      = ∫ t in (0:ℝ)..L, Real.exp (-β * t) * Real.sin (w * t) :=
    intervalIntegral.integral_congr fun t _ => mul_comm _ _
  rw [e, int_exp_sin (neg_ne_zero.mpr hβ.ne')]
  unfold prim
  rw [hs]
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, Real.exp_zero, neg_sq]
  ring

lemma pair_right {β w L : ℝ} (hβ : 0 < β) (hs : Real.sin (w * L) = 0) :
    ∫ t in (0:ℝ)..L, Real.sin (w * t) * Real.exp (-β * (L - t))
      = w / (β ^ 2 + w ^ 2) * (Real.exp (-β * L) - Real.cos (w * L)) := by
  have e : ∫ t in (0:ℝ)..L, Real.sin (w * t) * Real.exp (-β * (L - t))
      = Real.exp (-β * L) * ∫ t in (0:ℝ)..L, Real.exp (β * t) * Real.sin (w * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [show -β * (L - t) = -β * L + β * t by ring, Real.exp_add]
    ring
  have x : Real.exp (-β * L) * Real.exp (β * L) = 1 := by
    rw [← Real.exp_add, show -β * L + β * L = 0 by ring, Real.exp_zero]
  rw [e, int_exp_sin hβ.ne']
  unfold prim
  rw [hs]
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, Real.exp_zero]
  linear_combination (-(w * Real.cos (w * L)) / (β ^ 2 + w ^ 2)) * x

/-! ## Frequencies and orthogonality -/

noncomputable def v (j : ℕ) : ℝ := π * j / (2 * a)

lemma a_pos : 0 < a := by unfold a; norm_num

lemma v_mul (j : ℕ) : v j * (2 * a) = j * π := by
  have := a_pos.ne'
  unfold v; field_simp

lemma sin_v (j : ℕ) : Real.sin (v j * (2 * a)) = 0 := by
  rw [v_mul, Real.sin_nat_mul_pi]

lemma cos_v (j : ℕ) : Real.cos (v j * (2 * a)) = (-1) ^ j := by
  rw [v_mul, Real.cos_nat_mul_pi]

lemma int_cos (m : ℤ) :
    ∫ t in (0:ℝ)..2 * a, Real.cos (m * π / (2 * a) * t) = if m = 0 then 2 * a else 0 := by
  by_cases hm : m = 0
  · simp [hm]
  rw [if_neg hm]
  have hk : (m : ℝ) * π / (2 * a) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by exact_mod_cast hm) Real.pi_ne_zero)
      (mul_ne_zero two_ne_zero a_pos.ne')
  have e : (m : ℝ) * π / (2 * a) * (2 * a) = m * π := by
    have := a_pos.ne'
    field_simp
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hk, integral_cos, e,
    mul_zero, Real.sin_int_mul_pi, Real.sin_zero, sub_zero, smul_zero]

lemma orth {i j : ℕ} (hi : 1 ≤ i) :
    ∫ t in (0:ℝ)..2 * a, Real.sin (v i * t) * Real.sin (v j * t)
      = if i = j then a else 0 := by
  have e : ∀ t, Real.sin (v i * t) * Real.sin (v j * t)
      = (Real.cos (((i:ℤ) - j : ℤ) * π / (2 * a) * t)
          - Real.cos (((i:ℤ) + j : ℤ) * π / (2 * a) * t)) / 2 := by
    intro t
    have h1 : (((i:ℤ) - j : ℤ) : ℝ) * π / (2 * a) * t = v i * t - v j * t := by
      unfold v; push_cast; ring
    have h2 : (((i:ℤ) + j : ℤ) : ℝ) * π / (2 * a) * t = v i * t + v j * t := by
      unfold v; push_cast; ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), int_cos, int_cos]
  have h2 : ((i:ℤ) + j : ℤ) ≠ 0 := by omega
  rw [if_neg h2]
  by_cases h : i = j
  · subst h; simp
  · have h1 : ((i:ℤ) - j : ℤ) ≠ 0 := by omega
    rw [if_neg h1, if_neg h]; simp

/-! ## The sine combination -/

variable (J : Finset ℕ) (c : ℕ → ℝ)

noncomputable def smooth (x : ℝ) : ℝ :=
  ∑ j ∈ J, c j * (Real.sin (v j * (x + a)) / Real.sqrt a)

/-- The finite sine combination, in terms of Assembly's modes. -/
noncomputable def q (x : ℝ) : ℝ := ∑ j ∈ J, c j * mode j x

lemma smooth_cont : Continuous (smooth J c) := by
  unfold smooth; fun_prop

lemma q_eq : q J c = Set.indicator (Set.Icc (-a) a) (smooth J c) := by
  funext x
  unfold q smooth mode
  by_cases h : x ∈ Set.Icc (-a) a
  · simp only [Set.indicator_of_mem h]
    rfl
  · simp only [Set.indicator_of_notMem h, mul_zero, sum_const_zero]

lemma q_integrable : Integrable (q J c) := by
  rw [q_eq]
  exact ((smooth_cont J c).continuousOn.integrableOn_Icc).integrable_indicator measurableSet_Icc

lemma int_q_mul (g : ℝ → ℝ) :
    ∫ x, q J c x * g x = ∫ x in (-a)..a, smooth J c x * g x := by
  have e : (fun x => q J c x * g x)
      = Set.indicator (Set.Icc (-a) a) (fun x => smooth J c x * g x) := by
    funext x
    rw [q_eq]
    by_cases h : x ∈ Set.Icc (-a) a
    · simp only [Set.indicator_of_mem h]
    · simp only [Set.indicator_of_notMem h, zero_mul]
  rw [e, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [a_pos])]

lemma shift (F : ℝ → ℝ) : ∫ x in (-a)..a, F (x + a) = ∫ t in (0:ℝ)..2 * a, F t := by
  rw [intervalIntegral.integral_comp_add_right]
  congr 1 <;> ring

noncomputable def phi (t : ℝ) : ℝ := ∑ j ∈ J, c j * Real.sin (v j * t)

lemma smooth_phi (x : ℝ) : smooth J c x = phi J c (x + a) / Real.sqrt a := by
  unfold smooth phi
  rw [sum_div]
  exact sum_congr rfl fun j _ => by ring

lemma sqrt_a_sq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt a_pos.le

/-- Pairing the combination with a sum of sines, an `L`-periodic exponential, etc. -/
lemma int_phi_mul {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ t in (0:ℝ)..2 * a, phi J c t * g t
      = ∑ i ∈ J, c i * ∫ t in (0:ℝ)..2 * a, Real.sin (v i * t) * g t := by
  unfold phi
  simp_rw [sum_mul, mul_assoc]
  rw [intervalIntegral.integral_finsetSum
    (fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp_rw [intervalIntegral.integral_const_mul]

lemma phi_orth (hJ : ∀ j ∈ J, 1 ≤ j) {i : ℕ} (hi : i ∈ J) :
    ∫ t in (0:ℝ)..2 * a, Real.sin (v i * t) * phi J c t = a * c i := by
  unfold phi
  simp_rw [mul_sum]
  rw [intervalIntegral.integral_finsetSum
    (fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  have e : ∀ j ∈ J, ∫ t in (0:ℝ)..2 * a, Real.sin (v i * t) * (c j * Real.sin (v j * t))
      = if i = j then a * c j else 0 := by
    intro j _
    have : ∫ t in (0:ℝ)..2 * a, Real.sin (v i * t) * (c j * Real.sin (v j * t))
        = c j * ∫ t in (0:ℝ)..2 * a, Real.sin (v i * t) * Real.sin (v j * t) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ => by ring
    rw [this, orth (hJ i hi)]
    split_ifs <;> ring
  rw [sum_congr rfl e, sum_ite_eq, if_pos hi]

/-- Parseval for the finite combination. -/
theorem normSq_q (hJ : ∀ j ∈ J, 1 ≤ j) : normSq (q J c) = ∑ j ∈ J, c j ^ 2 := by
  unfold normSq
  have e : (fun x => q J c x ^ 2) = fun x => q J c x * q J c x := by funext x; ring
  rw [e, int_q_mul]
  have e2 : ∫ x in (-a)..a, smooth J c x * q J c x
      = ∫ x in (-a)..a, phi J c (x + a) * phi J c (x + a) / a := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith [a_pos])] at hx
    rw [q_eq, Set.indicator_of_mem hx, smooth_phi, div_mul_div_comm, sqrt_a_sq]
  have hc : Continuous (phi J c) := by unfold phi; fun_prop
  rw [e2, shift (fun t => phi J c t * phi J c t / a), intervalIntegral.integral_div,
    int_phi_mul J c hc, sum_div]
  refine sum_congr rfl fun i hi => ?_
  rw [phi_orth J c hJ hi, mul_div_assoc, mul_div_cancel_left₀ _ a_pos.ne', sq]

/-! ## The resolvent form on the combination -/

noncomputable def res (β : ℝ) : ℝ :=
  ∫ x, q J c x * ∫ y, q J c y * Real.exp (-β * |x - y|)

noncomputable def bulk (β : ℝ) : ℝ := ∑ j ∈ J, c j ^ 2 * (2 * β / (β ^ 2 + v j ^ 2))

noncomputable def rowSum (β : ℝ) : ℝ := ∑ j ∈ J, c j * (v j / (β ^ 2 + v j ^ 2))

noncomputable def bdry (ε β : ℝ) : ℝ :=
  2 / a * (1 - ε * Real.exp (-β * (2 * a))) * rowSum J c β ^ 2

theorem res_eq (hJ : ∀ j ∈ J, 1 ≤ j) {ε : ℝ} (hε : ∀ j ∈ J, (-1 : ℝ) ^ j = ε)
    (hε2 : ε ^ 2 = 1) {β : ℝ} (hβ : 0 < β) :
    res J c β = bulk J c β + bdry J c ε β := by
  set e := Real.exp (-β * (2 * a)) with he
  have inner : ∀ x ∈ Set.Icc (-a) a,
      ∫ y, q J c y * Real.exp (-β * |x - y|)
        = (∑ j ∈ J, c j * (2 * β / (β ^ 2 + v j ^ 2) * Real.sin (v j * (x + a))
            + v j / (β ^ 2 + v j ^ 2) * (Real.exp (-β * (x + a))
              - ε * Real.exp (-β * (2 * a - (x + a)))))) / Real.sqrt a := by
    intro x hx
    rw [int_q_mul]
    have e1 : ∫ y in (-a)..a, smooth J c y * Real.exp (-β * |x - y|)
        = ∫ y in (-a)..a,
            phi J c (y + a) * Real.exp (-β * |x + a - (y + a)|) / Real.sqrt a := by
      refine intervalIntegral.integral_congr fun y _ => ?_
      rw [smooth_phi, show x + a - (y + a) = x - y by ring]
      ring
    have hc : Continuous fun s => Real.exp (-β * |x + a - s|) := by fun_prop
    rw [e1, shift (fun s => phi J c s * Real.exp (-β * |x + a - s|) / Real.sqrt a),
      intervalIntegral.integral_div, int_phi_mul J c hc]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [conv_sine hβ (by linarith [hx.1]) (by linarith [hx.2]) (sin_v j), cos_v, hε j hj]
  unfold res
  rw [int_q_mul]
  set U : ℝ → ℝ := fun t => ∑ j ∈ J, c j * (2 * β / (β ^ 2 + v j ^ 2) * Real.sin (v j * t)
    + v j / (β ^ 2 + v j ^ 2) * (Real.exp (-β * t) - ε * Real.exp (-β * (2 * a - t)))) with hU
  have e1 : ∫ x in (-a)..a, smooth J c x * ∫ y, q J c y * Real.exp (-β * |x - y|)
      = ∫ x in (-a)..a, phi J c (x + a) * U (x + a) / a := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith [a_pos])] at hx
    rw [inner x hx, smooth_phi, div_mul_div_comm, sqrt_a_sq]
    try rfl
  have hUc : Continuous U := by rw [hU]; fun_prop
  rw [e1, shift (fun t => phi J c t * U t / a), intervalIntegral.integral_div,
    int_phi_mul J c hUc]
  have K : ∀ i ∈ J, ∫ t in (0:ℝ)..2 * a, Real.sin (v i * t) * U t
      = 2 * β / (β ^ 2 + v i ^ 2) * (a * c i)
        + (v i / (β ^ 2 + v i ^ 2)) * (2 * (1 - ε * e)) * rowSum J c β := by
    intro i hi
    have hsplit : ∀ t, Real.sin (v i * t) * U t
        = (∑ j ∈ J, 2 * β / (β ^ 2 + v j ^ 2) * (Real.sin (v i * t) * (c j * Real.sin (v j * t))))
          + rowSum J c β * (Real.sin (v i * t) * Real.exp (-β * t))
          - ε * rowSum J c β * (Real.sin (v i * t) * Real.exp (-β * (2 * a - t))) := by
      intro t
      have r : rowSum J c β = ∑ j ∈ J, c j * (v j / (β ^ 2 + v j ^ 2)) := rfl
      simp only [hU]
      rw [r]
      simp only [mul_sum, sum_mul]
      rw [← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    simp_rw [hsplit]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_finsetSum
        (fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      pair_left hβ (sin_v i), pair_right hβ (sin_v i), cos_v, hε i hi, ← he]
    have diag : ∑ j ∈ J, ∫ t in (0:ℝ)..2 * a,
          2 * β / (β ^ 2 + v j ^ 2) * (Real.sin (v i * t) * (c j * Real.sin (v j * t)))
        = 2 * β / (β ^ 2 + v i ^ 2) * (a * c i) := by
      have t1 : ∀ j ∈ J, ∫ t in (0:ℝ)..2 * a,
            2 * β / (β ^ 2 + v j ^ 2) * (Real.sin (v i * t) * (c j * Real.sin (v j * t)))
          = if i = j then 2 * β / (β ^ 2 + v j ^ 2) * (a * c j) else 0 := by
        intro j _
        have : ∫ t in (0:ℝ)..2 * a,
              2 * β / (β ^ 2 + v j ^ 2) * (Real.sin (v i * t) * (c j * Real.sin (v j * t)))
            = 2 * β / (β ^ 2 + v j ^ 2) * c j
              * ∫ t in (0:ℝ)..2 * a, Real.sin (v i * t) * Real.sin (v j * t) := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun t _ => by ring
        rw [this, orth (hJ i hi)]
        split_ifs <;> ring
      rw [sum_congr rfl t1, sum_ite_eq, if_pos hi]
    rw [diag]
    linear_combination (v i / (β ^ 2 + v i ^ 2) * rowSum J c β) * hε2
  have r : rowSum J c β = ∑ i ∈ J, c i * (v i / (β ^ 2 + v i ^ 2)) := rfl
  have total : ∑ i ∈ J, c i * (2 * β / (β ^ 2 + v i ^ 2) * (a * c i)
        + v i / (β ^ 2 + v i ^ 2) * (2 * (1 - ε * e)) * rowSum J c β)
      = a * bulk J c β + 2 * (1 - ε * e) * rowSum J c β ^ 2 := by
    have s1 : a * bulk J c β = ∑ i ∈ J, c i * (2 * β / (β ^ 2 + v i ^ 2) * (a * c i)) := by
      unfold bulk
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      ring
    have s2 : 2 * (1 - ε * e) * rowSum J c β ^ 2
        = ∑ i ∈ J, c i * (v i / (β ^ 2 + v i ^ 2) * (2 * (1 - ε * e)) * rowSum J c β) := by
      have h : ∑ i ∈ J, c i * (v i / (β ^ 2 + v i ^ 2) * (2 * (1 - ε * e)) * rowSum J c β)
          = (∑ i ∈ J, c i * (v i / (β ^ 2 + v i ^ 2))) * (2 * (1 - ε * e) * rowSum J c β) := by
        rw [sum_mul]
        exact sum_congr rfl fun i _ => by ring
      rw [h, ← r]
      ring
    rw [s1, s2, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have total' : ∑ i ∈ J, c i * (∫ t in (0:ℝ)..2 * a, Real.sin (v i * t) * U t)
      = a * bulk J c β + 2 * (1 - ε * e) * rowSum J c β ^ 2 := by
    rw [← total]
    exact sum_congr rfl fun i hi => by rw [K i hi]
  rw [total']
  unfold bdry
  rw [← he]
  have := a_pos.ne'
  field_simp
  try ring

/-! ## Fourier side -/

noncomputable def lor (β r : ℝ) : ℝ := 2 * β / (β ^ 2 + r ^ 2)

lemma lor_nonneg {β : ℝ} (hβ : 0 < β) (r : ℝ) : 0 ≤ lor β r :=
  div_nonneg (by linarith) (by positivity)

lemma lor_integrable {β : ℝ} (hβ : 0 < β) : Integrable (lor β) := by
  have h := integrable_inv_one_add_sq.const_mul (2 * β * max 1 (1 / β ^ 2))
  have hc : Continuous (lor β) := by
    unfold lor
    exact continuous_const.div (by fun_prop) (fun r => by positivity)
  refine Integrable.mono' h hc.aestronglyMeasurable (Eventually.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (lor_nonneg hβ r)]
  unfold lor
  have hD : 0 < β ^ 2 + r ^ 2 := by positivity
  have hm : 1 + r ^ 2 ≤ max 1 (1 / β ^ 2) * (β ^ 2 + r ^ 2) := by
    have h1 : 1 ≤ max 1 (1 / β ^ 2) * β ^ 2 := by
      have := mul_le_mul_of_nonneg_right (le_max_right 1 (1 / β ^ 2)) (sq_nonneg β)
      rwa [one_div_mul_cancel (by positivity)] at this
    have h2 : r ^ 2 ≤ max 1 (1 / β ^ 2) * r ^ 2 := by
      have := mul_le_mul_of_nonneg_right (le_max_left 1 (1 / β ^ 2)) (sq_nonneg r)
      rwa [one_mul] at this
    nlinarith
  rw [← div_eq_mul_inv, div_le_div_iff₀ hD (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hm (by linarith : (0:ℝ) ≤ 2 * β)]

lemma exp_fourier {β : ℝ} (hβ : 0 < β) (s : ℝ) :
    ∫ x : ℝ, Complex.exp (Complex.I * s * x) * (Real.exp (-β * |x|) : ℂ) = (lor β s : ℂ) := by
  have hp : (0:ℝ) < ((β : ℂ) + Complex.I * s).re := by simpa using hβ
  have hn : (-(β : ℂ) + Complex.I * s).re < 0 := by simpa using hβ
  have l : Set.EqOn (fun x : ℝ => Complex.exp (((β : ℂ) + Complex.I * s) * x))
      (fun x : ℝ => Complex.exp (Complex.I * s * x) * (Real.exp (-β * |x|) : ℂ))
      (Set.Iic 0) := by
    intro x hx
    simp only
    rw [abs_of_nonpos hx, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have r : Set.EqOn (fun x : ℝ => Complex.exp ((-(β : ℂ) + Complex.I * s) * x))
      (fun x : ℝ => Complex.exp (Complex.I * s * x) * (Real.exp (-β * |x|) : ℂ))
      (Set.Ioi 0) := by
    intro x hx
    simp only
    rw [abs_of_pos hx, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have il := (integrableOn_exp_mul_complex_Iic hp 0).congr_fun l measurableSet_Iic
  have ir := (integrableOn_exp_mul_complex_Ioi hn 0).congr_fun r measurableSet_Ioi
  rw [← intervalIntegral.integral_Iic_add_Ioi il ir,
    ← setIntegral_congr_fun measurableSet_Iic l, ← setIntegral_congr_fun measurableSet_Ioi r,
    integral_exp_mul_complex_Iic hp, integral_exp_mul_complex_Ioi hn]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have h1 : (β : ℂ) + Complex.I * s ≠ 0 := by
    intro h; rw [h] at hp; simp at hp
  have h2 : -(β : ℂ) + Complex.I * s ≠ 0 := by
    intro h; rw [h] at hn; simp at hn
  have h3 : (β : ℂ) ^ 2 + (s : ℂ) ^ 2 ≠ 0 := by
    have : (0:ℝ) < β ^ 2 + s ^ 2 := by positivity
    exact_mod_cast this.ne'
  unfold lor
  push_cast
  rw [div_add_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) h3]
  linear_combination (-2 * (β : ℂ) * (s : ℂ) ^ 2) * Complex.I_sq

lemma lor_fourier {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    ∫ r : ℝ, Complex.exp (Complex.I * r * t) * (lor β r : ℂ)
      = ((2 * π * Real.exp (-β * |t|) : ℝ) : ℂ) := by
  set h : ℝ → ℂ := fun x => (Real.exp (-β * |x|) : ℂ) with hh
  have hcont : Continuous h := by rw [hh]; fun_prop
  have hint : Integrable h := by
    have l : IntegrableOn h (Set.Iic 0) := by
      refine ((integrableOn_exp_mul_Iic hβ 0).ofReal).congr_fun (fun x hx => ?_) measurableSet_Iic
      show ((Real.exp (β * x) : ℝ) : ℂ) = (Real.exp (-β * |x|) : ℂ)
      rw [abs_of_nonpos hx]; congr 2; ring
    have r : IntegrableOn h (Set.Ioi 0) := by
      refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hβ) 0).ofReal).congr_fun
        (fun x hx => ?_) measurableSet_Ioi
      show ((Real.exp (-β * x) : ℝ) : ℂ) = (Real.exp (-β * |x|) : ℂ)
      rw [abs_of_pos hx]
    have := l.union r
    rwa [Set.Iic_union_Ioi, integrableOn_univ] at this
  have hF : 𝓕 h = fun w => (lor β (2 * π * w) : ℂ) := by
    funext w
    rw [Real.fourier_real_eq_integral_exp_smul]
    have e : lor β (2 * π * w) = lor β (-(2 * π * w)) := by unfold lor; rw [neg_sq]
    rw [e, ← exp_fourier hβ]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hh, smul_eq_mul]
    congr 2; push_cast; ring
  have hFi : Integrable (𝓕 h) := by
    rw [hF]
    exact ((lor_integrable hβ).comp_mul_left' (by positivity : (2 * π) ≠ 0)).ofReal
  have inv := congrFun (hcont.fourierInv_fourier_eq hint hFi) t
  rw [Real.fourierInv_eq', hF] at inv
  have e : (∫ w : ℝ, Complex.exp (↑(2 * π * inner ℝ w t) * Complex.I)
        • (lor β (2 * π * w) : ℂ))
      = ∫ w : ℝ, (fun r : ℝ => Complex.exp (Complex.I * r * t) * (lor β r : ℂ))
          (2 * π * w) := by
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    congr 2; push_cast; ring
  rw [e, Measure.integral_comp_mul_left
    (fun r : ℝ => Complex.exp (Complex.I * r * t) * (lor β r : ℂ)),
    abs_of_pos (by positivity : (0:ℝ) < (2 * π)⁻¹), Complex.real_smul] at inv
  have h2 : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π) ≠ 0)
  have := congrArg (fun z => ((2 * π : ℝ) : ℂ) * z) inv
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity : (2 * π) ≠ 0),
    Complex.ofReal_one, one_mul] at this
  rw [this, hh]
  push_cast
  ring

lemma FT_ofReal_int (r : ℝ) :
    Integrable fun u : ℝ => (q J c u : ℂ) * Complex.exp (Complex.I * r * u) := by
  refine Integrable.mono' (q_integrable J c).norm
    ((q_integrable J c).ofReal.aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by fun_prop))) (Eventually.of_forall fun u => ?_)
  rw [norm_mul, Complex.norm_real,
    show Complex.I * r * u = ((r * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

lemma normSq_FT (r : ℝ) :
    ((‖FT (q J c) r‖ ^ 2 : ℝ) : ℂ)
      = ∫ p : ℝ × ℝ, ((q J c p.1 * q J c p.2 : ℝ) : ℂ)
          * Complex.exp (Complex.I * r * ((p.1 - p.2 : ℝ) : ℂ)) := by
  have hc : (starRingEnd ℂ) (FT (q J c) r)
      = ∫ u : ℝ, (q J c u : ℂ) * Complex.exp (-(Complex.I * r * u)) := by
    unfold FT
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
    congr 2; ring
  rw [Complex.ofReal_pow, ← Complex.mul_conj', hc]
  unfold FT
  rw [← integral_prod_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  rw [Complex.ofReal_mul, show Complex.I * r * ((p.1 - p.2 : ℝ) : ℂ)
      = Complex.I * r * p.1 + -(Complex.I * r * p.2) by push_cast; ring, Complex.exp_add]
  ring

lemma FT_cont : Continuous fun r : ℝ => ‖FT (q J c) r‖ ^ 2 := by
  have h : Continuous fun r : ℝ => FT (q J c) r := by
    unfold FT
    refine continuous_of_dominated (bound := fun u => ‖q J c u‖)
      (fun r => (FT_ofReal_int J c r).aestronglyMeasurable)
      (fun r => Eventually.of_forall fun u => ?_) (q_integrable J c).norm
      (Eventually.of_forall fun u => by fun_prop)
    rw [norm_mul, Complex.norm_real,
      show Complex.I * r * u = ((r * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  exact (h.norm).pow 2

lemma FT_bound (r : ℝ) : ‖FT (q J c) r‖ ≤ ∫ u, ‖q J c u‖ := by
  unfold FT
  refine norm_integral_le_of_norm_le (q_integrable J c).norm
    (Eventually.of_forall fun u => le_of_eq ?_)
  rw [norm_mul, Complex.norm_real,
    show Complex.I * r * u = ((r * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

lemma lor_FT_integrable {β : ℝ} (hβ : 0 < β) :
    Integrable fun r => lor β r * ‖FT (q J c) r‖ ^ 2 := by
  refine Integrable.mono' ((lor_integrable hβ).mul_const ((∫ u, ‖q J c u‖) ^ 2))
    ((lor_integrable hβ).aestronglyMeasurable.mul (FT_cont J c).aestronglyMeasurable)
    (Eventually.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (lor_nonneg hβ r) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (FT_bound J c r) 2) (lor_nonneg hβ r)

lemma lor_FT {β : ℝ} (hβ : 0 < β) :
    ∫ r, lor β r * ‖FT (q J c) r‖ ^ 2 = 2 * π * res J c β := by
  set F : ℝ → ℝ × ℝ → ℂ := fun r p => (lor β r : ℂ) * (((q J c p.1 * q J c p.2 : ℝ) : ℂ)
    * Complex.exp (Complex.I * r * ((p.1 - p.2 : ℝ) : ℂ))) with hF
  have qq : Integrable (fun p : ℝ × ℝ => q J c p.1 * q J c p.2) (volume.prod volume) :=
    (q_integrable J c).mul_prod (q_integrable J c)
  have joint : Integrable (Function.uncurry F) (volume.prod (volume.prod volume)) := by
    have dom := (lor_integrable hβ).mul_prod qq.norm
    refine Integrable.mono' dom ?_ (Eventually.of_forall fun z => le_of_eq ?_)
    · have m1 : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) => (lor β z.1 : ℂ))
          (volume.prod (volume.prod volume)) :=
        (lor_integrable hβ).ofReal.aestronglyMeasurable.comp_fst
      have m2 : AEStronglyMeasurable
          (fun z : ℝ × (ℝ × ℝ) => ((q J c z.2.1 * q J c z.2.2 : ℝ) : ℂ))
          (volume.prod (volume.prod volume)) :=
        qq.ofReal.aestronglyMeasurable.comp_snd
      have m3 : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) =>
          Complex.exp (Complex.I * z.1 * ((z.2.1 - z.2.2 : ℝ) : ℂ)))
          (volume.prod (volume.prod volume)) :=
        Continuous.aestronglyMeasurable (by fun_prop)
      exact m1.mul (m2.mul m3)
    · simp only [Function.uncurry, hF]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        show Complex.I * z.1 * ((z.2.1 - z.2.2 : ℝ) : ℂ)
          = ((z.1 * (z.2.1 - z.2.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg (lor_nonneg hβ _)]
  have swap := integral_integral_swap joint
  have L : ∀ r, ∫ p, F r p ∂(volume.prod volume) = ((lor β r * ‖FT (q J c) r‖ ^ 2 : ℝ) : ℂ) := by
    intro r
    rw [Complex.ofReal_mul, normSq_FT, ← integral_const_mul]
    rfl
  have R : ∀ p : ℝ × ℝ, ∫ r, F r p
      = ((2 * π * (q J c p.1 * q J c p.2 * Real.exp (-β * |p.1 - p.2|)) : ℝ) : ℂ) := by
    intro p
    have : ∫ r, F r p = ((q J c p.1 * q J c p.2 : ℝ) : ℂ)
        * ∫ r : ℝ, Complex.exp (Complex.I * r * ((p.1 - p.2 : ℝ) : ℂ)) * (lor β r : ℂ) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun r => by simp only [hF]; ring)
    rw [this, lor_fourier hβ]
    push_cast; ring
  simp_rw [L, R] at swap
  rw [integral_complex_ofReal, integral_complex_ofReal, Complex.ofReal_inj] at swap
  have ei : Integrable (fun p : ℝ × ℝ =>
      q J c p.1 * q J c p.2 * Real.exp (-β * |p.1 - p.2|)) (volume.prod volume) := by
    refine Integrable.mono' qq.norm (qq.aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by fun_prop))) (Eventually.of_forall fun p => ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)
    have := mul_nonneg hβ.le (abs_nonneg (p.1 - p.2))
    linarith
  rw [swap, integral_const_mul]
  congr 1
  refine (integral_prod _ ei).trans ?_
  unfold res
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => by ring)

/-! ## Plancherel for the combination -/

lemma rowSum_bound {β : ℝ} (hβ : 0 < β) :
    rowSum J c β ^ 2 ≤ (∑ j ∈ J, |c j| * v j) ^ 2 / β ^ 4 := by
  have hv : ∀ j, 0 ≤ v j := fun j => by
    unfold v
    exact div_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg j)) (by linarith [a_pos])
  have h : |rowSum J c β| ≤ (∑ j ∈ J, |c j| * v j) / β ^ 2 := by
    unfold rowSum
    rw [sum_div]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (div_nonneg (hv j) (by positivity)), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (hv j) (by positivity)
      (le_add_of_nonneg_right (sq_nonneg _))) (abs_nonneg _)
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, div_pow, ← pow_mul] at h2
  exact h2

lemma bdry_bound {ε β : ℝ} (hε2 : ε ^ 2 = 1) (hβ : 0 < β) :
    |bdry J c ε β| ≤ 4 / a * ((∑ j ∈ J, |c j| * v j) ^ 2 / β ^ 4) := by
  have he1 : Real.exp (-β * (2 * a)) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have := mul_pos hβ a_pos
    linarith
  have he0 := Real.exp_pos (-β * (2 * a))
  have hε : -1 ≤ ε ∧ ε ≤ 1 := by constructor <;> nlinarith
  have h1 : |1 - ε * Real.exp (-β * (2 * a))| ≤ 2 := by
    rw [abs_le]; constructor <;> nlinarith [hε.1, hε.2]
  unfold bdry
  rw [abs_mul, abs_mul, abs_of_pos (div_pos two_pos a_pos), abs_of_nonneg (sq_nonneg (rowSum J c β))]
  have := mul_le_mul (mul_le_mul_of_nonneg_left h1 (div_pos two_pos a_pos).le)
    (rowSum_bound J c hβ) (sq_nonneg _) (mul_nonneg (div_pos two_pos a_pos).le two_pos.le)
  refine this.trans (le_of_eq ?_)
  ring

theorem plancherel (hJ : ∀ j ∈ J, 1 ≤ j) {ε : ℝ} (hε : ∀ j ∈ J, (-1 : ℝ) ^ j = ε)
    (hε2 : ε ^ 2 = 1) :
    Integrable (fun r : ℝ => ‖FT (q J c) r‖ ^ 2) ∧
      ∫ r : ℝ, ‖FT (q J c) r‖ ^ 2 = 2 * π * ∑ j ∈ J, c j ^ 2 := by
  set S := ∑ j ∈ J, c j ^ 2 with hS
  set b : ℕ → ℝ := fun n => (n : ℝ) + 1 with hb
  have bpos : ∀ n, 0 < b n := fun n => by positivity
  set g : ℕ → ℝ → ℝ := fun n r => b n / 2 * (lor (b n) r * ‖FT (q J c) r‖ ^ 2) with hg
  have gi : ∀ n, Integrable (g n) := fun n => (lor_FT_integrable J c (bpos n)).const_mul _
  have g0 : ∀ n r, 0 ≤ g n r := fun n r =>
    mul_nonneg (by linarith [bpos n]) (mul_nonneg (lor_nonneg (bpos n) r) (sq_nonneg _))
  have gform : ∀ n r, g n r = (1 - r ^ 2 / (b n ^ 2 + r ^ 2)) * ‖FT (q J c) r‖ ^ 2 := by
    intro n r
    have : b n ^ 2 + r ^ 2 ≠ 0 := by have := bpos n; positivity
    simp only [hg, lor]
    field_simp
    ring
  have gmono : ∀ r : ℝ, Monotone fun n => g n r := by
    intro r n m h
    simp only [gform]
    refine mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ _) (sq_nonneg _)
    have hbm : b n ≤ b m := by simp only [hb]; exact_mod_cast Nat.succ_le_succ h
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by have := bpos n; positivity)
      (add_le_add (pow_le_pow_left₀ (bpos n).le hbm 2) le_rfl)
  have binf : Tendsto b atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have binv : Tendsto (fun n => (b n)⁻¹) atTop (𝓝 0) := binf.inv_tendsto_atTop
  have glim : ∀ r : ℝ, Tendsto (fun n => g n r) atTop (𝓝 (‖FT (q J c) r‖ ^ 2)) := by
    intro r
    simp only [gform]
    have h0 : Tendsto (fun n => r ^ 2 / (b n ^ 2 + r ^ 2)) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_right _ _
        ((tendsto_pow_atTop (two_ne_zero)).comp binf)).const_div_atTop _
    simpa using (h0.const_sub 1).mul_const (‖FT (q J c) r‖ ^ 2)
  have gint : ∀ n, ∫ r : ℝ, g n r = π * (b n * bulk J c (b n) + b n * bdry J c ε (b n)) := by
    intro n
    simp only [hg]
    rw [integral_const_mul, lor_FT J c (bpos n), res_eq J c hJ hε hε2 (bpos n)]
    ring
  have l1 : Tendsto (fun n => b n * bulk J c (b n)) atTop (𝓝 (2 * S)) := by
    have e : ∀ n, b n * bulk J c (b n)
        = ∑ j ∈ J, c j ^ 2 * (2 / (1 + (v j * (b n)⁻¹) ^ 2)) := by
      intro n
      unfold bulk
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have h1 := (bpos n).ne'
      have h2 : b n ^ 2 + v j ^ 2 ≠ 0 := by have := bpos n; positivity
      field_simp
      try ring
    simp only [e]
    have : (2 * S) = ∑ j ∈ J, c j ^ 2 * (2 / (1 + (v j * 0) ^ 2)) := by
      rw [hS, mul_sum]
      exact sum_congr rfl fun j _ => by norm_num [mul_comm]
    rw [this]
    refine tendsto_finsetSum _ fun j _ => ?_
    refine (Tendsto.div tendsto_const_nhds ?_ (by norm_num)).const_mul _
    exact (((binv.const_mul (v j)).pow 2).const_add 1)
  have l2 : Tendsto (fun n => b n * bdry J c ε (b n)) atTop (𝓝 0) := by
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (∑ j ∈ J, |c j| * v j) ^ 2 := ⟨_, rfl⟩
    have M0 : 0 ≤ M := by rw [hM]; exact sq_nonneg _
    have hbound : ∀ n, ‖b n * bdry J c ε (b n)‖ ≤ 4 / a * M * (b n)⁻¹ := by
      intro n
      have h1 : 1 ≤ b n := by simp only [hb]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have h := mul_le_mul_of_nonneg_left (bdry_bound J c hε2 (bpos n)) (bpos n).le
      rw [← hM] at h
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (bpos n)]
      refine h.trans ?_
      have e : b n * (4 / a * (M / b n ^ 4)) = 4 / a * M * (b n ^ 3)⁻¹ := by
        have := (bpos n).ne'
        field_simp
        try ring
      rw [e]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (bpos n) ?_)
        (mul_nonneg (div_nonneg (by norm_num) a_pos.le) M0)
      exact le_self_pow₀ h1 (by norm_num)
    refine squeeze_zero_norm hbound ?_
    simpa using binv.const_mul (4 / a * M)
  have lim : Tendsto (fun n => ∫ r : ℝ, g n r) atTop (𝓝 (2 * π * S)) := by
    simp only [gint]
    have := (l1.add l2).const_mul π
    rwa [add_zero, show π * (2 * S) = 2 * π * S by ring] at this
  have mct : Tendsto (fun n => ∫⁻ r : ℝ, ENNReal.ofReal (g n r)) atTop
      (𝓝 (∫⁻ r : ℝ, ENNReal.ofReal (‖FT (q J c) r‖ ^ 2))) :=
    lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (gi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      (Eventually.of_forall fun r n m h => ENNReal.ofReal_le_ofReal (gmono r h))
      (Eventually.of_forall fun r : ℝ => ENNReal.tendsto_ofReal (glim r))
  have conv : ∀ n, ∫⁻ r : ℝ, ENNReal.ofReal (g n r) = ENNReal.ofReal (∫ r : ℝ, g n r) := fun n =>
    (ofReal_integral_eq_lintegral_ofReal (gi n) (Eventually.of_forall (g0 n))).symm
  simp only [conv] at mct
  have val := tendsto_nhds_unique mct (ENNReal.tendsto_ofReal lim)
  have hm := (FT_cont J c).aestronglyMeasurable (μ := volume)
  have hnn : 0 ≤ᵐ[volume] fun r : ℝ => ‖FT (q J c) r‖ ^ 2 :=
    Eventually.of_forall fun r : ℝ => sq_nonneg _
  have fin : Integrable (fun r : ℝ => ‖FT (q J c) r‖ ^ 2) := by
    refine (lintegral_ofReal_ne_top_iff_integrable hm hnn).mp ?_
    rw [val]; exact ENNReal.ofReal_ne_top
  refine ⟨fin, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm, val, ENNReal.toReal_ofReal]
  exact mul_nonneg (by positivity) (sum_nonneg fun j _ => sq_nonneg _)

/-! ## The identity -/

lemma gammaBracket_eq (r : ℝ) :
    gammaBracket r = (Complex.digamma (zv r)).re - Real.log π := by
  have : (1/4 + Complex.I * (r : ℂ) / 2) = zv r := by
    unfold zv; push_cast; ring
  unfold gammaBracket
  rw [this]

/-- **Gamma term on finite sine combinations of one parity.** -/
theorem gamma_sine (hJ : ∀ j ∈ J, 1 ≤ j) {ε : ℝ} (hε : ∀ j ∈ J, (-1 : ℝ) ^ j = ε)
    (hε2 : ε ^ 2 = 1) :
    Integrable (fun r : ℝ => ‖FT (q J c) r‖ ^ 2 * gammaBracket r) ∧
    Summable (fun m => bdry J c ε (bm m)) ∧
    (1 / (2 * π)) * ∫ r : ℝ, ‖FT (q J c) r‖ ^ 2 * gammaBracket r
      = (∑ j ∈ J, c j ^ 2 * gammaBracket (v j)) - ∑' m, bdry J c ε (bm m) := by
  obtain ⟨P1, P2⟩ := plancherel J c hJ hε hε2
  set S := ∑ j ∈ J, c j ^ 2 with hS
  set t : ℕ → ℝ → ℝ := fun m r => 2 / bm m * ‖FT (q J c) r‖ ^ 2 - lor (bm m) r * ‖FT (q J c) r‖ ^ 2 with ht
  have teq : ∀ m r, t m r = ‖FT (q J c) r‖ ^ 2 * (2 * r ^ 2 / (bm m * (bm m ^ 2 + r ^ 2))) := by
    intro m r
    have h1 := (bm_pos m).ne'
    have h2 := (den_pos r m).ne'
    simp only [ht, lor]
    field_simp
    ring
  have t0 : ∀ m r, 0 ≤ t m r := by
    intro m r
    rw [teq]
    exact mul_nonneg (sq_nonneg _)
      (div_nonneg (by positivity) (mul_pos (bm_pos m) (den_pos r m)).le)
  have tsum_r : ∀ r : ℝ, HasSum (fun m => t m r) (‖FT (q J c) r‖ ^ 2 * ((Complex.digamma (zv r)).re - (Complex.digamma x0).re)) := by
    intro r
    simp only [teq]
    exact (symbol_series r).mul_left (‖FT (q J c) r‖ ^ 2)
  have ti : ∀ m, Integrable (t m) := fun m =>
    (P1.const_mul _).sub (lor_FT_integrable J c (bm_pos m))
  set I : ℕ → ℝ := fun m => 2 * π * ((∑ j ∈ J, c j ^ 2
      * (2 * v j ^ 2 / (bm m * (bm m ^ 2 + v j ^ 2)))) - bdry J c ε (bm m)) with hI
  have tint : ∀ m, ∫ r : ℝ, t m r = I m := by
    intro m
    simp only [ht]
    rw [integral_sub (P1.const_mul _) (lor_FT_integrable J c (bm_pos m)), integral_const_mul,
      lor_FT J c (bm_pos m), res_eq J c hJ hε hε2 (bm_pos m), P2]
    have e : (∑ j ∈ J, c j ^ 2 * (2 * v j ^ 2 / (bm m * (bm m ^ 2 + v j ^ 2))))
        = 2 / bm m * S - bulk J c (bm m) := by
      unfold bulk
      rw [hS, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      have h1 := (bm_pos m).ne'
      have h2 := (den_pos (v j) m).ne'
      field_simp
      ring
    simp only [hI, e]
    ring
  have sdiag : HasSum (fun m => ∑ j ∈ J, c j ^ 2
        * (2 * v j ^ 2 / (bm m * (bm m ^ 2 + v j ^ 2))))
      (∑ j ∈ J, c j ^ 2 * ((Complex.digamma (zv (v j))).re - (Complex.digamma x0).re)) :=
    hasSum_sum fun j _ => (symbol_series (v j)).mul_left _
  have sbd : Summable (fun m => bdry J c ε (bm m)) := by
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (∑ j ∈ J, |c j| * v j) ^ 2 := ⟨_, rfl⟩
    have M0 : 0 ≤ M := by rw [hM]; exact sq_nonneg _
    refine Summable.of_norm_bounded (summable_bm.mul_left (16 / a * M)) (fun m => ?_)
    rw [Real.norm_eq_abs]
    have hh := bdry_bound J c hε2 (bm_pos m)
    rw [← hM] at hh
    refine hh.trans ?_
    have hb := bm_pos m
    have h4 : 1 / bm m ^ 4 ≤ 4 * (1 / bm m ^ 2) := by
      have h2 : 1 / 4 ≤ bm m ^ 2 := by nlinarith [bm_ge m]
      have e : 4 * (1 / bm m ^ 2) = 1 / (bm m ^ 2 / 4) := by
        have := hb.ne'
        field_simp
      rw [e]
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (bm m))]
    have h := mul_le_mul_of_nonneg_left h4
      (mul_nonneg (div_nonneg (by norm_num : (0:ℝ) ≤ 4) a_pos.le) M0)
    calc 4 / a * (M / bm m ^ 4) = 4 / a * M * (1 / bm m ^ 4) := by ring
      _ ≤ 4 / a * M * (4 * (1 / bm m ^ 2)) := h
      _ = 16 / a * M * (1 / bm m ^ 2) := by ring
  have sI : HasSum I (2 * π * ((∑ j ∈ J, c j ^ 2 * ((Complex.digamma (zv (v j))).re - (Complex.digamma x0).re)) - ∑' m, bdry J c ε (bm m))) :=
    (sdiag.sub sbd.hasSum).mul_left (2 * π)
  have normt : ∀ m, ∫ r : ℝ, ‖t m r‖ = I m := by
    intro m
    rw [← tint]
    exact integral_congr_ae (Eventually.of_forall fun r : ℝ => Real.norm_of_nonneg (t0 m r))
  have hs := hasSum_integral_of_summable_integral_norm ti
    (by simp only [normt]; exact sI.summable)
  simp only [tint] at hs
  have tsumfun : (fun r : ℝ => ∑' m, t m r) = fun r : ℝ => ‖FT (q J c) r‖ ^ 2 * ((Complex.digamma (zv r)).re - (Complex.digamma x0).re) :=
    funext fun r : ℝ => (tsum_r r).tsum_eq
  rw [tsumfun] at hs
  have value : ∫ r : ℝ, ‖FT (q J c) r‖ ^ 2 * ((Complex.digamma (zv r)).re - (Complex.digamma x0).re)
      = 2 * π * ((∑ j ∈ J, c j ^ 2 * ((Complex.digamma (zv (v j))).re - (Complex.digamma x0).re)) - ∑' m, bdry J c ε (bm m)) := hs.unique sI
  have σ0 : ∀ r : ℝ, 0 ≤ ‖FT (q J c) r‖ ^ 2 * ((Complex.digamma (zv r)).re - (Complex.digamma x0).re) := fun r : ℝ => by
    rw [← (tsum_r r).tsum_eq]; exact tsum_nonneg (fun m => t0 m r)
  have hm : AEStronglyMeasurable (fun r : ℝ => ‖FT (q J c) r‖ ^ 2 * ((Complex.digamma (zv r)).re - (Complex.digamma x0).re)) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n r => ∑ m ∈ range n, t m r)
      (fun n => (integrable_finsetSum _ fun m _ => ti m).aestronglyMeasurable)
      (Eventually.of_forall fun r : ℝ => (tsum_r r).tendsto_sum_nat)
  have σi : Integrable (fun r : ℝ => ‖FT (q J c) r‖ ^ 2 * ((Complex.digamma (zv r)).re - (Complex.digamma x0).re)) := by
    refine (lintegral_ofReal_ne_top_iff_integrable hm (Eventually.of_forall σ0)).mp ?_
    have e : ∀ r : ℝ, ENNReal.ofReal (‖FT (q J c) r‖ ^ 2 * ((Complex.digamma (zv r)).re - (Complex.digamma x0).re)) = ∑' m, ENNReal.ofReal (t m r) := by
      intro r
      rw [← (tsum_r r).tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun m => t0 m r) (tsum_r r).summable]
    simp only [e]
    rw [lintegral_tsum (fun m => (ti m).aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
    have e2 : ∀ m, ∫⁻ r : ℝ, ENNReal.ofReal (t m r) = ENNReal.ofReal (I m) := by
      intro m
      rw [← tint, ofReal_integral_eq_lintegral_ofReal (ti m) (Eventually.of_forall (t0 m))]
    have I0 : ∀ m, 0 ≤ I m := fun m => by
      rw [← tint]; exact integral_nonneg (t0 m)
    simp only [e2]
    rw [← ENNReal.ofReal_tsum_of_nonneg I0 sI.summable]
    exact ENNReal.ofReal_ne_top
  have hsp : (fun r : ℝ => ‖FT (q J c) r‖ ^ 2 * gammaBracket r)
      = fun r : ℝ => ‖FT (q J c) r‖ ^ 2 * ((Complex.digamma (zv r)).re - (Complex.digamma x0).re) + ((Complex.digamma x0).re - Real.log π) * ‖FT (q J c) r‖ ^ 2 := by
    funext r
    rw [gammaBracket_eq]
    ring
  have full : Integrable (fun r : ℝ => ‖FT (q J c) r‖ ^ 2 * gammaBracket r) := by
    rw [hsp]; exact σi.add (P1.const_mul _)
  refine ⟨full, sbd, ?_⟩
  rw [hsp, integral_add σi (P1.const_mul _), integral_const_mul, value, P2]
  have e : (∑ j ∈ J, c j ^ 2 * gammaBracket (v j))
      = (∑ j ∈ J, c j ^ 2 * ((Complex.digamma (zv (v j))).re - (Complex.digamma x0).re)) + ((Complex.digamma x0).re - Real.log π) * S := by
    rw [hS, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [gammaBracket_eq]
    ring
  rw [e]
  have := Real.pi_ne_zero
  field_simp
  try ring

end CRALP.GammaSine

#print axioms CRALP.GammaSine.normSq_q
#print axioms CRALP.GammaSine.res_eq
#print axioms CRALP.GammaSine.lor_FT
#print axioms CRALP.GammaSine.plancherel
#print axioms CRALP.GammaSine.gamma_sine
