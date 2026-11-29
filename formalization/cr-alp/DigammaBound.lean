import Mathlib

/-! Error bound for the shifted asymptotic expansion of `Complex.digamma` and its derivative.

For `Re w > 0` the remainder `R w = ψ w - E w` satisfies `R w - R (w+1) = J (2M) w`, an integral of
one Bernoulli polynomial. For positive real `w`, log-convexity of Gamma gives `R (w+N) → 0`, so
`R w = ∑' n, J (2M) (w+n)` there, and the identity theorem carries this to the half-plane. -/
namespace CRALP.Digamma
open MeasureTheory Filter Set
open scoped Real Topology

/-! ### Bernoulli polynomials as real functions -/

noncomputable def bP (n : ℕ) (t : ℝ) : ℝ :=
  ((Polynomial.bernoulli n).map (algebraMap ℚ ℝ)).eval t

theorem bP_hasDerivAt (n : ℕ) (t : ℝ) :
    HasDerivAt (bP (n+1)) (((n:ℝ)+1) * bP n t) t := by
  have h := ((Polynomial.bernoulli (n+1)).map (algebraMap ℚ ℝ)).hasDerivAt t
  rw [Polynomial.derivative_map, Polynomial.derivative_bernoulli_add_one] at h
  have e : ((((n:Polynomial ℚ)+1) * Polynomial.bernoulli n).map (algebraMap ℚ ℝ)).eval t
      = ((n:ℝ)+1) * bP n t := by
    simp [bP, Polynomial.map_mul, Polynomial.map_add]
  rw [e] at h
  exact h

theorem bP_zero (n : ℕ) : bP n 0 = ((bernoulli n : ℚ) : ℝ) := by
  unfold bP
  rw [Polynomial.eval_zero_map, Polynomial.bernoulli_eval_zero, eq_ratCast]

theorem bP_one (n : ℕ) : bP n 1 = ((bernoulli' n : ℚ) : ℝ) := by
  unfold bP
  rw [Polynomial.eval_one_map, Polynomial.bernoulli_eval_one, eq_ratCast]

theorem bP_periodic (n : ℕ) (hn : n ≠ 1) : bP n 1 = bP n 0 := by
  rw [bP_one, bP_zero, bernoulli_eq_bernoulli'_of_ne_one hn]

theorem bP_const (t : ℝ) : bP 0 t = 1 := by
  simp [bP, Polynomial.bernoulli_zero]

theorem bP_continuous (n : ℕ) : Continuous (bP n) :=
  ((Polynomial.bernoulli n).map (algebraMap ℚ ℝ)).continuous

/-! ### The integrals and one integration by parts -/

noncomputable def J (n : ℕ) (w : ℂ) : ℂ :=
  ∫ t in (0:ℝ)..1, (bP n t : ℂ) * ((w + (t:ℂ))⁻¹)^(n+1)

theorem reAdd {w : ℂ} (hw : 0 < w.re) (n : ℕ) : 0 < (w + (n:ℂ)).re := by
  simp only [Complex.add_re, Complex.natCast_re]
  exact add_pos_of_pos_of_nonneg hw (Nat.cast_nonneg n)

theorem notPole {w : ℂ} (hw : 0 < w.re) : ∀ m : ℕ, w ≠ -(m:ℂ) := by
  intro m h
  have h' := congrArg Complex.re h
  rw [Complex.neg_re, Complex.natCast_re] at h'
  have : (0:ℝ) ≤ m := Nat.cast_nonneg m
  linarith

theorem ne_add {w : ℂ} (hw : 0 < w.re) (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : w + (t:ℂ) ≠ 0 := by
  rw [uIcc_of_le zero_le_one] at ht
  intro h
  have h' := congrArg Complex.re h
  rw [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at h'
  linarith [ht.1]

theorem cont (n k : ℕ) {w : ℂ} (hw : 0 < w.re) :
    ContinuousOn (fun t : ℝ => (bP n t : ℂ) * ((w + (t:ℂ))⁻¹)^k) (uIcc 0 1) :=
  (Complex.continuous_ofReal.comp (bP_continuous n)).continuousOn.mul
    ((((continuous_const.add Complex.continuous_ofReal).continuousOn).inv₀
      (fun t ht => ne_add hw t ht)).pow k)

theorem hasDerivAt_invAdd (w : ℂ) (t : ℝ) (h : w + (t:ℂ) ≠ 0) :
    HasDerivAt (fun s : ℝ => (w + (s:ℂ))⁻¹) (-((w + (t:ℂ))⁻¹)^2) t := by
  have h1 : HasDerivAt (fun s : ℝ => w + (s:ℂ)) 1 t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).const_add w
  have h2 := h1.inv h
  refine h2.congr_deriv ?_
  rw [inv_pow]
  ring

theorem J_step (n : ℕ) {w : ℂ} (hw : 0 < w.re) :
    J n w = ((bP (n+1) 1 : ℂ) * ((w+1)⁻¹)^(n+1) - (bP (n+1) 0 : ℂ) * (w⁻¹)^(n+1)) / ((n:ℂ)+1)
      + J (n+1) w := by
  have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hd : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt
      (fun s : ℝ => (bP (n+1) s : ℂ) * ((w + (s:ℂ))⁻¹)^(n+1) / ((n:ℂ)+1))
      ((bP n t : ℂ) * ((w + (t:ℂ))⁻¹)^(n+1)
        - (bP (n+1) t : ℂ) * ((w + (t:ℂ))⁻¹)^(n+1+1)) t := by
    intro t ht
    have ha := (bP_hasDerivAt n t).ofReal_comp
    have hb := (hasDerivAt_invAdd w t (ne_add hw t ht)).pow (n+1)
    have h := (ha.mul hb).div_const ((n:ℂ)+1)
    refine h.congr_deriv ?_
    simp only [Nat.add_sub_cancel, Pi.pow_apply]
    push_cast
    generalize (w + (t:ℂ))⁻¹ = z
    rw [div_eq_iff hn]
    ring
  have hi1 : IntervalIntegrable (fun t : ℝ => (bP n t : ℂ) * ((w + (t:ℂ))⁻¹)^(n+1))
      volume 0 1 := (cont n (n+1) hw).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t : ℝ => (bP (n+1) t : ℂ) * ((w + (t:ℂ))⁻¹)^(n+1+1))
      volume 0 1 := (cont (n+1) (n+1+1) hw).intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi1.sub hi2)
  rw [intervalIntegral.integral_sub hi1 hi2, sub_eq_iff_eq_add] at h
  unfold J
  rw [h]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, add_zero]
  ring

theorem J_zero {w : ℂ} (hw : 0 < w.re) : J 0 w = Complex.log (w+1) - Complex.log w := by
  have hd : ∀ t ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun s : ℝ => Complex.log (w + (s:ℂ))) ((w + (t:ℂ))⁻¹) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => w + (s:ℂ)) 1 t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_add w
    have hs : w + (t:ℂ) ∈ Complex.slitPlane := by
      refine Or.inl ?_
      rw [uIcc_of_le zero_le_one] at ht
      rw [Complex.add_re, Complex.ofReal_re]
      linarith [ht.1]
    have h2 := h1.clog_real hs
    refine h2.congr_deriv ?_
    rw [one_div]
  have hi : IntervalIntegrable (fun t : ℝ => (w + (t:ℂ))⁻¹) volume 0 1 :=
    (((continuous_const.add Complex.continuous_ofReal).continuousOn).inv₀
      (fun t ht => ne_add hw t ht)).intervalIntegrable
  have e : J 0 w = ∫ t in (0:ℝ)..1, (w + (t:ℂ))⁻¹ := by
    unfold J
    exact intervalIntegral.integral_congr (fun t _ => by simp [bP_const])
  rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp

/-! ### The expansion -/

noncomputable def β (k : ℕ) : ℂ := ((bernoulli (2*(k+1)) : ℚ) : ℂ) / (2*((k:ℂ)+1))

theorem J_step' (n : ℕ) (hn : 1 ≤ n) {w : ℂ} (hw : 0 < w.re) :
    J n w = ((bernoulli (n+1) : ℚ) : ℂ) * (((w+1)⁻¹)^(n+1) - (w⁻¹)^(n+1)) / ((n:ℂ)+1)
      + J (n+1) w := by
  rw [J_step n hw, bP_periodic (n+1) (by omega), bP_zero]
  push_cast
  ring

theorem J_even (k : ℕ) {w : ℂ} (hw : 0 < w.re) : J (2*k+2) w = J (2*k+3) w := by
  have hodd : Odd (2*k+2+1) := ⟨k+1, by ring⟩
  rw [J_step' (2*k+2) (by omega) hw, bernoulli_eq_zero_of_odd hodd (by omega)]
  simp

theorem J_one_sum {w : ℂ} (hw : 0 < w.re) (k : ℕ) :
    J 1 w = (∑ i ∈ Finset.range (k+1), β i * (((w+1)⁻¹)^(2*(i+1)) - (w⁻¹)^(2*(i+1))))
      + J (2*(k+1)) w := by
  induction k with
  | zero =>
    have e : β 0 = ((bernoulli (1+1) : ℚ) : ℂ) / ((1:ℂ)+1) := by
      unfold β
      norm_num
    rw [J_step' 1 le_rfl hw, Finset.sum_range_one, e, show 2*(0+1) = 1+1 from rfl]
    push_cast
    ring
  | succ k ih =>
    have h1 : J (2*(k+1)) w = J (2*k+3) w := by
      rw [show 2*(k+1) = 2*k+2 by ring]
      exact J_even k hw
    have h2 := J_step' (2*k+3) (by omega) hw
    have e : β (k+1) * (((w+1)⁻¹)^(2*k+3+1) - (w⁻¹)^(2*k+3+1))
        = ((bernoulli (2*k+3+1) : ℚ) : ℂ) * (((w+1)⁻¹)^(2*k+3+1) - (w⁻¹)^(2*k+3+1))
          / (((2*k+3 : ℕ) : ℂ)+1) := by
      unfold β
      rw [show 2*(k+1+1) = 2*k+3+1 by ring]
      push_cast
      ring
    rw [ih, h1, h2, Finset.sum_range_succ _ (k+1), show 2*(k+1+1) = 2*k+3+1 by ring, e]
    ring

noncomputable def E (M : ℕ) (w : ℂ) : ℂ :=
  Complex.log w - (1/2)*w⁻¹ - ∑ i ∈ Finset.range M, β i * (w⁻¹)^(2*(i+1))

noncomputable def E' (M : ℕ) (w : ℂ) : ℂ :=
  w⁻¹ + (1/2)*(w⁻¹)^2
    + ∑ i ∈ Finset.range M, ((bernoulli (2*(i+1)) : ℚ) : ℂ) * (w⁻¹)^(2*(i+1)+1)

theorem E_step (k : ℕ) {w : ℂ} (hw : 0 < w.re) :
    E (k+1) (w+1) - E (k+1) w = w⁻¹ + J (2*(k+1)) w := by
  have h0 := J_zero hw
  have h10 : bP 1 0 = -(1/2) := by
    rw [bP_zero, bernoulli_one]
    norm_num
  have h11 : bP 1 1 = 1/2 := by
    rw [bP_one, bernoulli'_one]
    norm_num
  rw [J_step 0 hw, h10, h11, J_one_sum hw k] at h0
  simp only [mul_sub, Finset.sum_sub_distrib] at h0
  push_cast at h0
  unfold E
  linear_combination (-1 : ℂ) * h0

noncomputable def R (M : ℕ) (w : ℂ) : ℂ := Complex.digamma w - E M w

theorem R_step (k : ℕ) {w : ℂ} (hw : 0 < w.re) :
    R (k+1) w = R (k+1) (w+1) + J (2*(k+1)) w := by
  have h1 := Complex.digamma_apply_add_one w (notPole hw)
  have h2 := E_step k hw
  unfold R
  rw [h1]
  linear_combination h2

theorem R_iter (k : ℕ) {w : ℂ} (hw : 0 < w.re) (N : ℕ) :
    R (k+1) w = R (k+1) (w + (N:ℂ)) + ∑ n ∈ Finset.range N, J (2*(k+1)) (w + (n:ℂ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : w + ((N+1 : ℕ) : ℂ) = w + (N:ℂ) + 1 := by
      push_cast
      ring
    rw [ih, R_step k (reAdd hw N), Finset.sum_range_succ, e]
    ring

/-! ### Positive real arguments -/

theorem digamma_real (s : ℝ) (hs : 0 < s) :
    Complex.digamma (s:ℂ) = ((deriv (Real.log ∘ Real.Gamma) s : ℝ) : ℂ) := by
  have hne : ∀ m : ℕ, (s:ℂ) ≠ -(m:ℂ) := notPole (by rw [Complex.ofReal_re]; exact hs)
  have hne' : ∀ m : ℕ, s ≠ -(m:ℝ) := fun m h => by
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hC := (Complex.differentiableAt_Gamma (s:ℂ) hne).hasDerivAt
  have hR := (Real.differentiableAt_Gamma hne').hasDerivAt
  have e1 := hC.comp_ofReal
  have e2 := hR.ofReal_comp
  have e3 : (fun y : ℝ => Complex.Gamma (y:ℂ)) = fun y : ℝ => ((Real.Gamma y : ℝ) : ℂ) :=
    funext Complex.Gamma_ofReal
  rw [e3] at e1
  have hD := e1.unique e2
  have hlog : HasDerivAt (Real.log ∘ Real.Gamma) (deriv Real.Gamma s / Real.Gamma s) s :=
    hR.log (Real.Gamma_pos_of_pos hs).ne'
  rw [Complex.digamma_def, logDeriv_apply, hD, Complex.Gamma_ofReal, hlog.deriv,
    Complex.ofReal_div]

theorem psi_bounds (s : ℝ) (hs : 0 < s) :
    Real.log s - s⁻¹ ≤ deriv (Real.log ∘ Real.Gamma) s ∧
      deriv (Real.log ∘ Real.Gamma) s ≤ Real.log s := by
  have hs1 : 0 < s+1 := by linarith
  have diff : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ (Real.log ∘ Real.Gamma) x := by
    intro x hx
    have hne' : ∀ m : ℕ, x ≠ -(m:ℝ) := fun m h => by
      have : (0:ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    exact ((Real.differentiableAt_Gamma hne').hasDerivAt.log
      (Real.Gamma_pos_of_pos hx).ne').differentiableAt
  have hslope : slope (Real.log ∘ Real.Gamma) s (s+1) = Real.log s := by
    rw [slope_def_field, show s+1-s = (1:ℝ) by ring, div_one]
    simp only [Function.comp_apply]
    rw [Real.Gamma_add_one hs.ne', Real.log_mul hs.ne' (Real.Gamma_pos_of_pos hs).ne']
    ring
  have up := Real.convexOn_log_Gamma.deriv_le_slope (x := s) (y := s+1) hs hs1
    (by linarith) (diff s hs)
  have lo := Real.convexOn_log_Gamma.slope_le_deriv (x := s) (y := s+1) hs hs1
    (by linarith) (diff (s+1) hs1)
  rw [hslope] at up lo
  have hrec : deriv (Real.log ∘ Real.Gamma) (s+1) = deriv (Real.log ∘ Real.Gamma) s + s⁻¹ := by
    have h := Complex.digamma_apply_add_one (s:ℂ)
      (notPole (by rw [Complex.ofReal_re]; exact hs))
    rw [show (s:ℂ)+1 = ((s+1 : ℝ) : ℂ) by push_cast; ring, digamma_real _ hs1,
      digamma_real _ hs] at h
    exact_mod_cast h
  constructor
  · linarith
  · exact up

theorem real_gap (s : ℝ) (hs : 0 < s) :
    ‖Complex.digamma (s:ℂ) - Complex.log (s:ℂ)‖ ≤ s⁻¹ := by
  have h := psi_bounds s hs
  have hi := inv_pos.2 hs
  rw [digamma_real s hs, ← Complex.ofReal_log hs.le, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_le]
  constructor
  · linarith [h.1]
  · linarith [h.2]

noncomputable def gE (k : ℕ) (v : ℂ) : ℂ :=
  (1/2)*v + ∑ i ∈ Finset.range (k+1), β i * v^(2*(i+1))

theorem R_tendsto (k : ℕ) (x : ℝ) (hx : 0 < x) :
    Tendsto (fun N : ℕ => R (k+1) ((x:ℂ) + (N:ℂ))) atTop (𝓝 0) := by
  have hpos : ∀ N : ℕ, 0 < x + (N:ℝ) := fun N =>
    add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg N)
  have hc : ∀ N : ℕ, (x:ℂ) + (N:ℂ) = ((x + (N:ℝ) : ℝ) : ℂ) := fun N => by
    push_cast
    rfl
  have hu : Tendsto (fun N : ℕ => (x + (N:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_left _ x tendsto_natCast_atTop_atTop)
  have hA : Tendsto (fun N : ℕ => Complex.digamma ((x:ℂ) + (N:ℂ))
      - Complex.log ((x:ℂ) + (N:ℂ))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun N => by rw [hc N]; exact real_gap _ (hpos N)) hu
  have hv : Tendsto (fun N : ℕ => ((x:ℂ) + (N:ℂ))⁻¹) atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp hu
    refine h.congr (fun N => ?_)
    simp
  have hg : Tendsto (gE k) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (gE k) := by
      unfold gE
      fun_prop
    refine hcont.tendsto' 0 0 ?_
    unfold gE
    rw [mul_zero, zero_add]
    exact Finset.sum_eq_zero (fun i _ => by
      rw [zero_pow (by omega : 2*(i+1) ≠ 0), mul_zero])
  have h := hA.add (hg.comp hv)
  rw [add_zero] at h
  refine h.congr (fun N => ?_)
  simp only [R, E, gE, Function.comp_apply]
  ring

/-! ### Bounds on the Bernoulli polynomial and the integrals -/

noncomputable def Bm (p : ℕ) : ℝ := 4 * (p.factorial : ℝ) / 6^p

theorem Bm_nonneg (p : ℕ) : 0 ≤ Bm p := by
  unfold Bm
  positivity

theorem bP_bound (M : ℕ) (hM : M ≠ 0) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    |bP (2*M) t| ≤ Bm (2*M) := by
  have h : HasSum (fun n : ℕ => 1 / (n:ℝ)^(2*M) * Real.cos (2 * π * n * t))
      ((-1:ℝ)^(M+1) * (2*π)^(2*M) / 2 / ((2*M).factorial : ℝ) * bP (2*M) t) :=
    hasSum_one_div_nat_pow_mul_cos hM ht
  have hterm : ∀ n : ℕ, |1 / (n:ℝ)^(2*M) * Real.cos (2 * π * n * t)| ≤ 1 / (n:ℝ)^2 := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      simp [zero_pow (by omega : 2*M ≠ 0)]
    · have h1 : (1:ℝ) ≤ n := by exact_mod_cast h0
      have hnn : (0:ℝ) ≤ 1 / (n:ℝ)^(2*M) := by positivity
      rw [abs_mul, abs_of_nonneg hnn]
      calc _ ≤ 1 / (n:ℝ)^(2*M) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hnn
        _ ≤ 1 / (n:ℝ)^2 := by
            rw [mul_one]
            exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by omega))
  have up := hasSum_le (fun n => (le_abs_self _).trans (hterm n)) h hasSum_zeta_two
  have dn := hasSum_le (fun n => (neg_le_abs _).trans (hterm n)) h.neg hasSum_zeta_two
  have hS : |(-1:ℝ)^(M+1) * (2*π)^(2*M) / 2 / ((2*M).factorial : ℝ) * bP (2*M) t|
      ≤ π^2/6 := abs_le.2 ⟨by linarith, up⟩
  have hπ : π^2/6 ≤ 2 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hF : (0:ℝ) < ((2*M).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hP : (0:ℝ) < (2*π)^(2*M) := pow_pos (by positivity) _
  have hC : |(-1:ℝ)^(M+1) * (2*π)^(2*M) / 2 / ((2*M).factorial : ℝ)|
      = (2*π)^(2*M) / 2 / ((2*M).factorial : ℝ) := by
    rw [abs_div, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hP, abs_of_pos hF, abs_of_pos (two_pos : (0:ℝ) < 2)]
  rw [abs_mul, hC] at hS
  have h6 : (6:ℝ)^(2*M) ≤ (2*π)^(2*M) :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.pi_gt_three]) _
  have key : (2*π)^(2*M) * |bP (2*M) t| ≤ 4 * ((2*M).factorial : ℝ) := by
    have h2 := hS.trans hπ
    rw [div_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h2
    linarith
  unfold Bm
  rw [le_div_iff₀ (by positivity)]
  calc |bP (2*M) t| * 6^(2*M) ≤ |bP (2*M) t| * (2*π)^(2*M) :=
        mul_le_mul_of_nonneg_left h6 (abs_nonneg _)
    _ = (2*π)^(2*M) * |bP (2*M) t| := mul_comm _ _
    _ ≤ _ := key

theorem tail (C a : ℝ) (ha : 0 < a) (q : ℕ) :
    ∫ t in (0:ℝ)..1, C * ((a+t)⁻¹)^(q+2)
      = C/((q:ℝ)+1) * ((a⁻¹)^(q+1) - ((a+1)⁻¹)^(q+1)) := by
  have hpos : ∀ t ∈ uIcc (0:ℝ) 1, 0 < a+t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    linarith [ht.1]
  have hq : (q:ℝ)+1 ≠ 0 := by positivity
  have hd : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt
      (fun s : ℝ => -(C/((q:ℝ)+1)) * ((a+s)⁻¹)^(q+1)) (C * ((a+t)⁻¹)^(q+2)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => a+s) 1 t := (hasDerivAt_id t).const_add a
    have h2 := ((h1.inv (hpos t ht).ne').pow (q+1)).const_mul (-(C/((q:ℝ)+1)))
    refine h2.congr_deriv ?_
    simp only [Nat.add_sub_cancel, Pi.inv_apply, Pi.pow_apply]
    push_cast
    have e : (-1:ℝ)/(a+t)^2 = -((a+t)⁻¹)^2 := by
      rw [inv_pow]
      ring
    rw [e]
    generalize (a+t)⁻¹ = z
    field_simp
    ring
  have hi : IntervalIntegrable (fun t : ℝ => C * ((a+t)⁻¹)^(q+2)) volume 0 1 :=
    (continuousOn_const.mul (((continuousOn_const.add continuousOn_id).inv₀
      (fun t ht => (hpos t ht).ne')).pow _)).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, add_zero]
  ring

theorem normInv {w : ℂ} (hw : 0 < w.re) (t : ℝ) (ht : 0 ≤ t) :
    ‖(w + (t:ℂ))⁻¹‖ ≤ (w.re+t)⁻¹ := by
  rw [norm_inv]
  refine inv_anti₀ (by linarith) ?_
  have h := Complex.re_le_norm (w + (t:ℂ))
  rwa [Complex.add_re, Complex.ofReal_re] at h

theorem normIntegral (p q : ℕ) (C : ℝ) (f : ℝ → ℂ) (a : ℝ) (ha : 0 < a) (hpq : p = q+2)
    (h : ∀ t ∈ Ioc (0:ℝ) 1, ‖f t‖ ≤ C * ((a+t)⁻¹)^p) :
    ‖∫ t in (0:ℝ)..1, f t‖ ≤ C/((q:ℝ)+1) * ((a⁻¹)^(q+1) - ((a+1)⁻¹)^(q+1)) := by
  subst hpq
  have hg : IntervalIntegrable (fun t : ℝ => C * ((a+t)⁻¹)^(q+2)) volume 0 1 := by
    refine (continuousOn_const.mul (((continuousOn_const.add continuousOn_id).inv₀
      (fun t ht => ?_)).pow _)).intervalIntegrable
    rw [uIcc_of_le zero_le_one] at ht
    have : 0 < a+t := by linarith [ht.1]
    exact this.ne'
  rw [← tail C a ha q]
  exact intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall (fun t ht => h t ht)) hg

theorem normJ (k : ℕ) {w : ℂ} (hw : 0 < w.re) :
    ‖J (2*(k+1)) w‖ ≤ Bm (2*(k+1)) / (((2*k+1 : ℕ) : ℝ)+1)
      * ((w.re⁻¹)^(2*k+1+1) - ((w.re+1)⁻¹)^(2*k+1+1)) := by
  unfold J
  refine normIntegral (2*(k+1)+1) (2*k+1) (Bm (2*(k+1))) _ w.re hw (by ring) (fun t ht => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (bP_bound (k+1) (by omega) t ⟨ht.1.le, ht.2⟩)
    (pow_le_pow_left₀ (norm_nonneg _) (normInv hw t ht.1.le) _)
    (pow_nonneg (norm_nonneg _) _) (Bm_nonneg _)

theorem sumBound (f : ℕ → ℝ) (c a : ℝ) (hc : 0 ≤ c) (ha : 0 < a) (k : ℕ) (hf0 : ∀ n, 0 ≤ f n)
    (hf : ∀ n : ℕ, f n ≤ c * (((a+(n:ℝ))⁻¹)^k - ((a+(n:ℝ)+1)⁻¹)^k)) :
    Summable f ∧ ∑' n, f n ≤ c * (a⁻¹)^k := by
  have hp : ∀ N, ∑ n ∈ Finset.range N, f n ≤ c * (a⁻¹)^k := by
    intro N
    have h1 := Finset.sum_le_sum (s := Finset.range N) (fun n _ => hf n)
    have h3 : ∑ n ∈ Finset.range N, (((a+(n:ℝ))⁻¹)^k - ((a+(n:ℝ)+1)⁻¹)^k)
        = (a⁻¹)^k - ((a+(N:ℝ))⁻¹)^k := by
      have h := Finset.sum_range_sub' (fun n : ℕ => ((a+(n:ℝ))⁻¹)^k) N
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, ← add_assoc] using h
    rw [← Finset.mul_sum, h3] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hc)
    have hN : 0 < a+(N:ℝ) := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg N)
    have : 0 ≤ ((a+(N:ℝ))⁻¹)^k := pow_nonneg (inv_nonneg.2 hN.le) _
    linarith
  exact ⟨summable_of_sum_range_le hf0 hp, Real.tsum_le_of_sum_range_le hf0 hp⟩

theorem sumJ (k : ℕ) {w : ℂ} (hw : 0 < w.re) :
    Summable (fun n : ℕ => ‖J (2*(k+1)) (w + (n:ℂ))‖) ∧
      ∑' n : ℕ, ‖J (2*(k+1)) (w + (n:ℂ))‖
        ≤ Bm (2*(k+1)) / (((2*k+1 : ℕ) : ℝ)+1) * (w.re⁻¹)^(2*k+1+1) := by
  refine sumBound _ _ _ (div_nonneg (Bm_nonneg _) (by positivity)) hw _
    (fun n => norm_nonneg _) (fun n => ?_)
  have h := normJ k (reAdd hw n)
  rwa [show (w + (n:ℂ)).re = w.re + (n:ℝ) by rw [Complex.add_re, Complex.natCast_re]] at h

noncomputable def T (k : ℕ) (w : ℂ) : ℂ := ∑' n : ℕ, J (2*(k+1)) (w + (n:ℂ))

theorem real_identity (k : ℕ) (x : ℝ) (hx : 0 < x) : R (k+1) (x:ℂ) = T k (x:ℂ) := by
  have hxr : 0 < (x:ℂ).re := by rw [Complex.ofReal_re]; exact hx
  have hs : Summable (fun n : ℕ => J (2*(k+1)) ((x:ℂ) + (n:ℂ))) := (sumJ k hxr).1.of_norm
  have h1 := hs.hasSum.tendsto_sum_nat
  have h2 := (R_tendsto k x hx).add h1
  have h3 : (fun N : ℕ => R (k+1) ((x:ℂ) + (N:ℂ))
      + ∑ n ∈ Finset.range N, J (2*(k+1)) ((x:ℂ) + (n:ℂ))) = fun _ => R (k+1) (x:ℂ) :=
    funext (fun N => (R_iter k hxr N).symm)
  rw [h3, zero_add] at h2
  exact tendsto_nhds_unique tendsto_const_nhds h2

/-! ### Differentiability -/

noncomputable def J' (p : ℕ) (w : ℂ) : ℂ :=
  ∫ t in (0:ℝ)..1, -((p:ℂ)+1) * ((bP p t : ℂ) * ((w + (t:ℂ))⁻¹)^(p+2))

theorem J_hasDerivAt (p : ℕ) (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ t ∈ Icc (0:ℝ) 1, |bP p t| ≤ B)
    {w : ℂ} (hw : 0 < w.re) : HasDerivAt (J p) (J' p w) w := by
  have hr : 0 < w.re/2 := by linarith
  have hball : ∀ z ∈ Metric.ball w (w.re/2), w.re/2 < z.re := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h1 := (Complex.abs_re_le_norm (z-w)).trans_lt hz
    rw [Complex.sub_re, abs_lt] at h1
    linarith [h1.1]
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0:ℝ)) (b := 1)
    (F := fun (z : ℂ) (t : ℝ) => (bP p t : ℂ) * ((z + (t:ℂ))⁻¹)^(p+1))
    (F' := fun (z : ℂ) (t : ℝ) => -((p:ℂ)+1) * ((bP p t : ℂ) * ((z + (t:ℂ))⁻¹)^(p+2)))
    (x₀ := w) (s := Metric.ball w (w.re/2))
    (bound := fun _ => ((p:ℝ)+1) * (B * ((w.re/2)⁻¹)^(p+2)))
    (Metric.ball_mem_nhds w hr)
    (by
      filter_upwards [Metric.ball_mem_nhds w hr] with z hz
      have hz0 : 0 < z.re := hr.trans (hball z hz)
      exact ((cont p (p+1) hz0).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    ((cont p (p+1) hw).intervalIntegrable)
    (by
      exact (continuousOn_const.mul
        ((cont p (p+2) hw).mono uIoc_subset_uIcc)).aestronglyMeasurable measurableSet_uIoc)
    (by
      refine Eventually.of_forall (fun t ht z hz => ?_)
      rw [uIoc_of_le zero_le_one] at ht
      have hz1 := hball z hz
      have hz0 : 0 < z.re := hr.trans hz1
      have hn : ‖-((p:ℂ)+1)‖ = (p:ℝ)+1 := by
        rw [norm_neg, ← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
      have hi : ‖(z + (t:ℂ))⁻¹‖ ≤ (w.re/2)⁻¹ :=
        (normInv hz0 t ht.1.le).trans (inv_anti₀ hr (by linarith [ht.1]))
      rw [norm_mul, hn, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul (hB t ⟨ht.1.le, ht.2⟩) (pow_le_pow_left₀ (norm_nonneg _) hi _)
        (pow_nonneg (norm_nonneg _) _) hB0)
    intervalIntegrable_const
    (by
      refine Eventually.of_forall (fun t ht z hz => ?_)
      rw [uIoc_of_le zero_le_one] at ht
      have hz0 : 0 < z.re := hr.trans (hball z hz)
      have hne : z + (t:ℂ) ≠ 0 :=
        ne_add hz0 t (by rw [uIcc_of_le zero_le_one]; exact ⟨ht.1.le, ht.2⟩)
      have h1 : HasDerivAt (fun x : ℂ => x + (t:ℂ)) 1 z := (hasDerivAt_id z).add_const (t:ℂ)
      have h2 := ((h1.inv hne).pow (p+1)).const_mul (bP p t : ℂ)
      refine h2.congr_deriv ?_
      simp only [Nat.add_sub_cancel, Pi.inv_apply, Pi.pow_apply]
      push_cast
      have e : (-1:ℂ)/(z + (t:ℂ))^2 = -((z + (t:ℂ))⁻¹)^2 := by
        rw [inv_pow]
        ring
      rw [e]
      generalize (z + (t:ℂ))⁻¹ = y
      ring)
  exact h.2

theorem normJ' (k : ℕ) {w : ℂ} (hw : 0 < w.re) :
    ‖J' (2*(k+1)) w‖ ≤ Bm (2*(k+1))
      * ((w.re⁻¹)^(2*(k+1)+1) - ((w.re+1)⁻¹)^(2*(k+1)+1)) := by
  have h : ‖J' (2*(k+1)) w‖ ≤ (((2*(k+1) : ℕ) : ℝ)+1) * Bm (2*(k+1)) / (((2*(k+1) : ℕ) : ℝ)+1)
      * ((w.re⁻¹)^(2*(k+1)+1) - ((w.re+1)⁻¹)^(2*(k+1)+1)) := by
    unfold J'
    refine normIntegral (2*(k+1)+2) (2*(k+1)) ((((2*(k+1) : ℕ) : ℝ)+1) * Bm (2*(k+1))) _ w.re hw
      rfl (fun t ht => ?_)
    have hn : ‖-(((2*(k+1) : ℕ) : ℂ)+1)‖ = ((2*(k+1) : ℕ) : ℝ)+1 := by
      rw [norm_neg, ← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
    rw [norm_mul, hn, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul (bP_bound (k+1) (by omega) t ⟨ht.1.le, ht.2⟩)
      (pow_le_pow_left₀ (norm_nonneg _) (normInv hw t ht.1.le) _)
      (pow_nonneg (norm_nonneg _) _) (Bm_nonneg _)
  have hne : (((2*(k+1) : ℕ) : ℝ)+1) ≠ 0 := by positivity
  rwa [mul_div_cancel_left₀ _ hne] at h

def U : Set ℂ := {w : ℂ | 1 < w.re}

theorem U_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re

theorem U_pos {w : ℂ} (hw : w ∈ U) : 0 < w.re := lt_trans zero_lt_one hw

noncomputable def maj (k n : ℕ) : ℝ := Bm (2*(k+1)) * (1 / ((n+1 : ℕ) : ℝ)^2)

theorem maj_summable (k : ℕ) : Summable (maj k) := by
  have h : Summable (fun n : ℕ => 1 / (n:ℝ)^2) :=
    Real.summable_one_div_nat_pow.2 (by norm_num)
  exact ((summable_nat_add_iff 1).2 h).mul_left (Bm (2*(k+1)))

theorem J_diff (k n : ℕ) :
    DifferentiableOn ℂ (fun w : ℂ => J (2*(k+1)) (w + (n:ℂ))) U := by
  intro w hw
  have h := J_hasDerivAt (2*(k+1)) (Bm (2*(k+1))) (Bm_nonneg _)
    (fun t ht => bP_bound (k+1) (by omega) t ht) (reAdd (U_pos hw) n)
  exact (h.comp_add_const w (n:ℂ)).differentiableAt.differentiableWithinAt

theorem J_le (k n : ℕ) (w : ℂ) (hw : w ∈ U) : ‖J (2*(k+1)) (w + (n:ℂ))‖ ≤ maj k n := by
  have hw1 : 1 < w.re := hw
  have hre : (w + (n:ℂ)).re = w.re + (n:ℝ) := by rw [Complex.add_re, Complex.natCast_re]
  have h := normJ k (reAdd (U_pos hw) n)
  rw [hre] at h
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have ha : 0 < w.re + (n:ℝ) := by linarith
  have hA : 0 ≤ ((w.re + (n:ℝ))⁻¹)^(2*k+1+1) := pow_nonneg (inv_nonneg.2 ha.le) _
  have hB : 0 ≤ ((w.re + (n:ℝ) + 1)⁻¹)^(2*k+1+1) := pow_nonneg (inv_nonneg.2 (by linarith)) _
  have hden : (1:ℝ) ≤ ((2*k+1 : ℕ) : ℝ)+1 := by
    have : (0:ℝ) ≤ ((2*k+1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hcoef : Bm (2*(k+1)) / (((2*k+1 : ℕ) : ℝ)+1) ≤ Bm (2*(k+1)) :=
    div_le_self (Bm_nonneg _) hden
  have hbase : (w.re + (n:ℝ))⁻¹ ≤ (((n+1 : ℕ) : ℝ))⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    push_cast
    linarith
  have hle1 : (((n+1 : ℕ) : ℝ))⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    push_cast
    linarith
  have hpow : ((w.re + (n:ℝ))⁻¹)^(2*k+1+1) ≤ 1 / ((n+1 : ℕ) : ℝ)^2 := by
    rw [one_div, ← inv_pow]
    exact (pow_le_pow_left₀ (inv_nonneg.2 ha.le) hbase _).trans
      (pow_le_pow_of_le_one (inv_nonneg.2 (Nat.cast_nonneg _)) hle1 (by omega))
  unfold maj
  refine h.trans (mul_le_mul hcoef ?_ ?_ (Bm_nonneg _))
  · linarith
  · have : ((w.re + (n:ℝ) + 1)⁻¹)^(2*k+1+1) ≤ ((w.re + (n:ℝ))⁻¹)^(2*k+1+1) :=
      pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) (inv_anti₀ ha (by linarith)) _
    linarith

theorem T_diff (k : ℕ) : DifferentiableOn ℂ (T k) U :=
  Complex.differentiableOn_tsum_of_summable_norm (maj_summable k) (J_diff k) U_open (J_le k)

theorem E_hasDerivAt (M : ℕ) {w : ℂ} (hw : 0 < w.re) : HasDerivAt (E M) (E' M w) w := by
  have h0 : w ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at hw
    exact lt_irrefl _ hw
  have hs : w ∈ Complex.slitPlane := Or.inl hw
  have h1 := Complex.hasDerivAt_log hs
  have h2 := hasDerivAt_inv h0
  have h3 : ∀ i ∈ Finset.range M, HasDerivAt (fun z : ℂ => β i * (z⁻¹)^(2*(i+1)))
      (-(((bernoulli (2*(i+1)) : ℚ) : ℂ) * (w⁻¹)^(2*(i+1)+1))) w := by
    intro i _
    have h := (h2.pow (2*(i+1))).const_mul (β i)
    refine h.congr_deriv ?_
    have hi : (2*((i:ℂ)+1)) ≠ 0 :=
      mul_ne_zero two_ne_zero (by exact_mod_cast Nat.succ_ne_zero i)
    have e : β i * (2*((i:ℂ)+1)) = ((bernoulli (2*(i+1)) : ℚ) : ℂ) := by
      unfold β
      exact div_mul_cancel₀ _ hi
    simp only [Pi.pow_apply]
    rw [show 2*(i+1)-1 = 2*i+1 by omega, show 2*(i+1)+1 = (2*i+1)+2 by ring, pow_add,
      ← inv_pow, ← e]
    push_cast
    ring
  have h4 := HasDerivAt.fun_sum h3
  have h := (h1.sub (h2.const_mul (1/2))).sub h4
  refine h.congr_deriv ?_
  unfold E'
  rw [Finset.sum_neg_distrib, inv_pow w 2]
  ring

theorem digamma_diff : DifferentiableOn ℂ Complex.digamma U := by
  have hG : AnalyticOnNhd ℂ Complex.Gamma U := by
    have h : DifferentiableOn ℂ Complex.Gamma U := fun z hz =>
      (Complex.differentiableAt_Gamma z (notPole (U_pos hz))).differentiableWithinAt
    exact h.analyticOnNhd U_open
  have hd : AnalyticOnNhd ℂ (fun z => deriv Complex.Gamma z / Complex.Gamma z) U :=
    hG.deriv.div hG (fun z hz => Complex.Gamma_ne_zero_of_re_pos (U_pos hz))
  have e : Complex.digamma = fun z => deriv Complex.Gamma z / Complex.Gamma z := by
    funext z
    rw [Complex.digamma_def, logDeriv_apply]
  rw [e]
  exact hd.differentiableOn

theorem R_eq_T (k : ℕ) {w : ℂ} (hw : w ∈ U) : R (k+1) w = T k w := by
  have hf : DifferentiableOn ℂ (R (k+1)) U :=
    digamma_diff.sub (fun z hz =>
      (E_hasDerivAt (k+1) (U_pos hz)).differentiableAt.differentiableWithinAt)
  have hfa := hf.analyticOnNhd U_open
  have hga := (T_diff k).analyticOnNhd U_open
  have h2 : ((2:ℝ):ℂ) = (2:ℂ) := by norm_num
  have h1 : Tendsto (fun n : ℕ => ((2 + 1/((n:ℝ)+1) : ℝ) : ℂ)) atTop (𝓝 (2:ℂ)) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (2:ℝ)
    rw [add_zero] at h
    have h' := (Complex.continuous_ofReal.tendsto (2:ℝ)).comp h
    rw [h2] at h'
    exact h'
  have h3 : Tendsto (fun n : ℕ => ((2 + 1/((n:ℝ)+1) : ℝ) : ℂ)) atTop (𝓝[≠] (2:ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall (fun n => ?_)⟩
    intro h
    have hp : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
    have h' := congrArg Complex.re (show ((2 + 1/((n:ℝ)+1) : ℝ) : ℂ) = (2:ℂ) from h)
    rw [Complex.ofReal_re, ← h2, Complex.ofReal_re] at h'
    linarith
  have h4 : ∀ n : ℕ, R (k+1) ((2 + 1/((n:ℝ)+1) : ℝ) : ℂ)
      = T k ((2 + 1/((n:ℝ)+1) : ℝ) : ℂ) :=
    fun n => real_identity k _ (by positivity)
  have hfreq : ∃ᶠ z in 𝓝[≠] (2:ℂ), R (k+1) z = T k z :=
    h3.frequently (Eventually.of_forall h4).frequently
  have hmem : (2:ℂ) ∈ U := by
    show 1 < (2:ℂ).re
    norm_num
  exact hfa.eqOn_of_preconnected_of_frequently_eq hga
    (convex_halfSpace_re_gt (1:ℝ)).isPreconnected hmem hfreq hw

/-! ### The bounds -/

theorem digamma_bound (k : ℕ) {w : ℂ} (hw : w ∈ U) :
    ‖Complex.digamma w - E (k+1) w‖
      ≤ Bm (2*(k+1)) / (((2*k+1 : ℕ) : ℝ)+1) * (w.re⁻¹)^(2*k+1+1) := by
  have h : Complex.digamma w - E (k+1) w = T k w := R_eq_T k hw
  rw [h]
  unfold T
  have hs := sumJ k (U_pos hw)
  exact (norm_tsum_le_tsum_norm hs.1).trans hs.2

theorem trigamma_bound (k : ℕ) {w : ℂ} (hw : w ∈ U) :
    ‖deriv Complex.digamma w - E' (k+1) w‖
      ≤ Bm (2*(k+1)) * (w.re⁻¹)^(2*(k+1)+1) := by
  have hev : (fun z => Complex.digamma z - E (k+1) z) =ᶠ[𝓝 w] T k := by
    filter_upwards [U_open.mem_nhds hw] with z hz
    exact R_eq_T k hz
  have hψ : DifferentiableAt ℂ Complex.digamma w :=
    digamma_diff.differentiableAt (U_open.mem_nhds hw)
  have h1 : deriv (fun z => Complex.digamma z - E (k+1) z) w
      = deriv Complex.digamma w - E' (k+1) w :=
    (hψ.hasDerivAt.sub (E_hasDerivAt (k+1) (U_pos hw))).deriv
  have h2 := Complex.hasSum_deriv_of_summable_norm (maj_summable k) (J_diff k) U_open
    (J_le k) hw
  have e : (fun i : ℕ => deriv (fun z : ℂ => J (2*(k+1)) (z + (i:ℂ))) w)
      = fun i : ℕ => J' (2*(k+1)) (w + (i:ℂ)) := by
    funext i
    exact ((J_hasDerivAt (2*(k+1)) (Bm (2*(k+1))) (Bm_nonneg _)
      (fun t ht => bP_bound (k+1) (by omega) t ht)
      (reAdd (U_pos hw) i)).comp_add_const w (i:ℂ)).deriv
  rw [e] at h2
  have h5 : deriv (T k) w = ∑' n : ℕ, J' (2*(k+1)) (w + (n:ℂ)) := h2.tsum_eq.symm
  have hs : Summable (fun n : ℕ => ‖J' (2*(k+1)) (w + (n:ℂ))‖) ∧
      ∑' n : ℕ, ‖J' (2*(k+1)) (w + (n:ℂ))‖ ≤ Bm (2*(k+1)) * (w.re⁻¹)^(2*(k+1)+1) := by
    refine sumBound _ _ _ (Bm_nonneg _) (U_pos hw) _ (fun n => norm_nonneg _) (fun n => ?_)
    have h := normJ' k (reAdd (U_pos hw) n)
    rwa [show (w + (n:ℂ)).re = w.re + (n:ℝ) by rw [Complex.add_re, Complex.natCast_re]] at h
  rw [← h1, hev.deriv_eq, h5]
  exact (norm_tsum_le_tsum_norm hs.1).trans hs.2

/-! ### The program's parameters: 90 terms, real part at least 512 -/

theorem num1 : Bm 180 / 180 * ((512:ℝ)⁻¹)^180 ≤ 1/10^290 := by
  have key : 4 * Nat.factorial 180 * 10^290 ≤ 6^180 * 180 * 512^180 := by decide +kernel
  have h : (4:ℝ) * (Nat.factorial 180 : ℝ) * 10^290 ≤ 6^180 * 180 * 512^180 := by
    exact_mod_cast key
  unfold Bm
  rw [inv_pow, div_div, ← div_eq_mul_inv, div_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact h

theorem num2 : Bm 180 * ((512:ℝ)⁻¹)^181 ≤ 1/10^290 := by
  have key : 4 * Nat.factorial 180 * 10^290 ≤ 6^180 * 512^181 := by decide +kernel
  have h : (4:ℝ) * (Nat.factorial 180 : ℝ) * 10^290 ≤ 6^180 * 512^181 := by
    exact_mod_cast key
  unfold Bm
  rw [inv_pow, ← div_eq_mul_inv, div_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact h

theorem digamma_512 (w : ℂ) (hw : 512 ≤ w.re) :
    ‖Complex.digamma w - E 90 w‖ ≤ 1/10^290 := by
  have hU : w ∈ U := by
    show 1 < w.re
    linarith
  have h : ‖Complex.digamma w - E 90 w‖
      ≤ Bm (2*(89+1)) / (((2*89+1 : ℕ) : ℝ)+1) * (w.re⁻¹)^(2*89+1+1) := digamma_bound 89 hU
  have e1 : (2*(89+1) : ℕ) = 180 := by norm_num
  have e2 : (2*89+1+1 : ℕ) = 180 := by norm_num
  have e3 : ((2*89+1 : ℕ) : ℝ)+1 = 180 := by norm_num
  rw [e1, e2, e3] at h
  refine h.trans (le_trans ?_ num1)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) (inv_anti₀ (by norm_num) hw) _)
    (div_nonneg (Bm_nonneg _) (by norm_num))

theorem trigamma_512 (w : ℂ) (hw : 512 ≤ w.re) :
    ‖deriv Complex.digamma w - E' 90 w‖ ≤ 1/10^290 := by
  have hU : w ∈ U := by
    show 1 < w.re
    linarith
  have h : ‖deriv Complex.digamma w - E' 90 w‖
      ≤ Bm (2*(89+1)) * (w.re⁻¹)^(2*(89+1)+1) := trigamma_bound 89 hU
  have e1 : (2*(89+1) : ℕ) = 180 := by norm_num
  have e2 : (180+1 : ℕ) = 181 := by norm_num
  rw [e1, e2] at h
  refine h.trans (le_trans ?_ num2)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) (inv_anti₀ (by norm_num) hw) _)
    (Bm_nonneg _)

/-- digamma at `Re z > 0`, from 512 recurrence steps and 90 correction terms. -/
theorem digamma_shift (z : ℂ) (hz : 0 < z.re) :
    ‖Complex.digamma z - (E 90 (z + ((512:ℕ):ℂ)) - ∑ m ∈ Finset.range 512, (z + (m:ℂ))⁻¹)‖
      ≤ 1/10^290 := by
  have h1 := Complex.digamma_apply_add_nat (notPole hz) 512
  have h2 := digamma_512 (z + ((512:ℕ):ℂ)) (by
    rw [Complex.add_re, Complex.natCast_re]
    push_cast
    linarith)
  have e : Complex.digamma z
        - (E 90 (z + ((512:ℕ):ℂ)) - ∑ m ∈ Finset.range 512, (z + (m:ℂ))⁻¹)
      = Complex.digamma (z + ((512:ℕ):ℂ)) - E 90 (z + ((512:ℕ):ℂ)) := by
    rw [h1]
    ring
  rw [e]
  exact h2

theorem trigamma_shift (z : ℂ) (hz : 0 < z.re) :
    ‖deriv Complex.digamma z
        - (E' 90 (z + ((512:ℕ):ℂ)) + ∑ m ∈ Finset.range 512, ((z + (m:ℂ))⁻¹)^2)‖
      ≤ 1/10^290 := by
  have hV : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : Complex.digamma =ᶠ[𝓝 z] fun w =>
      Complex.digamma (w + ((512:ℕ):ℂ)) - ∑ m ∈ Finset.range 512, (w + (m:ℂ))⁻¹ := by
    filter_upwards [hV.mem_nhds hz] with w hw
    rw [Complex.digamma_apply_add_nat (notPole hw) 512]
    ring
  have hbig : z + ((512:ℕ):ℂ) ∈ U := by
    show 1 < (z + ((512:ℕ):ℂ)).re
    rw [Complex.add_re, Complex.natCast_re]
    push_cast
    linarith
  have hd1 : HasDerivAt (fun w => Complex.digamma (w + ((512:ℕ):ℂ)))
      (deriv Complex.digamma (z + ((512:ℕ):ℂ))) z :=
    (digamma_diff.differentiableAt (U_open.mem_nhds hbig)).hasDerivAt.comp_add_const z _
  have hd2 : HasDerivAt (fun w => ∑ m ∈ Finset.range 512, (w + (m:ℂ))⁻¹)
      (∑ m ∈ Finset.range 512, -(((z + (m:ℂ))⁻¹)^2)) z := by
    refine HasDerivAt.fun_sum (fun m _ => ?_)
    have hne : z + (m:ℂ) ≠ 0 := fun h => notPole hz m (by linear_combination h)
    have h := ((hasDerivAt_id z).add_const (m:ℂ)).inv hne
    refine h.congr_deriv ?_
    simp only [id_eq]
    rw [inv_pow]
    ring
  have h := (hd1.sub hd2).deriv
  have e : deriv Complex.digamma z = deriv Complex.digamma (z + ((512:ℕ):ℂ))
      + ∑ m ∈ Finset.range 512, ((z + (m:ℂ))⁻¹)^2 := by
    rw [hev.deriv_eq]
    refine h.trans ?_
    rw [Finset.sum_neg_distrib, sub_neg_eq_add]
  have h3 := trigamma_512 (z + ((512:ℕ):ℂ)) (by
    rw [Complex.add_re, Complex.natCast_re]
    push_cast
    linarith)
  rw [e, add_sub_add_right_eq_sub]
  exact h3

end CRALP.Digamma
#print axioms CRALP.Digamma.digamma_512
#print axioms CRALP.Digamma.trigamma_512
#print axioms CRALP.Digamma.digamma_shift
#print axioms CRALP.Digamma.trigamma_shift
