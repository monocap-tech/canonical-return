import Reduce

/-! The matrix entries apart from the Gamma integral: prime-term overlaps of sine modes and
pole functions, the pole moments, the pole norm, and the pole term of the form. The formulas
are those of the 046 program and the 122G note. -/

namespace CRALP.Entries

open MeasureTheory Set Finset CRALP.Assembly CRALP.Attachment CRALP.GammaSine
open scoped ComplexConjugate

lemma a_pos' : 0 < a := by unfold a; norm_num

/-! ## Correlation of two functions cut off to the window -/

lemma corr2_window (f g : ℝ → ℝ) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 2*a) :
    corr2 ((Icc (-a) a).indicator f) ((Icc (-a) a).indicator g) h
      = ∫ t in (0:ℝ)..(2*a - h), f (t + h - a) * g (t - a) := by
  have e : (fun x => (Icc (-a) a).indicator f x * (Icc (-a) a).indicator g (x - h))
      = (Icc (-a + h) a).indicator (fun x => f x * g (x - h)) := by
    funext x
    by_cases hx : x ∈ Icc (-a + h) a
    · have m1 : x ∈ Icc (-a) a := ⟨by linarith [hx.1], hx.2⟩
      have m2 : x - h ∈ Icc (-a) a := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [indicator_of_mem hx, indicator_of_mem m1, indicator_of_mem m2]
    · rw [indicator_of_notMem hx]
      by_cases m1 : x ∈ Icc (-a) a
      · have m2 : x - h ∉ Icc (-a) a := fun m2 => hx ⟨by linarith [m2.1], m1.2⟩
        rw [indicator_of_notMem m2, mul_zero]
      · rw [indicator_of_notMem m1, zero_mul]
  unfold corr2
  rw [e, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  have s := intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := 2*a - h)
    (fun x => f x * g (x - h)) (h - a)
  rw [show (0:ℝ) + (h - a) = -a + h by ring, show 2*a - h + (h - a) = a by ring] at s
  rw [← s]
  refine intervalIntegral.integral_congr fun t _ => ?_
  show f (t + (h - a)) * g (t + (h - a) - h) = f (t + h - a) * g (t - a)
  rw [show t + (h - a) = t + h - a by ring, show t + h - a - h = t - a by ring]

/-- Two functions of the same parity have symmetric correlation. -/
lemma corr2_swap {f g : ℝ → ℝ} {s : ℝ} (hs : s ^ 2 = 1) (hf : ∀ x, f (-x) = s * f x)
    (hg : ∀ x, g (-x) = s * g x) (t : ℝ) : corr2 g f t = corr2 f g t := by
  rw [← corr2_refl f g t]
  unfold corr2
  congr 1
  funext x
  show f (-x) * g (-(x - t)) = f x * g (x - t)
  rw [hf, hg]
  linear_combination (f x * g (x - t)) * hs

/-! ## Trigonometric data of one mode -/

lemma sin_2aj (j : ℕ) : Real.sin (v j * (2*a)) = 0 := sin_v j

lemma cos_2aj (j : ℕ) : Real.cos (v j * (2*a)) = (-1) ^ j := cos_v j

lemma sign_sq (j : ℕ) : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

lemma v_pos {j : ℕ} (hj : 1 ≤ j) : 0 < v j := by
  have h : (0:ℝ) < j := by exact_mod_cast hj
  unfold v
  exact div_pos (mul_pos Real.pi_pos h) (mul_pos two_pos a_pos')

lemma mode_ind (j : ℕ) : mode j
    = (Icc (-a) a).indicator (fun x => Real.sin (v j * (x + a)) / Real.sqrt a) := rfl

lemma mode_par (j : ℕ) (x : ℝ) : mode j (-x) = -((-1 : ℝ) ^ j) * mode j x :=
  mode_parity j _ rfl x

/-! ## Sine with sine -/

lemma hd_sin (k c x : ℝ) : HasDerivAt (fun t => Real.sin (k * t + c))
    (k * Real.cos (k * x + c)) x := by
  have h1 : HasDerivAt (fun t => k * t + c) k x := by
    simpa using ((hasDerivAt_id x).const_mul k).add_const c
  simpa [mul_comm] using h1.sin

lemma int_sin_pair (u w h c : ℝ) (hu : Real.sin (u * (2*a)) = 0)
    (hw : Real.sin (w * (2*a)) = 0) (cu : Real.cos (u * (2*a)) = c)
    (cw : Real.cos (w * (2*a)) = c) (hc : c ^ 2 = 1) (m : u - w ≠ 0) (p : u + w ≠ 0) :
    ∫ t in (0:ℝ)..(2*a - h),
      (Real.sin (u * (t + h)) * Real.sin (w * t)
        + Real.sin (w * (t + h)) * Real.sin (u * t))
      = 2 * (w * Real.sin (u * h) - u * Real.sin (w * h)) / (w ^ 2 - u ^ 2) := by
  have m' : w - u ≠ 0 := fun e => m (by linarith)
  have q : w ^ 2 - u ^ 2 ≠ 0 := by
    have e : w ^ 2 - u ^ 2 = (w - u) * (u + w) := by ring
    rw [e]
    exact mul_ne_zero m' p
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun t =>
      (Real.sin ((u - w) * t + u * h) / (u - w)
        - Real.sin ((u + w) * t + u * h) / (u + w)
        + Real.sin ((w - u) * t + w * h) / (w - u)
        - Real.sin ((u + w) * t + w * h) / (u + w)) / 2 := ⟨_, rfl⟩
  have hd : ∀ x ∈ uIcc (0:ℝ) (2*a - h), HasDerivAt F
      (Real.sin (u * (x + h)) * Real.sin (w * x)
        + Real.sin (w * (x + h)) * Real.sin (u * x)) x := by
    intro x _
    rw [hF]
    have d := (((((hd_sin (u - w) (u * h) x).div_const (u - w)).sub
      ((hd_sin (u + w) (u * h) x).div_const (u + w))).add
      ((hd_sin (w - u) (w * h) x).div_const (w - u))).sub
      ((hd_sin (u + w) (w * h) x).div_const (u + w))).div_const 2
    rw [mul_div_cancel_left₀ _ m, mul_div_cancel_left₀ _ p, mul_div_cancel_left₀ _ m',
      mul_div_cancel_left₀ _ p] at d
    refine d.congr_deriv ?_
    have a1 : (u - w) * x + u * h = u * (x + h) - w * x := by ring
    have a2 : (u + w) * x + u * h = u * (x + h) + w * x := by ring
    have a3 : (w - u) * x + w * h = w * (x + h) - u * x := by ring
    have a4 : (u + w) * x + w * h = w * (x + h) + u * x := by ring
    rw [a1, a2, a3, a4, Real.cos_sub, Real.cos_add, Real.cos_sub, Real.cos_add]
    ring
  have hi : IntervalIntegrable (fun t => Real.sin (u * (t + h)) * Real.sin (w * t)
      + Real.sin (w * (t + h)) * Real.sin (u * t)) volume 0 (2*a - h) := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, hF]
  have s0 : Real.sin (u * (2*a) - w * (2*a)) = 0 := by
    rw [Real.sin_sub, hu, hw]
    ring
  have c0 : Real.cos (u * (2*a) - w * (2*a)) = 1 := by
    rw [Real.cos_sub, hu, hw, cu, cw]
    linear_combination hc
  have s0' : Real.sin (w * (2*a) - u * (2*a)) = 0 := by
    rw [Real.sin_sub, hu, hw]
    ring
  have c0' : Real.cos (w * (2*a) - u * (2*a)) = 1 := by
    rw [Real.cos_sub, hu, hw, cu, cw]
    linear_combination hc
  have s1 : Real.sin (u * (2*a) + w * (2*a)) = 0 := by
    rw [Real.sin_add, hu, hw]
    ring
  have c1 : Real.cos (u * (2*a) + w * (2*a)) = 1 := by
    rw [Real.cos_add, hu, hw, cu, cw]
    linear_combination hc
  have t1 : Real.sin ((u - w) * (2*a - h) + u * h) = Real.sin (w * h) := by
    rw [show (u - w) * (2*a - h) + u * h = w * h + (u * (2*a) - w * (2*a)) by ring,
      Real.sin_add, s0, c0]
    ring
  have t2 : Real.sin ((u + w) * (2*a - h) + u * h) = -Real.sin (w * h) := by
    rw [show (u + w) * (2*a - h) + u * h = (u * (2*a) + w * (2*a)) - w * h by ring,
      Real.sin_sub, s1, c1]
    ring
  have t3 : Real.sin ((w - u) * (2*a - h) + w * h) = Real.sin (u * h) := by
    rw [show (w - u) * (2*a - h) + w * h = u * h + (w * (2*a) - u * (2*a)) by ring,
      Real.sin_add, s0', c0']
    ring
  have t4 : Real.sin ((u + w) * (2*a - h) + w * h) = -Real.sin (u * h) := by
    rw [show (u + w) * (2*a - h) + w * h = (u * (2*a) + w * (2*a)) - u * h by ring,
      Real.sin_sub, s1, c1]
    ring
  simp only [t1, t2, t3, t4, mul_zero, zero_add]
  have n1 : w - u = -(u - w) := by ring
  rw [n1, div_neg]
  have n2 : w ^ 2 - u ^ 2 = -((u - w) * (u + w)) := by ring
  rw [n2, div_neg]
  field_simp
  ring

lemma int_sin_diag (u h c : ℝ) (hu : Real.sin (u * (2*a)) = 0)
    (cu : Real.cos (u * (2*a)) = c) (hc : c ^ 2 = 1) (u0 : u ≠ 0) :
    ∫ t in (0:ℝ)..(2*a - h), 2 * (Real.sin (u * (t + h)) * Real.sin (u * t))
      = (2*a - h) * Real.cos (u * h) + Real.sin (u * h) / u := by
  have u2 : 2 * u ≠ 0 := mul_ne_zero two_ne_zero u0
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun t =>
      t * Real.cos (u * h) - Real.sin (2 * u * t + u * h) / (2 * u) := ⟨_, rfl⟩
  have hd : ∀ x ∈ uIcc (0:ℝ) (2*a - h), HasDerivAt F
      (2 * (Real.sin (u * (x + h)) * Real.sin (u * x))) x := by
    intro x _
    rw [hF]
    have d := ((hasDerivAt_id x).mul_const (Real.cos (u * h))).sub
      ((hd_sin (2 * u) (u * h) x).div_const (2 * u))
    rw [mul_div_cancel_left₀ _ u2, one_mul] at d
    refine d.congr_deriv ?_
    have a1 : u * h = u * (x + h) - u * x := by ring
    have a2 : 2 * u * x + u * h = u * (x + h) + u * x := by ring
    rw [a2]
    conv_lhs => arg 1; rw [a1]
    rw [Real.cos_sub, Real.cos_add]
    ring
  have hi : IntervalIntegrable
      (fun t => 2 * (Real.sin (u * (t + h)) * Real.sin (u * t))) volume 0 (2*a - h) := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, hF]
  have s2 : Real.sin (2 * (u * (2*a))) = 0 := by
    rw [Real.sin_two_mul, hu]
    ring
  have c2 : Real.cos (2 * (u * (2*a))) = 1 := by
    rw [Real.cos_two_mul, cu, hc]
    ring
  have t1 : Real.sin (2 * u * (2*a - h) + u * h) = -Real.sin (u * h) := by
    rw [show 2 * u * (2*a - h) + u * h = 2 * (u * (2*a)) - u * h by ring,
      Real.sin_sub, s2, c2]
    ring
  simp only [t1, mul_zero, zero_add, zero_mul, zero_sub]
  field_simp
  ring

lemma corr2_modes (i j : ℕ) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 2*a) :
    corr2 (mode i) (mode j) h
      = (∫ t in (0:ℝ)..(2*a - h), Real.sin (v i * (t + h)) * Real.sin (v j * t)) / a := by
  rw [mode_ind, mode_ind, corr2_window _ _ h h0 h1, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun t _ => ?_
  show Real.sin (v i * (t + h - a + a)) / Real.sqrt a
      * (Real.sin (v j * (t - a + a)) / Real.sqrt a) = _
  rw [show t + h - a + a = t + h by ring, show t - a + a = t by ring, div_mul_div_comm,
    sqrt_a_sq]

/-- Symmetrised overlap of two distinct modes of one parity. -/
theorem overlap_ne (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j)
    (hp : (-1 : ℝ) ^ i = (-1) ^ j) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 2*a) :
    corr2 (mode i) (mode j) h + corr2 (mode j) (mode i) h
      = 2 / a * (v j * Real.sin (v i * h) - v i * Real.sin (v j * h))
          / (v j ^ 2 - v i ^ 2) := by
  have ha := a_pos'.ne'
  have vne : v i ≠ v j := by
    intro e
    apply hij
    have e2 : (i : ℝ) * Real.pi = (j : ℝ) * Real.pi := by
      rw [← v_mul i, ← v_mul j, e]
    exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero e2
  have m : v i - v j ≠ 0 := sub_ne_zero.mpr vne
  have p : v i + v j ≠ 0 := (add_pos (v_pos hi) (v_pos hj)).ne'
  have key := int_sin_pair (v i) (v j) h ((-1) ^ j) (sin_2aj i) (sin_2aj j)
    (by rw [cos_2aj, hp]) (cos_2aj j) (sign_sq j) m p
  have ci : IntervalIntegrable
      (fun t => Real.sin (v i * (t + h)) * Real.sin (v j * t)) volume 0 (2*a - h) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have cj : IntervalIntegrable
      (fun t => Real.sin (v j * (t + h)) * Real.sin (v i * t)) volume 0 (2*a - h) := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [corr2_modes i j h h0 h1, corr2_modes j i h h0 h1, ← add_div,
    ← intervalIntegral.integral_add ci cj, key]
  ring

/-- Symmetrised overlap of a mode with itself. -/
theorem overlap_diag (j : ℕ) (hj : 1 ≤ j) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 2*a) :
    corr2 (mode j) (mode j) h + corr2 (mode j) (mode j) h
      = ((2*a - h) * Real.cos (v j * h) + Real.sin (v j * h) / v j) / a := by
  have key := int_sin_diag (v j) h ((-1) ^ j) (sin_2aj j) (cos_2aj j) (sign_sq j)
    (v_pos hj).ne'
  rw [intervalIntegral.integral_const_mul] at key
  rw [corr2_modes j j h h0 h1, ← add_div, ← two_mul, key]

/-! ## The pole function -/

/-- The smooth pole function and its derivative, in the centred variable. -/
noncomputable def P (e : Bool) (x : ℝ) : ℝ := if e then Real.cosh (x/2) else Real.sinh (x/2)

noncomputable def P' (e : Bool) (x : ℝ) : ℝ :=
  (if e then Real.sinh (x/2) else Real.cosh (x/2)) / 2

/-- The sign of the pole function under reflection. -/
noncomputable def sg (e : Bool) : ℝ := if e then 1 else -1

lemma sg_sq (e : Bool) : sg e ^ 2 = 1 := by cases e <;> simp [sg]

lemma pole_ind (e : Bool) : poleFn e = (Icc (-a) a).indicator (P e) := rfl

lemma pole_par (e : Bool) (x : ℝ) : poleFn e (-x) = sg e * poleFn e x := pole_parity e x

lemma P_cont (e : Bool) : Continuous (P e) := by
  unfold P
  cases e <;> simp <;> fun_prop

lemma P'_cont (e : Bool) : Continuous (P' e) := by
  unfold P'
  cases e <;> simp <;> fun_prop

lemma P_deriv (e : Bool) (x : ℝ) : HasDerivAt (P e) (P' e x) x := by
  have h : HasDerivAt (fun y : ℝ => y/2) (1/2) x := (hasDerivAt_id x).div_const 2
  cases e
  · have e1 : P false = fun y => Real.sinh (y/2) := by funext y; simp [P]
    rw [e1]
    exact h.sinh.congr_deriv (by simp [P']; ring)
  · have e1 : P true = fun y => Real.cosh (y/2) := by funext y; simp [P]
    rw [e1]
    exact h.cosh.congr_deriv (by simp [P']; ring)

lemma P'_deriv (e : Bool) (x : ℝ) : HasDerivAt (P' e) (P e x / 4) x := by
  have h : HasDerivAt (fun y : ℝ => y/2) (1/2) x := (hasDerivAt_id x).div_const 2
  cases e
  · have e1 : P' false = fun y => Real.cosh (y/2) / 2 := by funext y; simp [P']
    rw [e1]
    exact (h.cosh.div_const 2).congr_deriv (by simp [P]; ring)
  · have e1 : P' true = fun y => Real.sinh (y/2) / 2 := by funext y; simp [P']
    rw [e1]
    exact (h.sinh.div_const 2).congr_deriv (by simp [P]; ring)

lemma P_end (e : Bool) : P e a = sg e * P e (-a) := by
  cases e <;> simp [P, sg, neg_div, Real.cosh_neg, Real.sinh_neg]

lemma P'_end (e : Bool) : P' e a = -(sg e) * P' e (-a) := by
  cases e <;> simp [P', sg, neg_div, Real.cosh_neg, Real.sinh_neg]

/-! ## Sine with pole -/

lemma corr2_pole_mode (e : Bool) (j : ℕ) (hj : -((-1 : ℝ) ^ j) = sg e)
    (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 2*a) :
    corr2 (poleFn e) (mode j) h
      = (v j * (P e (h - a) + P e (-a) * Real.cos (v j * h))
          - P' e (-a) * Real.sin (v j * h)) / (Real.sqrt a * (v j ^ 2 + 1/4)) := by
  have hq : v j ^ 2 + 1/4 ≠ 0 := (by positivity : (0:ℝ) < v j ^ 2 + 1/4).ne'
  have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr a_pos').ne'
  have step : corr2 (poleFn e) (mode j) h
      = (∫ t in (0:ℝ)..(2*a - h), P e (t + h - a) * Real.sin (v j * t)) / Real.sqrt a := by
    rw [pole_ind, mode_ind, corr2_window _ _ h h0 h1, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun t _ => ?_
    show P e (t + h - a) * (Real.sin (v j * (t - a + a)) / Real.sqrt a) = _
    rw [show t - a + a = t by ring, mul_div_assoc]
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun t =>
      (P' e (t + h - a) * Real.sin (v j * t)
        - v j * (P e (t + h - a) * Real.cos (v j * t))) / (v j ^ 2 + 1/4) := ⟨_, rfl⟩
  have hd : ∀ x ∈ uIcc (0:ℝ) (2*a - h), HasDerivAt F
      (P e (x + h - a) * Real.sin (v j * x)) x := by
    intro x _
    rw [hF]
    have sh : HasDerivAt (fun t : ℝ => t + h - a) 1 x :=
      ((hasDerivAt_id x).add_const h).sub_const a
    have d1 : HasDerivAt (fun t => P' e (t + h - a)) (P e (x + h - a) / 4) x := by
      have c := HasDerivAt.comp x (P'_deriv e (x + h - a)) sh
      rw [mul_one] at c
      exact c
    have d0 : HasDerivAt (fun t => P e (t + h - a)) (P' e (x + h - a)) x := by
      have c := HasDerivAt.comp x (P_deriv e (x + h - a)) sh
      rw [mul_one] at c
      exact c
    have lin : HasDerivAt (fun t : ℝ => v j * t) (v j) x := by
      simpa using (hasDerivAt_id x).const_mul (v j)
    have d := ((d1.mul lin.sin).sub ((d0.mul lin.cos).const_mul (v j))).div_const
      (v j ^ 2 + 1/4)
    refine d.congr_deriv ?_
    rw [div_eq_iff hq]
    ring
  have hi : IntervalIntegrable
      (fun t => P e (t + h - a) * Real.sin (v j * t)) volume 0 (2*a - h) := by
    apply Continuous.intervalIntegrable
    exact ((P_cont e).comp (by fun_prop)).mul (by fun_prop)
  rw [step, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, hF]
  have e1 : 2*a - h + h - a = a := by ring
  have sinT : Real.sin (v j * (2*a - h)) = sg e * Real.sin (v j * h) := by
    rw [mul_sub, Real.sin_sub, sin_2aj, cos_2aj, ← hj]
    ring
  have cosT : Real.cos (v j * (2*a - h)) = -(sg e) * Real.cos (v j * h) := by
    rw [mul_sub, Real.cos_sub, sin_2aj, cos_2aj, ← hj]
    ring
  have z : (0:ℝ) + h - a = h - a := by ring
  simp only [e1, sinT, cosT, z, P_end, P'_end, mul_zero, Real.sin_zero, Real.cos_zero,
    mul_one, zero_sub]
  field_simp
  linear_combination (v j * P e (-a) * Real.cos (v j * h)
    - P' e (-a) * Real.sin (v j * h)) * sg_sq e

/-- Symmetrised overlap of a sine mode with the pole function of the same parity. -/
theorem overlap_pole (e : Bool) (j : ℕ) (hj : -((-1 : ℝ) ^ j) = sg e)
    (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 2*a) :
    corr2 (mode j) (poleFn e) h + corr2 (poleFn e) (mode j) h
      = 2 * (v j * (P e (h - a) + P e (-a) * Real.cos (v j * h))
          - P' e (-a) * Real.sin (v j * h)) / (Real.sqrt a * (v j ^ 2 + 1/4)) := by
  have pm : ∀ x, mode j (-x) = sg e * mode j x := by
    intro x
    rw [mode_par, hj]
  rw [corr2_swap (sg_sq e) (pole_par e) pm h, corr2_pole_mode e j hj h h0 h1]
  ring

/-- The pole moment of a mode: the `c_j` of the records. -/
theorem pole_moment (e : Bool) (j : ℕ) (hj : -((-1 : ℝ) ^ j) = sg e) :
    ∫ x, mode j x * poleFn e x
      = 2 * v j * P e (-a) / (Real.sqrt a * (v j ^ 2 + 1/4)) := by
  have e0 : ∫ x, mode j x * poleFn e x = corr2 (mode j) (poleFn e) 0 := by
    unfold corr2
    simp only [sub_zero]
  have pm : ∀ x, mode j (-x) = sg e * mode j x := by
    intro x
    rw [mode_par, hj]
  rw [e0, corr2_swap (sg_sq e) (pole_par e) pm 0,
    corr2_pole_mode e j hj 0 le_rfl (by linarith [a_pos'])]
  rw [zero_sub, mul_zero, Real.cos_zero, Real.sin_zero]
  ring

/-! ## Pole with pole -/

theorem overlap_pole_pole (e : Bool) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 2*a) :
    corr2 (poleFn e) (poleFn e) h + corr2 (poleFn e) (poleFn e) h
      = 2 * Real.sinh (a - h/2) + sg e * ((2*a - h) * Real.cosh (h/2)) := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun t =>
      Real.sinh (t - a + h/2) / 2 + sg e * (t * Real.cosh (h/2) / 2) := ⟨_, rfl⟩
  have hd : ∀ x ∈ uIcc (0:ℝ) (2*a - h), HasDerivAt F
      (P e (x + h - a) * P e (x - a)) x := by
    intro x _
    rw [hF]
    have sh : HasDerivAt (fun t : ℝ => t - a + h/2) 1 x :=
      ((hasDerivAt_id x).sub_const a).add_const (h/2)
    have d := (sh.sinh.div_const 2).add
      ((((hasDerivAt_id x).mul_const (Real.cosh (h/2))).div_const 2).const_mul (sg e))
    refine d.congr_deriv ?_
    have a1 : x - a + h/2 = (x + h - a)/2 + (x - a)/2 := by ring
    have a2 : h/2 = (x + h - a)/2 - (x - a)/2 := by ring
    rw [a1]
    conv_lhs => arg 2; arg 2; arg 1; arg 2; arg 1; rw [a2]
    cases e
    · simp only [P, sg, Bool.false_eq_true, if_false]
      rw [Real.cosh_add, Real.cosh_sub]
      ring
    · simp only [P, sg, if_true]
      rw [Real.cosh_add, Real.cosh_sub]
      ring
  have hi : IntervalIntegrable
      (fun t => P e (t + h - a) * P e (t - a)) volume 0 (2*a - h) := by
    apply Continuous.intervalIntegrable
    exact ((P_cont e).comp (by fun_prop)).mul ((P_cont e).comp (by fun_prop))
  have c : corr2 (poleFn e) (poleFn e) h
      = ∫ t in (0:ℝ)..(2*a - h), P e (t + h - a) * P e (t - a) := by
    rw [pole_ind, corr2_window _ _ h h0 h1]
  rw [c, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, hF]
  have e1 : 2*a - h - a + h/2 = a - h/2 := by ring
  have e2 : (0:ℝ) - a + h/2 = -(a - h/2) := by ring
  simp only [e1, e2, Real.sinh_neg, zero_mul, zero_div, mul_zero, add_zero]
  ring

/-- The squared norm of the pole function: the `Bmass` of the records. -/
theorem pole_mass (e : Bool) : ∫ x, poleFn e x ^ 2 = Real.sinh a + sg e * a := by
  have e0 : ∫ x, poleFn e x ^ 2 = corr2 (poleFn e) (poleFn e) 0 := by
    unfold corr2
    simp only [sub_zero, sq]
  have h := overlap_pole_pole e 0 le_rfl (by linarith [a_pos'])
  rw [zero_div, sub_zero, Real.cosh_zero, sub_zero, mul_one] at h
  rw [e0]
  linear_combination h / 2

/-! ## The prime sum has seven terms -/

lemma log_far (n : ℕ) (hn : 10 ≤ n) : 2 * a < Real.log n := by
  have h1 : Real.log 10 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have h2 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have := Real.log_two_gt_d9
  have := PrimeNorm.log5.1
  unfold a
  norm_num at *
  linarith

/-- Each of the seven shifts lies inside the window width. -/
lemma log_mem (n : ℕ) (hn : n ∈ PrimeNorm.S) : 0 ≤ Real.log n ∧ Real.log n ≤ 2*a := by
  have h : 1 ≤ n ∧ n ≤ 9 := by
    simp only [PrimeNorm.S, Finset.mem_insert, Finset.mem_singleton] at hn
    omega
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast h.1
  have h2 : (n:ℝ) ≤ 9 := by exact_mod_cast h.2
  refine ⟨Real.log_nonneg h1, le_trans (Real.log_le_log (by linarith) h2) ?_⟩
  have e : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_three_lt_d9
  unfold a
  norm_num at *
  linarith

theorem prime_sum {f g : ℝ → ℝ} (hf : Dom f) (hg : Dom g) :
    ∑' n : ℕ, primeTerm f g n = ∑ n ∈ PrimeNorm.S, primeTerm f g n := by
  refine tsum_eq_sum fun n hn => ?_
  unfold primeTerm
  rcases lt_or_ge n 10 with h | h
  · have hv : ArithmeticFunction.vonMangoldt n = 0 := by
      simp only [PrimeNorm.S, Finset.mem_insert, Finset.mem_singleton] at hn
      have : n = 0 ∨ n = 1 ∨ n = 6 := by omega
      rcases this with rfl | rfl | rfl
      · simp
      · simp
      · exact PrimeNorm.vonMangoldt_six
    rw [hv, zero_div, zero_mul]
  · rw [corr2_far hf hg _ (log_far n h), corr2_far hg hf _ (log_far n h), add_zero,
      mul_zero]

/-- The weights of the seven terms are the records' `log p`. -/
theorem weights :
    ArithmeticFunction.vonMangoldt 2 = Real.log 2
    ∧ ArithmeticFunction.vonMangoldt 3 = Real.log 3
    ∧ ArithmeticFunction.vonMangoldt 4 = Real.log 2
    ∧ ArithmeticFunction.vonMangoldt 5 = Real.log 5
    ∧ ArithmeticFunction.vonMangoldt 7 = Real.log 7
    ∧ ArithmeticFunction.vonMangoldt 8 = Real.log 2
    ∧ ArithmeticFunction.vonMangoldt 9 = Real.log 3 := by
  have p2 := ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two
  have p3 := ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three
  have p5 := ArithmeticFunction.vonMangoldt_apply_prime (show Nat.Prime 5 by norm_num)
  have p7 := ArithmeticFunction.vonMangoldt_apply_prime (show Nat.Prime 7 by norm_num)
  refine ⟨by simpa using p2, by simpa using p3, ?_, by simpa using p5,
    by simpa using p7, ?_, ?_⟩
  · rw [show (4:ℕ) = 2 ^ 2 by norm_num,
      ArithmeticFunction.vonMangoldt_apply_pow (by norm_num)]
    simpa using p2
  · rw [show (8:ℕ) = 2 ^ 3 by norm_num,
      ArithmeticFunction.vonMangoldt_apply_pow (by norm_num)]
    simpa using p2
  · rw [show (9:ℕ) = 3 ^ 2 by norm_num,
      ArithmeticFunction.vonMangoldt_apply_pow (by norm_num)]
    simpa using p3

/-! ## The prime term of each kind of entry -/

/-- The weight `Λ n / √n` of one prime-power term. -/
noncomputable def W (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n / Real.sqrt n

theorem prime_modes_ne (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j)
    (hp : (-1 : ℝ) ^ i = (-1) ^ j) :
    ∑' n : ℕ, primeTerm (mode i) (mode j) n
      = ∑ n ∈ PrimeNorm.S, W n * (2 / a * (v j * Real.sin (v i * Real.log n)
          - v i * Real.sin (v j * Real.log n)) / (v j ^ 2 - v i ^ 2)) := by
  rw [prime_sum (mode_dom i) (mode_dom j)]
  refine Finset.sum_congr rfl fun n hn => ?_
  unfold primeTerm W
  rw [overlap_ne i j hi hj hij hp _ (log_mem n hn).1 (log_mem n hn).2]

theorem prime_modes_diag (j : ℕ) (hj : 1 ≤ j) :
    ∑' n : ℕ, primeTerm (mode j) (mode j) n
      = ∑ n ∈ PrimeNorm.S, W n * (((2*a - Real.log n) * Real.cos (v j * Real.log n)
          + Real.sin (v j * Real.log n) / v j) / a) := by
  rw [prime_sum (mode_dom j) (mode_dom j)]
  refine Finset.sum_congr rfl fun n hn => ?_
  unfold primeTerm W
  rw [overlap_diag j hj _ (log_mem n hn).1 (log_mem n hn).2]

theorem prime_mode_pole (e : Bool) (j : ℕ) (hj : -((-1 : ℝ) ^ j) = sg e) :
    ∑' n : ℕ, primeTerm (mode j) (poleFn e) n
      = ∑ n ∈ PrimeNorm.S, W n * (2 * (v j * (P e (Real.log n - a)
          + P e (-a) * Real.cos (v j * Real.log n))
          - P' e (-a) * Real.sin (v j * Real.log n))
            / (Real.sqrt a * (v j ^ 2 + 1/4))) := by
  rw [prime_sum (mode_dom j) (pole_dom e)]
  refine Finset.sum_congr rfl fun n hn => ?_
  unfold primeTerm W
  rw [overlap_pole e j hj _ (log_mem n hn).1 (log_mem n hn).2]

theorem prime_pole_pole (e : Bool) :
    ∑' n : ℕ, primeTerm (poleFn e) (poleFn e) n
      = ∑ n ∈ PrimeNorm.S, W n * (2 * Real.sinh (a - Real.log n / 2)
          + sg e * ((2*a - Real.log n) * Real.cosh (Real.log n / 2))) := by
  rw [prime_sum (pole_dom e) (pole_dom e)]
  refine Finset.sum_congr rfl fun n hn => ?_
  unfold primeTerm W
  rw [overlap_pole_pole e _ (log_mem n hn).1 (log_mem n hn).2]

/-! ## The pole term of the form -/

lemma FT_pole_point {f : ℝ → ℝ} (hf : Dom f) (e : Bool)
    (hp : ∀ x, f (-x) = sg e * f x) (τ : ℝ) (hτ : τ ^ 2 = 1) :
    FT f (-(τ : ℂ) * (Complex.I / 2))
      = (((if e then 1 else τ) * ∫ x, f x * poleFn e x : ℝ) : ℂ) := by
  have ht : τ = 1 ∨ τ = -1 := sq_eq_one_iff.mp hτ
  have kern : ∀ u : ℝ, (f u : ℂ)
      * Complex.exp (Complex.I * (-(τ : ℂ) * (Complex.I / 2)) * (u : ℂ))
      = ((f u * Real.exp (τ * u / 2) : ℝ) : ℂ) := by
    intro u
    have : Complex.I * (-(τ : ℂ) * (Complex.I / 2)) * (u : ℂ)
        = ((τ * u / 2 : ℝ) : ℂ) := by
      push_cast
      linear_combination (-(τ : ℂ) * (u : ℂ) / 2) * Complex.I_sq
    rw [this, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  unfold FT
  simp only [kern]
  rw [integral_complex_ofReal]
  congr 1
  -- split the exponential into its even and odd halves
  have split : ∀ u : ℝ, f u * Real.exp (τ * u / 2)
      = f u * Real.cosh (u/2) + τ * (f u * Real.sinh (u/2)) := by
    intro u
    rcases ht with rfl | rfl
    · rw [one_mul, one_mul, ← mul_add, Real.cosh_add_sinh]
    · rw [show (-1 : ℝ) * u / 2 = -(u/2) by ring, ← Real.cosh_sub_sinh]
      ring
  have ic : ∀ g : ℝ → ℝ, Continuous g → Integrable (fun u => f u * g u) := by
    intro g hg
    have m : MemLp ((Icc (-a) a).indicator g) 2 volume := by
      rw [memLp_indicator_iff_restrict measurableSet_Icc]
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := -a) (b := a)).exists_bound_of_continuousOn
        hg.continuousOn
      exact MemLp.of_bound hg.aestronglyMeasurable C
        ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hC))
    have i := MemLp.integrable_mul hf.1 m
    refine i.congr (Filter.Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ Icc (-a) a
    · simp only [Pi.mul_apply, indicator_of_mem hu]
    · simp only [Pi.mul_apply, hf.2.1 u hu, zero_mul]
  have ec : Continuous fun u : ℝ => Real.cosh (u/2) := by fun_prop
  have es : Continuous fun u : ℝ => Real.sinh (u/2) := by fun_prop
  have win : ∀ u, f u * poleFn e u = f u * P e u := by
    intro u
    by_cases hu : u ∈ Icc (-a) a
    · rw [pole_ind, indicator_of_mem hu]
    · rw [hf.2.1 u hu, zero_mul, zero_mul]
  simp only [split, win]
  rw [integral_add (ic _ ec) ((ic _ es).const_mul τ), integral_const_mul]
  cases e
  · have z : ∫ u, f u * Real.cosh (u/2) = 0 := by
      refine Tail.odd_integral _ fun x => ?_
      rw [hp, neg_div, Real.cosh_neg]
      simp [sg]
    have w : (fun u => f u * P false u) = fun u => f u * Real.sinh (u/2) := by
      funext u
      simp [P]
    rw [z, w]
    simp
  · have z : ∫ u, f u * Real.sinh (u/2) = 0 := by
      refine Tail.odd_integral _ fun x => ?_
      rw [hp, neg_div, Real.sinh_neg]
      simp [sg]
    have w : (fun u => f u * P true u) = fun u => f u * Real.cosh (u/2) := by
      funext u
      simp [P]
    rw [z, w]
    simp

/-- On one parity the pole term is twice the sign times the product of the pole moments. -/
theorem pole_term {f g : ℝ → ℝ} (hf : Dom f) (hg : Dom g) (e : Bool)
    (pf : ∀ x, f (-x) = sg e * f x) (pg : ∀ x, g (-x) = sg e * g x) :
    poleB f g = 2 * sg e * (∫ x, f x * poleFn e x) * ∫ x, g x * poleFn e x := by
  have key : ∀ u : ℝ → ℝ, Dom u → (∀ x, u (-x) = sg e * u x) →
      FT u (Complex.I / 2) = ((sg e * ∫ x, u x * poleFn e x : ℝ) : ℂ)
        ∧ FT u (-Complex.I / 2) = ((∫ x, u x * poleFn e x : ℝ) : ℂ) := by
    intro u hu pu
    have h1 := FT_pole_point hu e pu (-1) (by norm_num)
    have h2 := FT_pole_point hu e pu 1 (by norm_num)
    have z1 : -((-1 : ℝ) : ℂ) * (Complex.I / 2) = Complex.I / 2 := by push_cast; ring
    have z2 : -((1 : ℝ) : ℂ) * (Complex.I / 2) = -Complex.I / 2 := by push_cast; ring
    rw [z1] at h1
    rw [z2] at h2
    refine ⟨?_, ?_⟩
    · rw [h1]
      cases e <;> simp [sg]
    · rw [h2]
      cases e <;> simp
  obtain ⟨f1, f2⟩ := key f hf pf
  obtain ⟨g1, g2⟩ := key g hg pg
  unfold poleB
  rw [f1, f2, g1, g2, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
  ring

end CRALP.Entries

#print axioms CRALP.Entries.overlap_ne
#print axioms CRALP.Entries.overlap_diag
#print axioms CRALP.Entries.overlap_pole
#print axioms CRALP.Entries.pole_moment
#print axioms CRALP.Entries.overlap_pole_pole
#print axioms CRALP.Entries.pole_mass
#print axioms CRALP.Entries.prime_sum
#print axioms CRALP.Entries.log_mem
#print axioms CRALP.Entries.weights
#print axioms CRALP.Entries.pole_term
#print axioms CRALP.Entries.prime_modes_ne
#print axioms CRALP.Entries.prime_modes_diag
#print axioms CRALP.Entries.prime_mode_pole
#print axioms CRALP.Entries.prime_pole_pole
