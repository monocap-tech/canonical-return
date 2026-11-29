import ReturnBridge

/-! The remaining attachment fields of `CRALP.Assembly.Unproven`: the domain as a submodule,
the symmetric bilinear form, and the even/odd split. Joined to the sector argument, the only
unproven inputs left are the two sector inputs. This file proves no positivity. -/

namespace CRALP.Attachment

open MeasureTheory Set
open scoped ComplexConjugate Real

/-! ## 1. The transform on the domain -/

theorem integ {u : ℝ → ℝ} (hu : Assembly.Dom u) (z : ℂ) :
    Integrable (fun x : ℝ => (u x : ℂ) * Complex.exp (Complex.I * z * (x : ℂ))) := by
  have hi : Integrable u := ReturnBridge.dom_integrable hu
  apply (hi.norm.mul_const (Real.exp (|z.im| * Assembly.a))).mono'
  · exact hi.ofReal.aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by fun_prop))
  · filter_upwards with x
    by_cases hx : x ∈ Set.Icc (-Assembly.a) Assembly.a
    · rw [norm_mul, Complex.norm_real, Complex.norm_exp]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      have e : (Complex.I * z * (x : ℂ)).re = -(z.im * x) := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [e]
      have hxa : |x| ≤ Assembly.a := abs_le.mpr ⟨hx.1, hx.2⟩
      calc -(z.im * x) ≤ |z.im * x| := neg_le_abs _
        _ = |z.im| * |x| := abs_mul _ _
        _ ≤ |z.im| * Assembly.a := mul_le_mul_of_nonneg_left hxa (abs_nonneg _)
    · rw [hu.2.1 x hx]
      simp

theorem FT_add {u v : ℝ → ℝ} (hu : Assembly.Dom u) (hv : Assembly.Dom v) (z : ℂ) :
    Assembly.FT (u + v) z = Assembly.FT u z + Assembly.FT v z := by
  unfold Assembly.FT
  rw [← integral_add (integ hu z) (integ hv z)]
  congr 1
  funext x
  rw [Pi.add_apply]
  push_cast
  ring

theorem FT_smul (c : ℝ) (u : ℝ → ℝ) (z : ℂ) :
    Assembly.FT (c • u) z = (c : ℂ) * Assembly.FT u z := by
  unfold Assembly.FT
  rw [← integral_const_mul]
  congr 1
  funext x
  rw [Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem logw_nonneg (r : ℝ) : 0 ≤ Real.log (1 + |r|) :=
  Real.log_nonneg (le_add_of_nonneg_right (abs_nonneg r))

theorem logw_continuous : Continuous (fun r : ℝ => Real.log (1 + |r|)) :=
  Continuous.log (by fun_prop) (fun r => by positivity)

/-! ## 2. The domain is a submodule -/

theorem dom_add {u v : ℝ → ℝ} (hu : Assembly.Dom u) (hv : Assembly.Dom v) :
    Assembly.Dom (u + v) := by
  refine ⟨hu.1.add hv.1, ?_, ?_⟩
  · intro x hx
    rw [Pi.add_apply, hu.2.1 x hx, hv.2.1 x hx, add_zero]
  · apply ((hu.2.2.add hv.2.2).const_mul 2).mono'
    · have e : (fun r : ℝ => Assembly.FT (u + v) (r : ℂ))
          = fun r : ℝ => Assembly.FT u (r : ℂ) + Assembly.FT v (r : ℂ) :=
        funext fun r => FT_add hu hv _
      have hc : Continuous (fun r : ℝ => Assembly.FT (u + v) (r : ℂ)) := by
        rw [e]
        exact (ReturnBridge.FT_continuous hu).add (ReturnBridge.FT_continuous hv)
      exact (logw_continuous.mul (hc.norm.pow 2)).aestronglyMeasurable
    · filter_upwards with r
      have hl := logw_nonneg r
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hl (sq_nonneg _))]
      simp only [Pi.add_apply]
      rw [FT_add hu hv, ← mul_add, mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ hl
      have h := pow_le_pow_left₀ (norm_nonneg _)
        (norm_add_le (Assembly.FT u (r : ℂ)) (Assembly.FT v (r : ℂ))) 2
      nlinarith [sq_nonneg (‖Assembly.FT u (r : ℂ)‖ - ‖Assembly.FT v (r : ℂ)‖)]

theorem dom_smul (c : ℝ) {u : ℝ → ℝ} (hu : Assembly.Dom u) : Assembly.Dom (c • u) := by
  refine ⟨hu.1.const_smul c, ?_, ?_⟩
  · intro x hx
    rw [Pi.smul_apply, hu.2.1 x hx, smul_zero]
  · apply (hu.2.2.const_mul (c ^ 2)).congr
    filter_upwards with r
    rw [FT_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring

def D : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | Assembly.Dom f}
  add_mem' := fun hu hv => dom_add hu hv
  zero_mem' := ReturnBridge.zero_dom
  smul_mem' := fun c _ hu => dom_smul c hu

theorem mem_D (f : ℝ → ℝ) : f ∈ D ↔ Assembly.Dom f := Iff.rfl

/-! ## 3. The symmetric bilinear form -/

noncomputable def corr2 (f g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x : ℝ, f x * g (x - t)

noncomputable def poleB (f g : ℝ → ℝ) : ℝ :=
  (Assembly.FT f (Complex.I / 2) * conj (Assembly.FT g (-Complex.I / 2))
    + Assembly.FT g (Complex.I / 2) * conj (Assembly.FT f (-Complex.I / 2))).re

noncomputable def primeTerm (f g : ℝ → ℝ) (n : ℕ) : ℝ :=
  (ArithmeticFunction.vonMangoldt n / Real.sqrt n)
    * (corr2 f g (Real.log n) + corr2 g f (Real.log n))

noncomputable def gammaInt (f g : ℝ → ℝ) (r : ℝ) : ℝ :=
  (Assembly.FT f (r : ℂ) * conj (Assembly.FT g (r : ℂ))).re * Assembly.gammaBracket r

noncomputable def Wb (f g : ℝ → ℝ) : ℝ :=
  poleB f g - (∑' n : ℕ, primeTerm f g n)
    + (1 / (2 * Real.pi)) * ∫ r : ℝ, gammaInt f g r

theorem Wb_diag (f : ℝ → ℝ) : Wb f f = Assembly.Wlit f := by
  have h1 : poleB f f = 2 * (Assembly.FT f (Complex.I / 2)
      * conj (Assembly.FT f (-Complex.I / 2))).re := by
    unfold poleB
    rw [Complex.add_re]
    ring
  have h2 : ∀ n : ℕ, primeTerm f f n
      = (ArithmeticFunction.vonMangoldt n / Real.sqrt n)
        * (2 * Assembly.corr f (Real.log n)) := by
    intro n
    unfold primeTerm
    have e : corr2 f f (Real.log n) = Assembly.corr f (Real.log n) := rfl
    rw [e]
    ring
  have h3 : ∀ r : ℝ, gammaInt f f r
      = ‖Assembly.FT f (r : ℂ)‖ ^ 2 * Assembly.gammaBracket r := by
    intro r
    unfold gammaInt
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  unfold Wb Assembly.Wlit
  rw [h1, tsum_congr h2, integral_congr_ae (Filter.Eventually.of_forall h3)]

theorem Wb_symm (f g : ℝ → ℝ) : Wb f g = Wb g f := by
  have h1 : poleB f g = poleB g f := by
    unfold poleB
    rw [add_comm]
  have h2 : ∀ n : ℕ, primeTerm f g n = primeTerm g f n := by
    intro n
    unfold primeTerm
    rw [add_comm]
  have h3 : ∀ r : ℝ, gammaInt f g r = gammaInt g f r := by
    intro r
    unfold gammaInt
    congr 1
    rw [Complex.mul_re, Complex.mul_re, Complex.conj_re, Complex.conj_re,
      Complex.conj_im, Complex.conj_im]
    ring
  unfold Wb
  rw [h1, tsum_congr h2, integral_congr_ae (Filter.Eventually.of_forall h3)]

theorem corr_int {f g : ℝ → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (t : ℝ) :
    Integrable (fun x => f x * g (x - t)) :=
  hf.integrable_mul (hg.comp_measurePreserving (measurePreserving_sub_right volume t))

theorem corr2_far {f g : ℝ → ℝ} (hf : Assembly.Dom f) (hg : Assembly.Dom g)
    (t : ℝ) (ht : 2 * Assembly.a < t) : corr2 f g t = 0 := by
  unfold corr2
  apply integral_eq_zero_of_ae
  filter_upwards with s
  by_cases h : s ∈ Set.Icc (-Assembly.a) Assembly.a
  · have h2 : s - t ∉ Set.Icc (-Assembly.a) Assembly.a := by
      intro hc
      have h3 := h.2
      have h4 := hc.1
      linarith
    simp [hg.2.1 _ h2]
  · simp [hf.2.1 _ h]

theorem prime_summable {f g : ℝ → ℝ} (hf : Assembly.Dom f) (hg : Assembly.Dom g) :
    Summable (primeTerm f g) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (2 * Assembly.a))
  apply summable_of_ne_finset_zero (s := Finset.range (N + 1))
  intro n hn
  have h1 : N < n := by
    simp only [Finset.mem_range, not_lt] at hn
    omega
  have h2 : Real.exp (2 * Assembly.a) < (n : ℝ) := hN.trans (by exact_mod_cast h1)
  have h3 : 2 * Assembly.a < Real.log n := by
    have h := Real.log_lt_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at h
  unfold primeTerm
  rw [corr2_far hf hg _ h3, corr2_far hg hf _ h3]
  ring

theorem gamma_int {f g : ℝ → ℝ} (hf : Assembly.Dom f) (hg : Assembly.Dom g) :
    Integrable (gammaInt f g) := by
  have e : ∀ r : ℝ, Assembly.gammaBracket r = Zeta23.EF.gammaBracket r := fun _ => rfl
  have hb := (ReturnBridge.gamma_FT_integrable hf).norm.add
    (ReturnBridge.gamma_FT_integrable hg).norm
  apply hb.mono'
  · have cf := ReturnBridge.FT_continuous hf
    have cg := ReturnBridge.FT_continuous hg
    have hc : Continuous (fun r : ℝ =>
        (Assembly.FT f (r : ℂ) * conj (Assembly.FT g (r : ℂ))).re) :=
      Complex.continuous_re.comp (cf.mul (Complex.continuous_conj.comp cg))
    have hγ : Continuous Assembly.gammaBracket :=
      WeilDefect.neutralActualZetaGammaBracket_continuous
    exact (hc.mul hγ).aestronglyMeasurable
  · filter_upwards with r
    simp only [Pi.add_apply, gammaInt, e, norm_mul, Real.norm_eq_abs, abs_pow, abs_norm]
    have h1 : |(Assembly.FT f (r : ℂ) * conj (Assembly.FT g (r : ℂ))).re|
        ≤ ‖Assembly.FT f (r : ℂ)‖ ^ 2 + ‖Assembly.FT g (r : ℂ)‖ ^ 2 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, RCLike.norm_conj]
      nlinarith [sq_nonneg (‖Assembly.FT f (r : ℂ)‖ - ‖Assembly.FT g (r : ℂ)‖)]
    refine (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans (le_of_eq ?_)
    ring

theorem Wb_add_left {f f' g : ℝ → ℝ} (hf : Assembly.Dom f) (hf' : Assembly.Dom f')
    (hg : Assembly.Dom g) : Wb (f + f') g = Wb f g + Wb f' g := by
  have h1 : poleB (f + f') g = poleB f g + poleB f' g := by
    unfold poleB
    rw [FT_add hf hf', FT_add hf hf', map_add, ← Complex.add_re]
    congr 1
    ring
  have h2 : ∀ n : ℕ, primeTerm (f + f') g n = primeTerm f g n + primeTerm f' g n := by
    intro n
    have c1 : corr2 (f + f') g (Real.log n)
        = corr2 f g (Real.log n) + corr2 f' g (Real.log n) := by
      unfold corr2
      rw [← integral_add (corr_int hf.1 hg.1 _) (corr_int hf'.1 hg.1 _)]
      congr 1
      funext x
      rw [Pi.add_apply]
      ring
    have c2 : corr2 g (f + f') (Real.log n)
        = corr2 g f (Real.log n) + corr2 g f' (Real.log n) := by
      unfold corr2
      rw [← integral_add (corr_int hg.1 hf.1 _) (corr_int hg.1 hf'.1 _)]
      congr 1
      funext x
      rw [Pi.add_apply]
      ring
    unfold primeTerm
    rw [c1, c2]
    ring
  have h3 : ∀ r : ℝ, gammaInt (f + f') g r = gammaInt f g r + gammaInt f' g r := by
    intro r
    unfold gammaInt
    rw [FT_add hf hf', add_mul, Complex.add_re, add_mul]
  unfold Wb
  rw [h1, tsum_congr h2, (prime_summable hf hg).tsum_add (prime_summable hf' hg),
    integral_congr_ae (Filter.Eventually.of_forall h3),
    integral_add (gamma_int hf hg) (gamma_int hf' hg)]
  ring

theorem Wb_smul_left (c : ℝ) (f g : ℝ → ℝ) : Wb (c • f) g = c * Wb f g := by
  have h1 : poleB (c • f) g = c * poleB f g := by
    unfold poleB
    rw [FT_smul, FT_smul, map_mul, Complex.conj_ofReal, ← Complex.re_ofReal_mul]
    congr 1
    ring
  have h2 : ∀ n : ℕ, primeTerm (c • f) g n = c * primeTerm f g n := by
    intro n
    have c1 : corr2 (c • f) g (Real.log n) = c * corr2 f g (Real.log n) := by
      unfold corr2
      rw [← integral_const_mul]
      congr 1
      funext x
      rw [Pi.smul_apply, smul_eq_mul]
      ring
    have c2 : corr2 g (c • f) (Real.log n) = c * corr2 g f (Real.log n) := by
      unfold corr2
      rw [← integral_const_mul]
      congr 1
      funext x
      rw [Pi.smul_apply, smul_eq_mul]
      ring
    unfold primeTerm
    rw [c1, c2]
    ring
  have h3 : ∀ r : ℝ, gammaInt (c • f) g r = c * gammaInt f g r := by
    intro r
    unfold gammaInt
    rw [FT_smul, mul_assoc, Complex.re_ofReal_mul, mul_assoc]
  unfold Wb
  rw [h1, tsum_congr h2, tsum_mul_left,
    integral_congr_ae (Filter.Eventually.of_forall h3), integral_const_mul]
  ring

noncomputable def B : D →ₗ[ℝ] D →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f g : D => Wb (f : ℝ → ℝ) (g : ℝ → ℝ))
    (fun f f' g => Wb_add_left f.2 f'.2 g.2)
    (fun c f g => Wb_smul_left c _ _)
    (fun f g g' => by
      show Wb (f : ℝ → ℝ) ((g : ℝ → ℝ) + (g' : ℝ → ℝ)) = _
      rw [Wb_symm, Wb_add_left g.2 g'.2 f.2, Wb_symm (g : ℝ → ℝ), Wb_symm (g' : ℝ → ℝ)])
    (fun c f g => by
      show Wb (f : ℝ → ℝ) (c • (g : ℝ → ℝ)) = c * Wb (f : ℝ → ℝ) (g : ℝ → ℝ)
      rw [Wb_symm, Wb_smul_left, Wb_symm])

theorem B_apply (f g : D) : B f g = Wb (f : ℝ → ℝ) (g : ℝ → ℝ) := rfl

theorem B_symm (f g : D) : B f g = B g f := Wb_symm _ _

theorem B_diag (f : D) : B f f = Assembly.Wlit (f : ℝ → ℝ) := Wb_diag _

/-! ## 4. Reflection and the even/odd split -/

def refl (f : ℝ → ℝ) : ℝ → ℝ := fun x => f (-x)

theorem FT_refl (f : ℝ → ℝ) (z : ℂ) : Assembly.FT (refl f) z = Assembly.FT f (-z) := by
  unfold Assembly.FT refl
  rw [← integral_neg_eq_self
    (fun x : ℝ => (f x : ℂ) * Complex.exp (Complex.I * -z * (x : ℂ))) volume]
  congr 1
  funext x
  congr 2
  push_cast
  ring

theorem dom_refl {f : ℝ → ℝ} (hf : Assembly.Dom f) : Assembly.Dom (refl f) := by
  refine ⟨hf.1.comp_measurePreserving (Measure.measurePreserving_neg volume), ?_, ?_⟩
  · intro x hx
    apply hf.2.1
    intro hc
    apply hx
    exact ⟨by linarith [hc.2], by linarith [hc.1]⟩
  · have h := hf.2.2.comp_neg
    apply h.congr
    filter_upwards with r
    rw [abs_neg, FT_refl, Complex.ofReal_neg]

theorem corr2_refl (f g : ℝ → ℝ) (t : ℝ) : corr2 (refl f) (refl g) t = corr2 g f t := by
  unfold corr2 refl
  have h1 : (∫ x : ℝ, f (-x) * g (-(x - t))) = ∫ x : ℝ, f x * g (x + t) := by
    rw [← integral_neg_eq_self (fun x : ℝ => f x * g (x + t)) volume]
    congr 1
    funext x
    have e : -(x - t) = -x + t := by ring
    rw [e]
  have h2 : (∫ x : ℝ, f x * g (x + t)) = ∫ x : ℝ, g x * f (x - t) := by
    rw [← integral_sub_right_eq_self (fun x : ℝ => f x * g (x + t)) t]
    congr 1
    funext x
    have e : x - t + t = x := by ring
    rw [e, mul_comm]
  rw [h1, h2]

theorem Wb_refl (f g : ℝ → ℝ) : Wb (refl f) (refl g) = Wb f g := by
  have hm : ∀ w : ℝ → ℝ, conj (Assembly.FT w (-Complex.I / 2))
      = Assembly.FT w (-Complex.I / 2) := by
    intro w
    rw [ReturnBridge.conj_FT]
    congr 1
    rw [map_div₀, map_neg, Complex.conj_I, map_ofNat]
    ring
  have hp : ∀ w : ℝ → ℝ, conj (Assembly.FT w (Complex.I / 2))
      = Assembly.FT w (Complex.I / 2) := by
    intro w
    rw [ReturnBridge.conj_FT]
    congr 1
    rw [map_div₀, Complex.conj_I, map_ofNat]
    ring
  have h1 : poleB (refl f) (refl g) = poleB f g := by
    have e1 : -(Complex.I / 2) = -Complex.I / 2 := by ring
    have e2 : -(-Complex.I / 2) = Complex.I / 2 := by ring
    unfold poleB
    rw [FT_refl, FT_refl, FT_refl, FT_refl, e1, e2, hp, hp, hm, hm]
    congr 1
    ring
  have h2 : ∀ n : ℕ, primeTerm (refl f) (refl g) n = primeTerm f g n := by
    intro n
    unfold primeTerm
    rw [corr2_refl, corr2_refl, add_comm]
  have h3 : (∫ r : ℝ, gammaInt (refl f) (refl g) r) = ∫ r : ℝ, gammaInt f g r := by
    rw [← integral_neg_eq_self (gammaInt f g) volume]
    congr 1
    funext r
    have e : ∀ s : ℝ, Assembly.gammaBracket s = Zeta23.EF.gammaBracket s := fun _ => rfl
    unfold gammaInt
    rw [FT_refl, FT_refl, e, e, WeilDefect.neutralActualZetaGammaBracket_even,
      Complex.ofReal_neg]
  unfold Wb
  rw [h1, tsum_congr h2, h3]

theorem parity (f : ℝ → ℝ) (hf : Assembly.Dom f) :
    ∃ g h : ℝ → ℝ, Assembly.Dom g ∧ Assembly.Dom h
      ∧ (∀ x, g (-x) = 1 * g x) ∧ (∀ x, h (-x) = (-1) * h x)
      ∧ f = g + h ∧ Assembly.Wlit f = Assembly.Wlit g + Assembly.Wlit h := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = (1 / 2 : ℝ) • (f + refl f) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ, h = (1 / 2 : ℝ) • (f + (-1 : ℝ) • refl f) := ⟨_, rfl⟩
  have gd : Assembly.Dom g := by
    rw [hg]
    exact dom_smul _ (dom_add hf (dom_refl hf))
  have hd : Assembly.Dom h := by
    rw [hh]
    exact dom_smul _ (dom_add hf (dom_smul _ (dom_refl hf)))
  have ge : ∀ x, g (-x) = 1 * g x := by
    intro x
    rw [hg]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, refl, neg_neg]
    ring
  have ho : ∀ x, h (-x) = (-1) * h x := by
    intro x
    rw [hh]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, refl, neg_neg]
    ring
  have hsum : f = g + h := by
    funext x
    rw [hg, hh]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have rg : refl g = g := by
    funext x
    show g (-x) = g x
    rw [ge x, one_mul]
  have rh : refl h = (-1 : ℝ) • h := by
    funext x
    show h (-x) = (-1 : ℝ) • h x
    rw [ho x, smul_eq_mul]
  have cross : Wb g h = 0 := by
    have e := Wb_refl g h
    rw [rg, rh, Wb_symm, Wb_smul_left, Wb_symm] at e
    linarith
  refine ⟨g, h, gd, hd, ge, ho, hsum, ?_⟩
  have e1 : Wb (g + h) (g + h) = Wb g g + Wb g h + (Wb h g + Wb h h) := by
    rw [Wb_add_left gd hd (dom_add gd hd), Wb_symm g, Wb_symm h (g + h),
      Wb_add_left gd hd gd, Wb_add_left gd hd hd]
    ring
  rw [← Wb_diag f, ← Wb_diag g, ← Wb_diag h]
  conv_lhs => rw [hsum]
  rw [e1, Wb_symm h g, cross]
  ring

/-! ## 5. Joined to the sector argument -/

/-- The two inputs that remain unproven, stated for the actual domain and form. -/
structure Sectors where
  even : Assembly.SectorInput D B 1 true 43 (fun i => 2 * (i : ℕ) + 1)
    (251443/500000) (425975815994492321 / 1000000000000000000)
    (277101 / 250000000000000000000000000000)
  odd : Assembly.SectorInput D B (-1) false 42 (fun i => 2 * (i : ℕ) + 2)
    (108431/250000) (188882199696291911 / 500000000000000000)
    (170643 / 1000000000000000000000000000000)

/-- CONDITIONAL on the two sector inputs only. -/
theorem fixed_collar_from_sectors (H : Sectors) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f, Assembly.Dom f →
      ε * (Assembly.normSq f + Assembly.elog f) ≤ Assembly.Wlit f := by
  obtain ⟨Ke, hKe, he⟩ := Assembly.even_coercive (S := H.even.sector)
    (H.even.facts mem_D B_symm) H.even.value_pos H.even.U_le H.even.beta_le
  obtain ⟨Ko, hKo, ho⟩ := Assembly.odd_coercive (S := H.odd.sector)
    (H.odd.facts mem_D B_symm) H.odd.value_pos H.odd.U_le H.odd.beta_le
  apply ReturnBridge.coercive_of_l2_bound
  refine ⟨2 * Ke + 2 * Ko, by linarith, fun f hf => ?_⟩
  obtain ⟨g, h, hg, hh, pg, ph, e, hW⟩ := parity f hf
  have h1 := he ⟨⟨g, hg⟩, pg⟩
  have h2 := ho ⟨⟨h, hh⟩, ph⟩
  have e1 : Assembly.normSq g ≤ Ke * Assembly.Wlit g :=
    le_trans h1 (le_of_eq (congrArg (Ke * ·) (B_diag ⟨g, hg⟩)))
  have e2 : Assembly.normSq h ≤ Ko * Assembly.Wlit h :=
    le_trans h2 (le_of_eq (congrArg (Ko * ·) (B_diag ⟨h, hh⟩)))
  have wg : 0 ≤ Assembly.Wlit g :=
    nonneg_of_mul_nonneg_right (le_trans (Assembly.normSq_nonneg g) e1) hKe
  have wh : 0 ≤ Assembly.Wlit h :=
    nonneg_of_mul_nonneg_right (le_trans (Assembly.normSq_nonneg h) e2) hKo
  have hs := Assembly.normSq_add hg.1 hh.1
  rw [← e] at hs
  have p1 := mul_nonneg hKo.le wg
  have p2 := mul_nonneg hKe.le wh
  rw [hW]
  linarith

/-! ## 6. The sine modes and pole functions lie in the domain -/

theorem window_dom (g g' : ℝ → ℝ) (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g') :
    Assembly.Dom ((Set.Icc (-Assembly.a) Assembly.a).indicator g) := by
  have hgc : Continuous g :=
    continuous_iff_continuousAt.mpr (fun x => (hg x).continuousAt)
  have ha : -Assembly.a ≤ Assembly.a := by
    unfold Assembly.a
    norm_num
  have hint : Integrable ((Set.Icc (-Assembly.a) Assembly.a).indicator g) :=
    (hgc.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator
      measurableSet_Icc
  have hmem : MemLp ((Set.Icc (-Assembly.a) Assembly.a).indicator g) 2 volume := by
    rw [memLp_indicator_iff_restrict measurableSet_Icc]
    obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Set.Icc (-Assembly.a) Assembly.a))
      |>.exists_bound_of_continuousOn hgc.continuousOn
    have : IsFiniteMeasure (volume.restrict (Set.Icc (-Assembly.a) Assembly.a)) :=
      isFiniteMeasure_restrict.mpr (by simp [Real.volume_Icc])
    exact MemLp.of_bound hgc.aestronglyMeasurable C
      ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hC))
  refine ⟨hmem, fun x hx => Set.indicator_of_notMem hx _, ?_⟩
  have hFT : ∀ r : ℝ, Assembly.FT ((Set.Icc (-Assembly.a) Assembly.a).indicator g) (r : ℂ)
      = ∫ x in (-Assembly.a)..Assembly.a,
          (g x : ℂ) * Complex.exp (Complex.I * (r : ℂ) * (x : ℂ)) := by
    intro r
    unfold Assembly.FT
    rw [intervalIntegral.integral_of_le ha, ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    congr 1
    funext x
    by_cases h : x ∈ Set.Icc (-Assembly.a) Assembly.a
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
      simp
  have hexp1 : ∀ r x : ℝ, ‖Complex.exp (Complex.I * (r : ℂ) * (x : ℂ))‖ = 1 := by
    intro r x
    have e : Complex.I * (r : ℂ) * (x : ℂ) = ((r * x : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [e, Complex.norm_exp_ofReal_mul_I]
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = ∫ x in (-Assembly.a)..Assembly.a, |g x| := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |g Assembly.a| + |g (-Assembly.a)|
      + ∫ x in (-Assembly.a)..Assembly.a, |g' x| := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by
    rw [hL]
    exact intervalIntegral.integral_nonneg ha (fun x _ => abs_nonneg _)
  have hM0 : 0 ≤ M := by
    rw [hM]
    have : 0 ≤ ∫ x in (-Assembly.a)..Assembly.a, |g' x| :=
      intervalIntegral.integral_nonneg ha (fun x _ => abs_nonneg _)
    positivity
  have b1 : ∀ r : ℝ,
      ‖Assembly.FT ((Set.Icc (-Assembly.a) Assembly.a).indicator g) (r : ℂ)‖ ≤ L := by
    intro r
    rw [hFT, hL]
    refine (intervalIntegral.norm_integral_le_integral_norm ha).trans (le_of_eq ?_)
    congr 1
    funext x
    rw [norm_mul, hexp1, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have b2 : ∀ r : ℝ, r ≠ 0 →
      ‖Assembly.FT ((Set.Icc (-Assembly.a) Assembly.a).indicator g) (r : ℂ)‖ * |r| ≤ M := by
    intro r hr
    have hIr : Complex.I * (r : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hr)
    obtain ⟨v, hv⟩ : ∃ v : ℝ → ℂ, v = fun x : ℝ =>
        Complex.exp (Complex.I * (r : ℂ) * (x : ℂ)) / (Complex.I * (r : ℂ)) := ⟨_, rfl⟩
    have dv : ∀ x : ℝ, HasDerivAt v (Complex.exp (Complex.I * (r : ℂ) * (x : ℂ))) x := by
      intro x
      have h0 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
      have h := ((h0.const_mul (Complex.I * (r : ℂ))).cexp).div_const (Complex.I * (r : ℂ))
      rw [mul_one, mul_div_cancel_right₀ _ hIr] at h
      rw [hv]
      exact h
    have du : ∀ x : ℝ, HasDerivAt (fun y : ℝ => (g y : ℂ)) (g' x : ℂ) x :=
      fun x => (hg x).ofReal_comp
    have nv : ∀ x : ℝ, ‖v x‖ = |r|⁻¹ := by
      intro x
      rw [hv]
      simp only [norm_div, hexp1, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, one_div]
    have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -Assembly.a) (b := Assembly.a)
      (u := fun y : ℝ => (g y : ℂ)) (v := v)
      (u' := fun y : ℝ => (g' y : ℂ))
      (v' := fun x : ℝ => Complex.exp (Complex.I * (r : ℂ) * (x : ℂ)))
      (fun x _ => du x) (fun x _ => dv x)
      ((Complex.continuous_ofReal.comp hg').intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun x : ℝ =>
        Complex.exp (Complex.I * (r : ℂ) * (x : ℂ)))).intervalIntegrable _ _)
    rw [← hFT] at hIBP
    have hrest : ‖∫ x in (-Assembly.a)..Assembly.a, (g' x : ℂ) * v x‖
        ≤ (∫ x in (-Assembly.a)..Assembly.a, |g' x|) * |r|⁻¹ := by
      refine (intervalIntegral.norm_integral_le_integral_norm ha).trans (le_of_eq ?_)
      rw [← intervalIntegral.integral_mul_const]
      congr 1
      funext x
      rw [norm_mul, nv, Complex.norm_real, Real.norm_eq_abs]
    have hb : ‖Assembly.FT ((Set.Icc (-Assembly.a) Assembly.a).indicator g) (r : ℂ)‖
        ≤ M * |r|⁻¹ := by
      rw [hIBP, hM]
      refine (norm_sub_le _ _).trans ?_
      refine (add_le_add (norm_sub_le _ _) hrest).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, nv, nv, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      ring
    have hr0 : 0 < |r| := abs_pos.mpr hr
    have h := mul_le_mul_of_nonneg_right hb hr0.le
    rwa [mul_assoc, inv_mul_cancel₀ hr0.ne', mul_one] at h
  have hb : ∀ r : ℝ,
      ‖Assembly.FT ((Set.Icc (-Assembly.a) Assembly.a).indicator g) (r : ℂ)‖
        ≤ (L + M) / (1 + |r|) := by
    intro r
    have h0 : 0 < 1 + |r| := by positivity
    rw [le_div_iff₀ h0, mul_add, mul_one]
    by_cases hr : r = 0
    · subst hr
      rw [abs_zero, mul_zero, add_zero]
      exact (b1 0).trans (le_add_of_nonneg_right hM0)
    · exact add_le_add (b1 r) (b2 r hr)
  have hdec : Integrable (fun r : ℝ => (1 + ‖r‖) ^ (-(3 / 2 : ℝ))) :=
    integrable_one_add_norm (by simp; norm_num)
  have hcont : Continuous (fun r : ℝ =>
      Assembly.FT ((Set.Icc (-Assembly.a) Assembly.a).indicator g) (r : ℂ)) :=
    ReturnBridge.paperFT_continuous
      (fun x => (((Set.Icc (-Assembly.a) Assembly.a).indicator g x : ℝ) : ℂ)) hint.ofReal
  apply (hdec.const_mul (2 * (L + M) ^ 2)).mono'
  · exact (logw_continuous.mul (hcont.norm.pow 2)).aestronglyMeasurable
  · filter_upwards with r
    have hl := logw_nonneg r
    have hx0 : 0 < 1 + |r| := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hl (sq_nonneg _)), Real.norm_eq_abs]
    have h1 : Real.log (1 + |r|) ≤ (1 + |r|) ^ (1 / 2 : ℝ) / (1 / 2) :=
      Real.log_le_rpow_div hx0.le (by norm_num)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hb r) 2
    refine (mul_le_mul h1 h2 (sq_nonneg _) (by positivity)).trans (le_of_eq ?_)
    have e : (1 + |r|) ^ (-(3 / 2 : ℝ)) = (1 + |r|) ^ (1 / 2 : ℝ) / (1 + |r|) ^ 2 := by
      rw [show -(3 / 2 : ℝ) = 1 / 2 - 2 by norm_num, Real.rpow_sub hx0, Real.rpow_two]
    rw [e, div_pow]
    ring

theorem mode_dom (j : ℕ) : Assembly.Dom (Assembly.mode j) := by
  unfold Assembly.mode
  apply window_dom _ (fun x => Real.cos (Real.pi * j / (2 * Assembly.a) * (x + Assembly.a))
    * (Real.pi * j / (2 * Assembly.a)) / Real.sqrt Assembly.a)
  · intro x
    have h := ((hasDerivAt_id x).add_const Assembly.a).const_mul
      (Real.pi * j / (2 * Assembly.a))
    rw [mul_one] at h
    exact (h.sin).div_const _
  · fun_prop

theorem pole_dom (even : Bool) : Assembly.Dom (Assembly.poleFn even) := by
  unfold Assembly.poleFn
  cases even
  · simp only [Bool.false_eq_true, if_false]
    apply window_dom _ (fun x => Real.cosh (x / 2) * (1 / 2))
    · intro x
      exact ((hasDerivAt_id x).div_const 2).sinh
    · fun_prop
  · simp only [if_true]
    apply window_dom _ (fun x => Real.sinh (x / 2) * (1 / 2))
    · intro x
      exact ((hasDerivAt_id x).div_const 2).cosh
    · fun_prop

theorem pole_sq_pos (even : Bool) : 0 < ∫ x, Assembly.poleFn even x ^ 2 := by
  have hi : Integrable (fun x => Assembly.poleFn even x ^ 2) :=
    (pole_dom even).1.integrable_sq
  rw [integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) hi]
  have hsub : Set.Ioo (1 / 2 : ℝ) 1
      ⊆ Function.support (fun x => Assembly.poleFn even x ^ 2) := by
    intro x hx
    have hw : x ∈ Set.Icc (-Assembly.a) Assembly.a := by
      unfold Assembly.a
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hp : 0 < Assembly.poleFn even x := by
      unfold Assembly.poleFn
      rw [Set.indicator_of_mem hw]
      cases even
      · simp only [Bool.false_eq_true, if_false]
        exact Real.sinh_pos_iff.mpr (by linarith [hx.1])
      · simp only [if_true]
        exact Real.cosh_pos _
    exact (pow_pos hp 2).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo]
  norm_num

/-- The pinned fields of `SectorInput` (moment, frame, tail) can be supplied, with the
frame in the pole kernel. -/
theorem frame_exists (s : ℝ) (even : Bool) (n : ℕ) (idx : Fin n → ℕ)
    (hmode : ∀ i x, Assembly.mode (idx i) (-x) = s * Assembly.mode (idx i) x)
    (hpole : ∀ x, Assembly.poleFn even (-x) = s * Assembly.poleFn even x) :
    ∃ (m : Assembly.paritySub D s →ₗ[ℝ] ℝ)
      (V : (Fin n → ℝ) →ₗ[ℝ] Assembly.paritySub D s)
      (T : Submodule ℝ (Assembly.paritySub D s)),
      (∀ f : Assembly.paritySub D s,
        m f = ∫ x, ((f : D) : ℝ → ℝ) x * Assembly.poleFn even x)
      ∧ (∀ z x, ((V z : D) : ℝ → ℝ) x = ∑ i, z i * Assembly.proj even (idx i) x)
      ∧ (∀ q : Assembly.paritySub D s, q ∈ T ↔
          m q = 0 ∧ ∀ i, ∫ x, ((q : D) : ℝ → ℝ) x * Assembly.mode (idx i) x = 0)
      ∧ (∀ z, m (V z) = 0) := by
  have pair : ∀ w : ℝ → ℝ, Assembly.Dom w →
      ∃ l : Assembly.paritySub D s →ₗ[ℝ] ℝ,
        ∀ f : Assembly.paritySub D s, l f = ∫ x, ((f : D) : ℝ → ℝ) x * w x := by
    intro w hw
    have hi : ∀ f : Assembly.paritySub D s,
        Integrable (fun x => ((f : D) : ℝ → ℝ) x * w x) :=
      fun f => MemLp.integrable_mul (f : D).2.1 hw.1
    refine ⟨{ toFun := fun f => ∫ x, ((f : D) : ℝ → ℝ) x * w x
              map_add' := ?_
              map_smul' := ?_ }, fun f => rfl⟩
    · intro f g
      rw [← integral_add (hi f) (hi g)]
      congr 1
      funext x
      show (((f : D) : ℝ → ℝ) x + ((g : D) : ℝ → ℝ) x) * w x = _
      ring
    · intro c f
      rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
      congr 1
      funext x
      show (c * ((f : D) : ℝ → ℝ) x) * w x = _
      ring
  obtain ⟨m, hm⟩ := pair _ (pole_dom even)
  choose l hl using fun i => pair _ (mode_dom (idx i))
  have projd : ∀ i, Assembly.Dom (Assembly.proj even (idx i)) := by
    intro i
    have e : Assembly.proj even (idx i) = Assembly.mode (idx i)
        + (-((∫ y, Assembly.mode (idx i) y * Assembly.poleFn even y)
          / (∫ y, Assembly.poleFn even y ^ 2))) • Assembly.poleFn even := by
      funext x
      unfold Assembly.proj
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    exact dom_add (mode_dom _) (dom_smul _ (pole_dom even))
  have projp : ∀ i x, Assembly.proj even (idx i) (-x)
      = s * Assembly.proj even (idx i) x := by
    intro i x
    unfold Assembly.proj
    rw [hmode i x, hpole x]
    ring
  obtain ⟨e, he⟩ : ∃ e : Fin n → Assembly.paritySub D s,
      ∀ i, ((e i : D) : ℝ → ℝ) = Assembly.proj even (idx i) :=
    ⟨fun i => ⟨⟨Assembly.proj even (idx i), projd i⟩, projp i⟩, fun i => rfl⟩
  refine ⟨m, Fintype.linearCombination ℝ e,
    LinearMap.ker m ⊓ ⨅ i, LinearMap.ker (l i), hm, ?_, ?_, ?_⟩
  · intro z x
    rw [Fintype.linearCombination_apply]
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, he]
  · intro q
    simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, hl]
  · intro z
    rw [Fintype.linearCombination_apply, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    have h0 : m (e i) = 0 := by
      rw [hm, he]
      have i1 : Integrable
          (fun x => Assembly.mode (idx i) x * Assembly.poleFn even x) :=
        MemLp.integrable_mul (mode_dom (idx i)).1 (pole_dom even).1
      have i2 : Integrable (fun x => Assembly.poleFn even x ^ 2) :=
        (pole_dom even).1.integrable_sq
      have hne := (pole_sq_pos even).ne'
      have e2 : (fun x => Assembly.proj even (idx i) x * Assembly.poleFn even x)
          = fun x => Assembly.mode (idx i) x * Assembly.poleFn even x
            - ((∫ y, Assembly.mode (idx i) y * Assembly.poleFn even y)
              / (∫ y, Assembly.poleFn even y ^ 2)) * Assembly.poleFn even x ^ 2 := by
        funext x
        unfold Assembly.proj
        ring
      rw [e2, integral_sub i1 (i2.const_mul _), integral_const_mul,
        div_mul_cancel₀ _ hne, sub_self]
    rw [map_smul, h0, smul_zero]

theorem mode_parity (j : ℕ) (s : ℝ) (hs : -((-1 : ℝ) ^ j) = s) (x : ℝ) :
    Assembly.mode j (-x) = s * Assembly.mode j x := by
  have ha : Assembly.a ≠ 0 := by
    unfold Assembly.a
    norm_num
  have hmem : -x ∈ Set.Icc (-Assembly.a) Assembly.a
      ↔ x ∈ Set.Icc (-Assembly.a) Assembly.a := by
    constructor <;> intro h <;> exact ⟨by linarith [h.2], by linarith [h.1]⟩
  unfold Assembly.mode
  by_cases h : x ∈ Set.Icc (-Assembly.a) Assembly.a
  · rw [Set.indicator_of_mem (hmem.mpr h), Set.indicator_of_mem h]
    have e : Real.pi * j / (2 * Assembly.a) * (-x + Assembly.a)
        = (j : ℝ) * Real.pi - Real.pi * j / (2 * Assembly.a) * (x + Assembly.a) := by
      field_simp
      ring
    rw [e, Real.sin_nat_mul_pi_sub, ← hs]
    ring
  · rw [Set.indicator_of_notMem (mt hmem.mp h), Set.indicator_of_notMem h, mul_zero]

theorem pole_parity (even : Bool) (x : ℝ) :
    Assembly.poleFn even (-x) = (if even then 1 else -1) * Assembly.poleFn even x := by
  have hmem : -x ∈ Set.Icc (-Assembly.a) Assembly.a
      ↔ x ∈ Set.Icc (-Assembly.a) Assembly.a := by
    constructor <;> intro h <;> exact ⟨by linarith [h.2], by linarith [h.1]⟩
  unfold Assembly.poleFn
  by_cases h : x ∈ Set.Icc (-Assembly.a) Assembly.a
  · rw [Set.indicator_of_mem (hmem.mpr h), Set.indicator_of_mem h]
    cases even
    · simp [neg_div, Real.sinh_neg]
    · simp [neg_div, Real.cosh_neg]
  · rw [Set.indicator_of_notMem (mt hmem.mp h), Set.indicator_of_notMem h, mul_zero]

/-- Both frames of the claim exist in the actual domain. -/
theorem both_frames :
    (∀ i : Fin 43, ∀ x, Assembly.mode (2 * (i : ℕ) + 1) (-x)
        = 1 * Assembly.mode (2 * (i : ℕ) + 1) x)
    ∧ (∀ i : Fin 42, ∀ x, Assembly.mode (2 * (i : ℕ) + 2) (-x)
        = (-1) * Assembly.mode (2 * (i : ℕ) + 2) x)
    ∧ (∀ x, Assembly.poleFn true (-x) = 1 * Assembly.poleFn true x)
    ∧ (∀ x, Assembly.poleFn false (-x) = (-1) * Assembly.poleFn false x) := by
  refine ⟨fun i x => mode_parity _ _ ?_ x, fun i x => mode_parity _ _ ?_ x,
    fun x => ?_, fun x => ?_⟩
  · rw [pow_succ, pow_mul]
    norm_num
  · rw [pow_add, pow_mul]
    norm_num
  · exact pole_parity true x
  · exact pole_parity false x

end CRALP.Attachment

#print axioms CRALP.Attachment.mem_D
#print axioms CRALP.Attachment.B_symm
#print axioms CRALP.Attachment.B_diag
#print axioms CRALP.Attachment.parity
#print axioms CRALP.Attachment.fixed_collar_from_sectors
#print axioms CRALP.Attachment.window_dom
#print axioms CRALP.Attachment.mode_dom
#print axioms CRALP.Attachment.pole_dom
#print axioms CRALP.Attachment.frame_exists
#print axioms CRALP.Attachment.both_frames
