import WeilDefect.MasterReturn.LogCarrierSignedRadical
import WeilDefect.MasterReturn.LogCarrierBridge
import WeilDefect.Arithmetic.ActualZetaArchimedeanCoordinates
import Assembly

/-! Does the RETURN closed-domain machinery cover CR-ALP's full-domain attachment?

This file is compiled against a read-only checkout of monocap-tech/weil-lab. It proves that
strict positivity of the literal form `CRALP.Assembly.Wlit` on the nonzero real functions of
`CRALP.Assembly.Dom` already gives the logarithmic coercivity statement on all of `Dom`.
It proves no positivity. -/

namespace CRALP.ReturnBridge

open MeasureTheory Set
open scoped FourierTransform ComplexConjugate InnerProduct Real
open WeilDefect WeilDefect.MasterRecon
open WeilDefect.MasterReturn
open WeilDefect.MasterReturn.LogCarrierContinuous
open WeilDefect.MasterReturn.LogCarrierClosedDomainIdentity
open WeilDefect.MasterReturn.LogCarrierCompactFactor

/-! ## 1. Strict positivity gives coercivity on the RETURN carrier -/

theorem coercive_of_strict (a : ℝ) (ha : 0 < a)
    (hpos : ∀ g : NeutralLogHilbertCarrier a,
      neutralLogPhysical g.val ≠ 0 → 0 < arithmeticForm a g) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : NeutralLogHilbertCarrier a,
      δ * ‖g‖ ^ 2 ≤ arithmeticForm a g := by
  obtain ⟨T, _, _, hgram⟩ :=
    WeilDefect.MasterReturn.LogCarrierSignedRadical.actual_signed_gram a ha
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (2 * a))
  have hK := compactPart_compact a ha.le N
  have hsym := LogCarrierFirstCrossing.compactPart_symmetric a N
  have hzero : ∀ g : NeutralLogHilbertCarrier a, neutralLogPhysical g.val = 0 → g = 0 := by
    intro g hg
    apply LogCarrierBridge.iv_physical_injective a
    change neutralLogPhysical g.val
      = neutralLogPhysical ((0 : NeutralLogHilbertCarrier a).val)
    rw [hg, ZeroMemClass.coe_zero, map_zero]
  have hform0 : arithmeticForm a 0 = 0 := by
    rw [arithmeticForm_compact a N hN 0, map_zero, inner_zero_left, Complex.zero_re]
  have hnn : ∀ g : NeutralLogHilbertCarrier a, 0 ≤ arithmeticForm a g := by
    intro g
    by_cases h : neutralLogPhysical g.val = 0
    · rw [hzero g h, hform0]
    · exact (hpos g h).le
  have hposx : ∀ x : V08I.logCarrier a,
      0 ≤ (inner ℂ x
        ((1 + compactPart a N : V08I.logCarrier a →L[ℂ] V08I.logCarrier a) x)).re := by
    intro x
    obtain ⟨g, rfl⟩ := (carrierContinuousEquiv a).surjective x
    rw [← arithmeticForm_compact a N hN g]
    exact hnn g
  have hrad : ∀ x : V08I.logCarrier a,
      (1 + compactPart a N : V08I.logCarrier a →L[ℂ] V08I.logCarrier a) x = 0 → x = 0 := by
    intro x hx
    obtain ⟨g, rfl⟩ := (carrierContinuousEquiv a).surjective x
    have h0 : arithmeticForm a g = 0 := by
      rw [arithmeticForm_compact a N hN g, hx, inner_zero_right, Complex.zero_re]
    by_cases h : neutralLogPhysical g.val = 0
    · rw [hzero g h, map_zero]
    · exact absurd (hpos g h) (by rw [h0]; exact lt_irrefl 0)
  obtain ⟨δ, hδ, hgap⟩ :=
    (WeilDefect.MasterReturn.LogCarrierSignedRadical.trivial_radical_iff_gap
      _ hK hsym hposx).1 hrad
  obtain ⟨M, hM⟩ : ∃ M : ℝ,
      M = ‖((carrierContinuousEquiv a).symm :
        V08I.logCarrier a →L[ℂ] NeutralLogHilbertCarrier a)‖ + 1 := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  refine ⟨δ / M ^ 2, div_pos hδ (pow_pos hM0 2), fun g => ?_⟩
  have h1 : ‖g‖ ≤ M * ‖carrierContinuousEquiv a g‖ := by
    have h := ((carrierContinuousEquiv a).symm :
      V08I.logCarrier a →L[ℂ] NeutralLogHilbertCarrier a).le_opNorm
        (carrierContinuousEquiv a g)
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [hM]
    exact le_add_of_nonneg_right zero_le_one
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mul_pow] at h2
  have h3 := hgap (carrierContinuousEquiv a g)
  rw [← arithmeticForm_compact a N hN g] at h3
  refine le_trans ?_ h3
  rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hM0 2)]
  have h4 := mul_le_mul_of_nonneg_left h2 hδ.le
  linarith

/-! ## 2. Elementary facts about the transform -/

theorem conj_FT (f : ℝ → ℝ) (z : ℂ) :
    conj (Assembly.FT f z) = Assembly.FT f (-(conj z)) := by
  unfold Assembly.FT
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with u
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

theorem conj_FT_real (f : ℝ → ℝ) (r : ℝ) :
    conj (Assembly.FT f (r : ℂ)) = Assembly.FT f ((-r : ℝ) : ℂ) := by
  rw [conj_FT, Complex.conj_ofReal, Complex.ofReal_neg]

theorem paperFT_continuous (k : ℝ → ℂ) (hk : Integrable k) :
    Continuous (fun r : ℝ => Zeta23.paperFT k (r : ℂ)) := by
  unfold Zeta23.paperFT
  apply continuous_of_dominated (bound := fun v => ‖k v‖)
  · intro r
    exact hk.aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by fun_prop))
  · intro r
    filter_upwards with v
    have e : Complex.I * (r : ℂ) * (v : ℂ) = ((r * v : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [norm_mul, e, Complex.norm_exp_ofReal_mul_I, mul_one]
  · exact hk.norm
  · filter_upwards with v
    fun_prop

theorem fourier_eq_paperFT (k : ℝ → ℂ) (ξ : ℝ) :
    (𝓕 k) ξ = Zeta23.paperFT k ((-2 * Real.pi * ξ : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold Zeta23.paperFT
  apply integral_congr_ae
  filter_upwards with v
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast
  ring

theorem l2_norm_sq (F : RealComplexL2) : ‖F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 := by
  rw [← @inner_self_eq_norm_sq ℂ, MeasureTheory.L2.inner_def,
    ← integral_re (MeasureTheory.L2.integrable_inner F F)]
  apply integral_congr_ae
  filter_upwards with x
  rw [inner_self_eq_norm_sq]

theorem sq_integrable (F : RealComplexL2) : Integrable (fun x => ‖F x‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)

/-- The L² transform of a supported vector is the paper transform at -2πξ. -/
theorem l2_fourier_paperFT (b : ℝ) (F : RealComplexL2)
    (hF : ∀ᵐ x ∂volume, x ∉ Set.Icc (-b) b → F x = 0) :
    (𝓕 F : RealComplexL2) =ᵐ[volume]
      fun ξ => Zeta23.paperFT (F : ℝ → ℂ) ((-2 * Real.pi * ξ : ℝ) : ℂ) := by
  filter_upwards [neutralIntegrableL2_fourier_ae F
    (LogCarrierFourierAttachment.supported_integrable b F hF)] with ξ hξ
  rw [hξ, fourier_eq_paperFT]

/-- Change of frequency variable r = -2πξ for weighted energies. -/
theorem to_r (b : ℝ) (F : RealComplexL2)
    (hF : ∀ᵐ x ∂volume, x ∉ Set.Icc (-b) b → F x = 0) (m : ℝ → ℝ)
    (h : Integrable (fun ξ => m ξ * ‖(𝓕 F : RealComplexL2) ξ‖ ^ 2)) :
    Integrable (fun r : ℝ => m ((-(2 * Real.pi))⁻¹ * r)
      * ‖Zeta23.paperFT (F : ℝ → ℂ) (r : ℂ)‖ ^ 2) := by
  have h1 : Integrable (fun ξ => m ξ
      * ‖Zeta23.paperFT (F : ℝ → ℂ) ((-2 * Real.pi * ξ : ℝ) : ℂ)‖ ^ 2) := by
    apply h.congr
    filter_upwards [l2_fourier_paperFT b F hF] with ξ hξ
    rw [hξ]
  have hR : (-(2 * Real.pi))⁻¹ ≠ 0 :=
    inv_ne_zero (neg_ne_zero.mpr (by positivity))
  have h2 := h1.comp_mul_left' hR
  apply h2.congr
  filter_upwards with r
  have e : -2 * Real.pi * ((-(2 * Real.pi))⁻¹ * r) = r := by
    have := Real.pi_ne_zero
    field_simp
  rw [e]

/-! ## 3. Weights -/

theorem log_two_pi_nonneg : 0 ≤ Real.log (2 * Real.pi) :=
  Real.log_nonneg (by linarith [Real.pi_gt_three])

/-- CR-ALP's weight is controlled by the carrier weight. -/
theorem crWeight_le (ξ r : ℝ) (h : |r| = 2 * Real.pi * |ξ|) :
    Real.log (1 + |r|) ≤ (1 + Real.log (2 * Real.pi)) * logarithmicFourierWeight ξ := by
  have hw := one_le_logarithmicFourierWeight ξ
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hpos : (0 : ℝ) < Real.exp 1 + |ξ| := by
    have := abs_nonneg ξ
    linarith
  have h1 : 1 + |r| ≤ (2 * Real.pi) * (Real.exp 1 + |ξ|) := by
    rw [h]
    have h2 : (1 : ℝ) ≤ 2 * Real.pi * Real.exp 1 := by
      nlinarith [Real.pi_gt_three]
    nlinarith
  have h3 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) hpos.ne'] at h3
  have h4 : Real.log (2 * Real.pi) ≤ Real.log (2 * Real.pi) * logarithmicFourierWeight ξ :=
    le_mul_of_one_le_right log_two_pi_nonneg hw
  unfold logarithmicFourierWeight at h4 ⊢
  linarith

/-- The carrier weight is controlled by CR-ALP's weight. -/
theorem ivWeight_le (ξ r : ℝ) (h : |r| = 2 * Real.pi * |ξ|) :
    logarithmicFourierWeight ξ ≤ 1 + Real.log (1 + |r|) := by
  have h0 := abs_nonneg ξ
  have hpos : (0 : ℝ) < Real.exp 1 + |ξ| := by
    have := Real.exp_pos 1
    linarith
  have h1 : Real.exp 1 + |ξ| ≤ Real.exp 1 * (1 + |r|) := by
    rw [h]
    have h2 : (1 : ℝ) ≤ Real.exp 1 * (2 * Real.pi) := by
      have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      nlinarith [Real.pi_gt_three]
    nlinarith
  have h3 := Real.log_le_log hpos h1
  rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp] at h3
  exact h3

theorem abs_neg_two_pi_mul (ξ : ℝ) : |-2 * Real.pi * ξ| = 2 * Real.pi * |ξ| := by
  rw [show -2 * Real.pi * ξ = -(2 * Real.pi * ξ) by ring, abs_neg, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

theorem abs_scaled (r : ℝ) : |r| = 2 * Real.pi * |(-(2 * Real.pi))⁻¹ * r| := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [abs_mul, abs_inv, abs_neg, abs_of_pos hp, mul_inv_cancel_left₀ hp.ne']

/-! ## 4. Real functions of the domain inside the carrier -/

theorem ofReal_memLp {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    MemLp (fun x => (f x : ℂ)) 2 volume := hf.ofReal

theorem real_embed (f : ℝ → ℝ) (hf : Assembly.Dom f) :
    ∃ g : NeutralLogHilbertCarrier Assembly.a,
      (neutralLogPhysical g.val : ℝ → ℂ) =ᵐ[volume] fun x => (f x : ℂ) := by
  have hm := ofReal_memLp hf.1
  let F : RealComplexL2 := hm.toLp (fun x => (f x : ℂ))
  have hFae : (F : ℝ → ℂ) =ᵐ[volume] fun x => (f x : ℂ) := hm.coeFn_toLp
  have hsupp : ∀ᵐ x ∂volume, x ∉ Set.Icc (-Assembly.a) Assembly.a → F x = 0 := by
    filter_upwards [hFae] with x hx
    intro hout
    rw [hx, hf.2.1 x hout, Complex.ofReal_zero]
  have hpt : ∀ r : ℝ, Zeta23.paperFT (F : ℝ → ℂ) (r : ℂ) = Assembly.FT f (r : ℂ) := by
    intro r
    unfold Zeta23.paperFT Assembly.FT
    apply integral_congr_ae
    filter_upwards [hFae] with x hx
    rw [hx]
  have hE : Integrable (fun ξ => logarithmicFourierWeight ξ
      * ‖(𝓕 F : RealComplexL2) ξ‖ ^ 2) volume := by
    have h1 : Integrable (fun ξ => ‖(𝓕 F : RealComplexL2) ξ‖ ^ 2) :=
      sq_integrable (𝓕 F : RealComplexL2)
    have hR : (-2 * Real.pi) ≠ 0 :=
      mul_ne_zero (by norm_num) Real.pi_ne_zero
    have h2 := hf.2.2.comp_mul_left' hR
    have h3 : Integrable (fun ξ => Real.log (1 + |-2 * Real.pi * ξ|)
        * ‖(𝓕 F : RealComplexL2) ξ‖ ^ 2) := by
      apply h2.congr
      filter_upwards [l2_fourier_paperFT _ F hsupp] with ξ hξ
      rw [hξ, hpt]
    apply (h1.add h3).mono'
    · exact logarithmicFourierWeight_continuous.aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable (𝓕 F : RealComplexL2)).norm.pow 2)
    · filter_upwards with ξ
      have hw : 0 ≤ logarithmicFourierWeight ξ :=
        le_trans zero_le_one (one_le_logarithmicFourierWeight ξ)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw (sq_nonneg _))]
      have h4 := mul_le_mul_of_nonneg_right
        (ivWeight_le ξ _ (abs_neg_two_pi_mul ξ)) (sq_nonneg ‖(𝓕 F : RealComplexL2) ξ‖)
      rw [add_mul, one_mul] at h4
      exact h4
  let d : neutralCanonicalLogFormDomain Assembly.a := ⟨F, hsupp, hE⟩
  refine ⟨neutralCanonicalToLogHilbert d, ?_⟩
  have e : neutralLogPhysical (neutralCanonicalToLogHilbert d).val = F :=
    neutralLogPhysical_weighted d
  rw [e]
  exact hFae

/-! ## 5. Every carrier vector splits into two real functions of the domain -/

theorem part_dom (g : NeutralLogHilbertCarrier Assembly.a) (u : ℝ → ℝ)
    (hu : MemLp u 2 volume) (hs : ∀ x, x ∉ Set.Icc (-Assembly.a) Assembly.a → u x = 0)
    (c d : ℂ) (hc : ‖c‖ = 1 / 2) (hd : ‖d‖ = 1 / 2)
    (hform : ∀ r : ℝ, Assembly.FT u (r : ℂ) =
      c * Zeta23.paperFT (neutralLogPhysical g.val : ℝ → ℂ) (r : ℂ)
      + d * conj (Zeta23.paperFT (neutralLogPhysical g.val : ℝ → ℂ) ((-r : ℝ) : ℂ))) :
    Assembly.Dom u := by
  refine ⟨hu, hs, ?_⟩
  obtain ⟨P, hP⟩ : ∃ P : RealComplexL2, P = neutralLogPhysical g.val := ⟨_, rfl⟩
  rw [← hP] at hform
  have hsupp : ∀ᵐ x ∂volume, x ∉ Set.Icc (-Assembly.a) Assembly.a → P x = 0 := by
    rw [hP]
    exact neutralLogHilbertCarrier_supported g
  have hE : Integrable (fun ξ => logarithmicFourierWeight ξ
      * ‖(𝓕 P : RealComplexL2) ξ‖ ^ 2) volume := by
    rw [hP]
    exact neutralLogPhysical_energy g.val
  have h1 := to_r _ P hsupp _ hE
  have hHc := paperFT_continuous _
    (LogCarrierFourierAttachment.supported_integrable _ P hsupp)
  have h2 : Integrable (fun r : ℝ => Real.log (1 + |r|)
      * ‖Zeta23.paperFT (P : ℝ → ℂ) (r : ℂ)‖ ^ 2) := by
    apply (h1.const_mul (1 + Real.log (2 * Real.pi))).mono'
    · have hl : Continuous (fun r : ℝ => Real.log (1 + |r|)) :=
        Continuous.log (by fun_prop) (fun r => by positivity)
      exact (hl.mul (hHc.norm.pow 2)).aestronglyMeasurable
    · filter_upwards with r
      have hl : 0 ≤ Real.log (1 + |r|) :=
        Real.log_nonneg (le_add_of_nonneg_right (abs_nonneg r))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hl (sq_nonneg _)), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (crWeight_le _ r (abs_scaled r)) (sq_nonneg _)
  have h3 := h2.comp_neg
  simp only [abs_neg] at h3
  have hFc : Continuous (fun r : ℝ => Assembly.FT u (r : ℂ)) := by
    simp only [hform]
    exact (continuous_const.mul hHc).add
      (continuous_const.mul (Complex.continuous_conj.comp (hHc.comp continuous_neg)))
  apply (h2.add h3).mono'
  · have hl : Continuous (fun r : ℝ => Real.log (1 + |r|)) :=
      Continuous.log (by fun_prop) (fun r => by positivity)
    exact (hl.mul (hFc.norm.pow 2)).aestronglyMeasurable
  · filter_upwards with r
    have hl : 0 ≤ Real.log (1 + |r|) :=
      Real.log_nonneg (le_add_of_nonneg_right (abs_nonneg r))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hl (sq_nonneg _))]
    simp only [Pi.add_apply]
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ hl
    have hn : ‖Assembly.FT u (r : ℂ)‖
        ≤ (‖Zeta23.paperFT (P : ℝ → ℂ) (r : ℂ)‖
          + ‖Zeta23.paperFT (P : ℝ → ℂ) ((-r : ℝ) : ℂ)‖) / 2 := by
      rw [hform r]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, RCLike.norm_conj, hc, hd]
      ring
    have h4 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith [sq_nonneg (‖Zeta23.paperFT (P : ℝ → ℂ) (r : ℂ)‖
      - ‖Zeta23.paperFT (P : ℝ → ℂ) ((-r : ℝ) : ℂ)‖)]

theorem decompose (g : NeutralLogHilbertCarrier Assembly.a) :
    ∃ u v : ℝ → ℝ, Assembly.Dom u ∧ Assembly.Dom v ∧
      (neutralLogPhysical g.val : ℝ → ℂ) =ᵐ[volume]
        fun x => (u x : ℂ) + Complex.I * (v x : ℂ) := by
  obtain ⟨P, hP⟩ : ∃ P : RealComplexL2, P = neutralLogPhysical g.val := ⟨_, rfl⟩
  have hsupp : ∀ᵐ x ∂volume, x ∉ Set.Icc (-Assembly.a) Assembly.a → P x = 0 := by
    rw [hP]
    exact neutralLogHilbertCarrier_supported g
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ,
      u = (Set.Icc (-Assembly.a) Assembly.a).indicator (fun x => (P x).re) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ → ℝ,
      v = (Set.Icc (-Assembly.a) Assembly.a).indicator (fun x => (P x).im) := ⟨_, rfl⟩
  have hum : MemLp u 2 volume := by
    rw [hu]
    exact (Lp.memLp P).re.indicator measurableSet_Icc
  have hvm : MemLp v 2 volume := by
    rw [hv]
    exact (Lp.memLp P).im.indicator measurableSet_Icc
  have hus : ∀ x, x ∉ Set.Icc (-Assembly.a) Assembly.a → u x = 0 := by
    intro x hx
    rw [hu, Set.indicator_of_notMem hx]
  have hvs : ∀ x, x ∉ Set.Icc (-Assembly.a) Assembly.a → v x = 0 := by
    intro x hx
    rw [hv, Set.indicator_of_notMem hx]
  have hue : ∀ᵐ x ∂volume, (u x : ℂ) = ((P x).re : ℂ) ∧ (v x : ℂ) = ((P x).im : ℂ) := by
    filter_upwards [hsupp] with x hx
    by_cases h : x ∈ Set.Icc (-Assembly.a) Assembly.a
    · rw [hu, hv, Set.indicator_of_mem h, Set.indicator_of_mem h]
      exact ⟨rfl, rfl⟩
    · rw [hus x h, hvs x h, hx h]
      simp
  have hsplit : (P : ℝ → ℂ) =ᵐ[volume] fun x => (u x : ℂ) + Complex.I * (v x : ℂ) := by
    filter_upwards [hue] with x hx
    rw [hx.1, hx.2, mul_comm]
    exact (Complex.re_add_im (P x)).symm
  have hint := LogCarrierFourierAttachment.supported_integrable _ P hsupp
  have hexp : ∀ r : ℝ, Integrable (fun x : ℝ => (P x) * Complex.exp (Complex.I * (r : ℂ) * (x : ℂ))) := by
    intro r
    apply (neutralWindowRepresentative_twist_integrable Assembly.a P (r : ℂ)).congr
    filter_upwards [LogCarrierFourierAttachment.supported_window_ae _ P hsupp] with x hx
    rw [hx]
  have hconj : ∀ r : ℝ, conj (Zeta23.paperFT (P : ℝ → ℂ) ((-r : ℝ) : ℂ))
      = ∫ x : ℝ, conj (P x) * Complex.exp (Complex.I * (r : ℂ) * (x : ℂ)) := by
    intro r
    unfold Zeta23.paperFT
    rw [← integral_conj]
    apply integral_congr_ae
    filter_upwards with x
    rw [map_mul, ← Complex.exp_conj]
    congr 2
    rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
    push_cast
    ring
  have hexpc : ∀ r : ℝ, Integrable
      (fun x : ℝ => conj (P x) * Complex.exp (Complex.I * (r : ℂ) * (x : ℂ))) := by
    intro r
    have h := (Complex.conjCLE.toContinuousLinearMap).integrable_comp (hexp (-r))
    apply h.congr
    filter_upwards with x
    change conj (P x * Complex.exp (Complex.I * ((-r : ℝ) : ℂ) * (x : ℂ))) = _
    rw [map_mul, ← Complex.exp_conj]
    congr 2
    rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
    push_cast
    ring
  have key : ∀ (w : ℝ → ℝ) (c d : ℂ),
      (∀ᵐ x ∂volume, (w x : ℂ) = c * P x + d * conj (P x)) →
      ∀ r : ℝ, Assembly.FT w (r : ℂ) =
        c * Zeta23.paperFT (P : ℝ → ℂ) (r : ℂ)
        + d * conj (Zeta23.paperFT (P : ℝ → ℂ) ((-r : ℝ) : ℂ)) := by
    intro w c d hw r
    rw [hconj r]
    unfold Assembly.FT Zeta23.paperFT
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hexp r).const_mul c) ((hexpc r).const_mul d)]
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    rw [hx]
    ring
  have hure : ∀ᵐ x ∂volume, (u x : ℂ) = (1 / 2 : ℂ) * P x + (1 / 2 : ℂ) * conj (P x) := by
    filter_upwards [hue] with x hx
    rw [hx.1, Complex.re_eq_add_conj]
    ring
  have hvim : ∀ᵐ x ∂volume, (v x : ℂ)
      = (-Complex.I / 2) * P x + (Complex.I / 2) * conj (P x) := by
    filter_upwards [hue] with x hx
    rw [hx.2, Complex.im_eq_sub_conj]
    have hI : (Complex.I)⁻¹ = -Complex.I := Complex.inv_I
    rw [div_eq_mul_inv, mul_inv, hI]
    ring
  refine ⟨u, v, ?_, ?_, ?_⟩
  · refine part_dom g u hum hus (1 / 2) (1 / 2) (by norm_num) (by norm_num) ?_
    rw [← hP]
    exact key u _ _ hure
  · refine part_dom g v hvm hvs (-Complex.I / 2) (Complex.I / 2)
      (by simp) (by simp) ?_
    rw [← hP]
    exact key v _ _ hvim
  · rw [← hP]
    exact hsplit

/-! ## 6. The literature formula equals Wlit(real part) + Wlit(imaginary part) -/

theorem dom_integrable {u : ℝ → ℝ} (hu : Assembly.Dom u) : Integrable u := by
  have h : IntegrableOn u (Set.Icc (-Assembly.a) Assembly.a) :=
    (hu.1.locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_Icc
  have h2 := h.integrable_indicator measurableSet_Icc
  apply h2.congr
  filter_upwards with x
  by_cases hx : x ∈ Set.Icc (-Assembly.a) Assembly.a
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, hu.2.1 x hx]

theorem FT_continuous {u : ℝ → ℝ} (hu : Assembly.Dom u) :
    Continuous (fun r : ℝ => Assembly.FT u (r : ℂ)) :=
  paperFT_continuous (fun x => (u x : ℂ)) (dom_integrable hu).ofReal

theorem FT_sq_integrable {u : ℝ → ℝ} (hu : Assembly.Dom u) :
    Integrable (fun r : ℝ => ‖Assembly.FT u (r : ℂ)‖ ^ 2) := by
  have hm := ofReal_memLp hu.1
  let F : RealComplexL2 := hm.toLp (fun x => (u x : ℂ))
  have hFae : (F : ℝ → ℂ) =ᵐ[volume] fun x => (u x : ℂ) := hm.coeFn_toLp
  have hsupp : ∀ᵐ x ∂volume, x ∉ Set.Icc (-Assembly.a) Assembly.a → F x = 0 := by
    filter_upwards [hFae] with x hx
    intro hout
    rw [hx, hu.2.1 x hout, Complex.ofReal_zero]
  have h : Integrable (fun ξ => (1 : ℝ) * ‖(𝓕 F : RealComplexL2) ξ‖ ^ 2) := by
    simp only [one_mul]
    exact sq_integrable (𝓕 F : RealComplexL2)
  have h2 := to_r _ F hsupp (fun _ => 1) h
  apply h2.congr
  filter_upwards with r
  have e : Zeta23.paperFT (F : ℝ → ℂ) (r : ℂ) = Assembly.FT u (r : ℂ) := by
    unfold Zeta23.paperFT Assembly.FT
    apply integral_congr_ae
    filter_upwards [hFae] with x hx
    rw [hx]
  rw [one_mul, e]

theorem gamma_FT_integrable {u : ℝ → ℝ} (hu : Assembly.Dom u) :
    Integrable (fun r : ℝ => ‖Assembly.FT u (r : ℂ)‖ ^ 2 * Zeta23.EF.gammaBracket r) := by
  obtain ⟨K, hK, hb⟩ := LogCarrierGammaGrowth.gamma_logWeight_bound
  have h1 := FT_sq_integrable hu
  have h2 := hu.2.2
  apply ((h1.const_mul (K * Real.log 2)).add (h2.const_mul K)).mono'
  · exact (((FT_continuous hu).norm.pow 2).mul
      neutralActualZetaGammaBracket_continuous).aestronglyMeasurable
  · filter_upwards with r
    have hg : |Zeta23.EF.gammaBracket r| ≤ K * (Real.log 2 + Real.log (1 + |r|)) := by
      have h := hb (r / (2 * Real.pi))
      have e : 2 * Real.pi * (r / (2 * Real.pi)) = r := by
        have := Real.pi_ne_zero
        field_simp
      rw [e] at h
      refine h.trans (mul_le_mul_of_nonneg_left ?_ hK)
      unfold V08I.logWeight
      rw [e]
      have hr := abs_nonneg r
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left hg (sq_nonneg _)).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    ring

theorem corr_even (u : ℝ → ℝ) (t : ℝ) : Assembly.corr u (-t) = Assembly.corr u t := by
  unfold Assembly.corr
  rw [← integral_sub_right_eq_self (fun x => u x * u (x - -t)) t]
  apply integral_congr_ae
  filter_upwards with x
  have e : x - t - -t = x := by ring
  rw [e, mul_comm]

theorem cross_swap (u v : ℝ → ℝ) (t : ℝ) :
    (∫ s, v s * u (s - -t)) = ∫ s, u s * v (s - t) := by
  rw [← integral_sub_right_eq_self (fun s => v s * u (s - -t)) t]
  apply integral_congr_ae
  filter_upwards with s
  have e : s - t - -t = s := by ring
  rw [e, mul_comm]

theorem corr_far {u : ℝ → ℝ} (hu : Assembly.Dom u) (t : ℝ) (ht : 2 * Assembly.a < t) :
    Assembly.corr u t = 0 := by
  unfold Assembly.corr
  apply integral_eq_zero_of_ae
  filter_upwards with s
  by_cases h : s ∈ Set.Icc (-Assembly.a) Assembly.a
  · have h2 : s - t ∉ Set.Icc (-Assembly.a) Assembly.a := by
      intro hc
      have h3 := h.2
      have h4 := hc.1
      linarith
    simp [hu.2.1 _ h2]
  · simp [hu.2.1 _ h]

theorem prime_summable {u : ℝ → ℝ} (hu : Assembly.Dom u) :
    Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n / Real.sqrt n)
      * (2 * Assembly.corr u (Real.log n))) := by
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
  rw [corr_far hu _ h3]
  ring

theorem formula (g : NeutralLogHilbertCarrier Assembly.a) (u v : ℝ → ℝ)
    (hu : Assembly.Dom u) (hv : Assembly.Dom v)
    (hsplit : (neutralLogPhysical g.val : ℝ → ℂ) =ᵐ[volume]
      fun x => (u x : ℂ) + Complex.I * (v x : ℂ)) :
    arithmeticForm Assembly.a g = Assembly.Wlit u + Assembly.Wlit v := by
  obtain ⟨P, hP⟩ : ∃ P : RealComplexL2, P = neutralLogPhysical g.val := ⟨_, rfl⟩
  rw [← hP] at hsplit
  have hsupp : ∀ᵐ x ∂volume, x ∉ Set.Icc (-Assembly.a) Assembly.a → P x = 0 := by
    rw [hP]
    exact neutralLogHilbertCarrier_supported g
  have hwin : neutralWindowRepresentative Assembly.a P
      =ᵐ[volume] fun x => (u x : ℂ) + Complex.I * (v x : ℂ) :=
    (LogCarrierFourierAttachment.supported_window_ae _ P hsupp).trans hsplit
  have hexp : ∀ (w : ℝ → ℝ), Assembly.Dom w → ∀ z : ℂ,
      Integrable (fun x : ℝ => (w x : ℂ) * Complex.exp (Complex.I * z * (x : ℂ))) := by
    intro w hw z
    have hm := ofReal_memLp hw.1
    let F : RealComplexL2 := hm.toLp (fun x => (w x : ℂ))
    apply (neutralWindowRepresentative_twist_integrable Assembly.a F z).congr
    filter_upwards [hm.coeFn_toLp] with x hx
    have hx' : F x = (w x : ℂ) := hx
    by_cases h : x ∈ Set.Icc (-Assembly.a) Assembly.a
    · simp only [neutralWindowRepresentative, Set.indicator_of_mem h, hx']
    · simp only [neutralWindowRepresentative, Set.indicator_of_notMem h, hw.2.1 x h,
        Complex.ofReal_zero]
  have heval : ∀ z : ℂ, neutralWindowEvaluation Assembly.a z P
      = Assembly.FT u z + Complex.I * Assembly.FT v z := by
    intro z
    unfold neutralWindowEvaluation
    rw [← integral_indicator measurableSet_Icc]
    unfold Assembly.FT
    rw [← integral_const_mul, ← integral_add (hexp u hu z) ((hexp v hv z).const_mul _)]
    apply integral_congr_ae
    filter_upwards [hwin] with x hx
    have e : (Set.Icc (-Assembly.a) Assembly.a).indicator
        (fun y => P y * Complex.exp (Complex.I * z * (y : ℂ))) x
        = neutralWindowRepresentative Assembly.a P x
          * Complex.exp (Complex.I * z * (x : ℂ)) := by
      by_cases h : x ∈ Set.Icc (-Assembly.a) Assembly.a
      · simp only [neutralWindowRepresentative, Set.indicator_of_mem h]
      · simp only [neutralWindowRepresentative, Set.indicator_of_notMem h, zero_mul]
    rw [e, hx]
    ring
  have hh : ∀ z : ℂ, Zeta23.paperFT (neutralWindowCorrelation Assembly.a P P) z
      = (Assembly.FT u (-z) - Complex.I * Assembly.FT v (-z))
        * (Assembly.FT u z + Complex.I * Assembly.FT v z) := by
    intro z
    rw [← neutralRawTransform_eq_paperFT, neutralWindowCorrelation_rawTransform,
      heval, heval, map_add, map_mul, Complex.conj_I, conj_FT, conj_FT,
      Complex.conj_conj]
    ring
  have hk : ∀ t : ℝ, neutralWindowCorrelation Assembly.a P P t
      = ((Assembly.corr u t + Assembly.corr v t : ℝ) : ℂ)
        + Complex.I * (((∫ s, v s * u (s - t)) - ∫ s, u s * v (s - t) : ℝ) : ℂ) := by
    intro t
    have hshift : ∀ w : ℝ → ℝ, Assembly.Dom w → MemLp (fun s => w (s - t)) 2 volume :=
      fun w hw => hw.1.comp_measurePreserving (measurePreserving_sub_right volume t)
    have i1 : Integrable (fun s => u s * u (s - t)) := hu.1.integrable_mul (hshift u hu)
    have i2 : Integrable (fun s => v s * v (s - t)) := hv.1.integrable_mul (hshift v hv)
    have i3 : Integrable (fun s => v s * u (s - t)) := hv.1.integrable_mul (hshift u hu)
    have i4 : Integrable (fun s => u s * v (s - t)) := hu.1.integrable_mul (hshift v hv)
    have hwin' : ∀ᵐ s ∂volume, neutralWindowRepresentative Assembly.a P (s - t)
        = (u (s - t) : ℂ) + Complex.I * (v (s - t) : ℂ) :=
      (measurePreserving_sub_right volume t).quasiMeasurePreserving.ae hwin
    have e1 : neutralWindowCorrelation Assembly.a P P t
        = ∫ s, (((u s * u (s - t) + v s * v (s - t) : ℝ) : ℂ)
          + Complex.I * ((v s * u (s - t) - u s * v (s - t) : ℝ) : ℂ)) := by
      unfold neutralWindowCorrelation
      apply integral_congr_ae
      filter_upwards [hwin, hwin'] with s h1 h2
      rw [h1, h2, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal,
        Complex.conj_ofReal]
      push_cast
      linear_combination (-((v s : ℂ) * (v (s - t) : ℂ))) * Complex.I_sq
    have j1 : Integrable (fun s => ((u s * u (s - t) + v s * v (s - t) : ℝ) : ℂ)) :=
      (i1.add i2).ofReal
    have j2 : Integrable (fun s => ((v s * u (s - t) - u s * v (s - t) : ℝ) : ℂ)) :=
      (i3.sub i4).ofReal
    rw [e1, integral_add j1 (j2.const_mul _), integral_const_mul,
      integral_complex_ofReal, integral_complex_ofReal, integral_add i1 i2,
      integral_sub i3 i4]
    rfl
  have hsample : ∀ t : ℝ, neutralWindowCorrelation Assembly.a P P t
      + neutralWindowCorrelation Assembly.a P P (-t)
      = ((2 * Assembly.corr u t + 2 * Assembly.corr v t : ℝ) : ℂ) := by
    intro t
    have c1 := cross_swap u v t
    have c2 : (∫ s, u s * v (s - -t)) = ∫ s, v s * u (s - t) := cross_swap v u t
    rw [hk t, hk (-t), corr_even, corr_even, c1, c2]
    push_cast
    ring
  -- pole term
  have hreal : ∀ (w : ℝ → ℝ), conj (Assembly.FT w (-Complex.I / 2))
      = Assembly.FT w (-Complex.I / 2) := by
    intro w
    rw [conj_FT]
    congr 1
    rw [map_div₀, map_neg, Complex.conj_I, map_ofNat]
    ring
  have hreal' : ∀ (w : ℝ → ℝ), conj (Assembly.FT w (Complex.I / 2))
      = Assembly.FT w (Complex.I / 2) := by
    intro w
    rw [conj_FT]
    congr 1
    rw [map_div₀, Complex.conj_I, map_ofNat]
    ring
  have hpoleW : ∀ (w : ℝ → ℝ),
      ((2 * (Assembly.FT w (Complex.I / 2)
        * conj (Assembly.FT w (-Complex.I / 2))).re : ℝ) : ℂ)
      = 2 * (Assembly.FT w (Complex.I / 2) * Assembly.FT w (-Complex.I / 2)) := by
    intro w
    rw [hreal]
    have him : conj (Assembly.FT w (Complex.I / 2) * Assembly.FT w (-Complex.I / 2))
        = Assembly.FT w (Complex.I / 2) * Assembly.FT w (-Complex.I / 2) := by
      rw [map_mul, hreal, hreal']
    rw [Complex.ofReal_mul, Complex.conj_eq_iff_re.mp him]
    norm_num
  have hpole : Zeta23.paperFT (neutralWindowCorrelation Assembly.a P P) (Complex.I / 2)
      + Zeta23.paperFT (neutralWindowCorrelation Assembly.a P P) (-Complex.I / 2)
      = ((2 * (Assembly.FT u (Complex.I / 2)
            * conj (Assembly.FT u (-Complex.I / 2))).re
          + 2 * (Assembly.FT v (Complex.I / 2)
            * conj (Assembly.FT v (-Complex.I / 2))).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, hpoleW u, hpoleW v, hh, hh]
    have e1 : -(Complex.I / 2) = -Complex.I / 2 := by ring
    have e2 : -(-Complex.I / 2) = Complex.I / 2 := by ring
    rw [e1, e2]
    linear_combination (-(Assembly.FT v (Complex.I / 2)
      * Assembly.FT v (-Complex.I / 2)) * 2) * Complex.I_sq
  -- prime term
  have hprime : (∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
        * (neutralWindowCorrelation Assembly.a P P (Real.log n)
          + neutralWindowCorrelation Assembly.a P P (-Real.log n)))
      = (((∑' n : ℕ, (ArithmeticFunction.vonMangoldt n / Real.sqrt n)
            * (2 * Assembly.corr u (Real.log n)))
          + ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n / Real.sqrt n)
            * (2 * Assembly.corr v (Real.log n)) : ℝ) : ℂ) := by
    rw [← (prime_summable hu).tsum_add (prime_summable hv), Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    rw [hsample]
    push_cast
    ring
  -- Gamma term
  let c : ℝ → ℂ := fun r => Complex.I *
    (conj (Assembly.FT u (r : ℂ)) * Assembly.FT v (r : ℂ)
      - conj (Assembly.FT v (r : ℂ)) * Assembly.FT u (r : ℂ))
  have hsplitr : ∀ r : ℝ,
      Zeta23.paperFT (neutralWindowCorrelation Assembly.a P P) (r : ℂ)
        * (Zeta23.EF.gammaBracket r : ℂ)
      = ((‖Assembly.FT u (r : ℂ)‖ ^ 2 * Zeta23.EF.gammaBracket r : ℝ) : ℂ)
        + ((‖Assembly.FT v (r : ℂ)‖ ^ 2 * Zeta23.EF.gammaBracket r : ℝ) : ℂ)
        + c r * (Zeta23.EF.gammaBracket r : ℂ) := by
    intro r
    have eu : Assembly.FT u (-(r : ℂ)) = conj (Assembly.FT u (r : ℂ)) := by
      rw [conj_FT_real, Complex.ofReal_neg]
    have ev : Assembly.FT v (-(r : ℂ)) = conj (Assembly.FT v (r : ℂ)) := by
      rw [conj_FT_real, Complex.ofReal_neg]
    have nu : ((‖Assembly.FT u (r : ℂ)‖ : ℂ)) ^ 2
        = conj (Assembly.FT u (r : ℂ)) * Assembly.FT u (r : ℂ) :=
      (RCLike.conj_mul _).symm
    have nv : ((‖Assembly.FT v (r : ℂ)‖ : ℂ)) ^ 2
        = conj (Assembly.FT v (r : ℂ)) * Assembly.FT v (r : ℂ) :=
      (RCLike.conj_mul _).symm
    rw [hh, eu, ev]
    simp only [c, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [nu, nv]
    linear_combination (-(conj (Assembly.FT v (r : ℂ)) * Assembly.FT v (r : ℂ)
      * (Zeta23.EF.gammaBracket r : ℂ))) * Complex.I_sq
  have gu : Integrable (fun r : ℝ =>
      ((‖Assembly.FT u (r : ℂ)‖ ^ 2 * Zeta23.EF.gammaBracket r : ℝ) : ℂ)) :=
    (gamma_FT_integrable hu).ofReal
  have gv : Integrable (fun r : ℝ =>
      ((‖Assembly.FT v (r : ℂ)‖ ^ 2 * Zeta23.EF.gammaBracket r : ℝ) : ℂ)) :=
    (gamma_FT_integrable hv).ofReal
  have hcm : Continuous (fun r : ℝ => c r * (Zeta23.EF.gammaBracket r : ℂ)) := by
    have cu := FT_continuous hu
    have cv := FT_continuous hv
    exact (continuous_const.mul (((Complex.continuous_conj.comp cu).mul cv).sub
      ((Complex.continuous_conj.comp cv).mul cu))).mul
      (Complex.continuous_ofReal.comp neutralActualZetaGammaBracket_continuous)
  have gc : Integrable (fun r : ℝ => c r * (Zeta23.EF.gammaBracket r : ℂ)) := by
    have hb := ((gamma_FT_integrable hu).norm.add (gamma_FT_integrable hv).norm)
    apply hb.mono' hcm.aestronglyMeasurable
    filter_upwards with r
    simp only [Pi.add_apply, c, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      norm_pow, Real.norm_eq_abs, abs_norm]
    have h1 : ‖conj (Assembly.FT u (r : ℂ)) * Assembly.FT v (r : ℂ)
        - conj (Assembly.FT v (r : ℂ)) * Assembly.FT u (r : ℂ)‖
        ≤ ‖Assembly.FT u (r : ℂ)‖ ^ 2 + ‖Assembly.FT v (r : ℂ)‖ ^ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
      nlinarith [sq_nonneg (‖Assembly.FT u (r : ℂ)‖ - ‖Assembly.FT v (r : ℂ)‖)]
    refine (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans (le_of_eq ?_)
    ring
  have hodd : (∫ r : ℝ, c r * (Zeta23.EF.gammaBracket r : ℂ)) = 0 := by
    have h1 : (∫ r : ℝ, c (-r) * (Zeta23.EF.gammaBracket (-r) : ℂ))
        = ∫ r : ℝ, c r * (Zeta23.EF.gammaBracket r : ℂ) :=
      integral_neg_eq_self (fun r => c r * (Zeta23.EF.gammaBracket r : ℂ)) volume
    have h2 : ∀ r : ℝ, c (-r) * (Zeta23.EF.gammaBracket (-r) : ℂ)
        = -(c r * (Zeta23.EF.gammaBracket r : ℂ)) := by
      intro r
      simp only [c]
      rw [← conj_FT_real u r, ← conj_FT_real v r, neutralActualZetaGammaBracket_even,
        Complex.conj_conj, Complex.conj_conj]
      ring
    simp only [h2, integral_neg] at h1
    exact CharZero.neg_eq_self_iff.mp h1
  have hgamma : (∫ r : ℝ, Zeta23.paperFT (neutralWindowCorrelation Assembly.a P P) (r : ℂ)
        * (Zeta23.EF.gammaBracket r : ℂ))
      = (((∫ r : ℝ, ‖Assembly.FT u (r : ℂ)‖ ^ 2 * Zeta23.EF.gammaBracket r)
          + ∫ r : ℝ, ‖Assembly.FT v (r : ℂ)‖ ^ 2 * Zeta23.EF.gammaBracket r : ℝ) : ℂ) := by
    simp only [hsplitr]
    have guv : Integrable (fun r : ℝ =>
        ((‖Assembly.FT u (r : ℂ)‖ ^ 2 * Zeta23.EF.gammaBracket r : ℝ) : ℂ)
        + ((‖Assembly.FT v (r : ℂ)‖ ^ 2 * Zeta23.EF.gammaBracket r : ℝ) : ℂ)) :=
      gu.add gv
    rw [integral_add guv gc, integral_add gu gv, hodd, add_zero,
      integral_complex_ofReal, integral_complex_ofReal, Complex.ofReal_add]
  have total : Zeta23.EF.literatureRHS (neutralWindowCorrelation Assembly.a P P)
      = ((Assembly.Wlit u + Assembly.Wlit v : ℝ) : ℂ) := by
    unfold Zeta23.EF.literatureRHS
    rw [hpole, hprime, hgamma]
    unfold Assembly.Wlit
    have eg : ∀ r : ℝ, Assembly.gammaBracket r = Zeta23.EF.gammaBracket r := fun _ => rfl
    simp only [eg]
    push_cast
    ring
  unfold arithmeticForm
  rw [← hP, total, Complex.ofReal_re]

/-! ## 7. The full-domain statement -/

theorem Wlit_ae_zero (u : ℝ → ℝ) (h : u =ᵐ[volume] 0) : Assembly.Wlit u = 0 := by
  have hF : ∀ z : ℂ, Assembly.FT u z = 0 := by
    intro z
    unfold Assembly.FT
    apply integral_eq_zero_of_ae
    filter_upwards [h] with x hx
    simp [hx]
  have hc : ∀ t : ℝ, Assembly.corr u t = 0 := by
    intro t
    unfold Assembly.corr
    apply integral_eq_zero_of_ae
    filter_upwards [h] with x hx
    simp [hx]
  unfold Assembly.Wlit
  simp [hF, hc]

theorem zero_dom : Assembly.Dom (0 : ℝ → ℝ) := by
  refine ⟨MemLp.zero, fun x _ => rfl, ?_⟩
  have e : (fun r : ℝ => Real.log (1 + |r|) * ‖Assembly.FT (0 : ℝ → ℝ) (r : ℂ)‖ ^ 2)
      = fun _ => (0 : ℝ) := by
    funext r
    have : Assembly.FT (0 : ℝ → ℝ) (r : ℂ) = 0 := by
      unfold Assembly.FT
      simp
    rw [this]
    simp
  rw [e]
  exact integrable_zero _ _ _

theorem norms_le (f : ℝ → ℝ) (hf : Assembly.Dom f)
    (g : NeutralLogHilbertCarrier Assembly.a)
    (hg : (neutralLogPhysical g.val : ℝ → ℂ) =ᵐ[volume] fun x => (f x : ℂ)) :
    Assembly.normSq f + Assembly.elog f ≤ (2 + Real.log (2 * Real.pi)) * ‖g‖ ^ 2 := by
  obtain ⟨P, hP⟩ : ∃ P : RealComplexL2, P = neutralLogPhysical g.val := ⟨_, rfl⟩
  rw [← hP] at hg
  have hsupp : ∀ᵐ x ∂volume, x ∉ Set.Icc (-Assembly.a) Assembly.a → P x = 0 := by
    rw [hP]
    exact neutralLogHilbertCarrier_supported g
  have hE : Integrable (fun ξ => logarithmicFourierWeight ξ
      * ‖(𝓕 P : RealComplexL2) ξ‖ ^ 2) volume := by
    rw [hP]
    exact neutralLogPhysical_energy g.val
  have hN : ‖g‖ ^ 2 = ∫ ξ, logarithmicFourierWeight ξ
      * ‖(𝓕 P : RealComplexL2) ξ‖ ^ 2 := by
    rw [hP]
    exact neutralLogHilbertCarrier_norm_sq g
  have h2 : Integrable (fun ξ => ‖(𝓕 P : RealComplexL2) ξ‖ ^ 2) :=
    sq_integrable (𝓕 P : RealComplexL2)
  have hn : Assembly.normSq f ≤ ‖g‖ ^ 2 := by
    have e1 : Assembly.normSq f = ‖P‖ ^ 2 := by
      rw [l2_norm_sq]
      unfold Assembly.normSq
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have e2 : ‖(𝓕 P : RealComplexL2)‖ = ‖P‖ :=
      (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map P
    rw [e1, ← e2, l2_norm_sq, hN]
    apply integral_mono h2 hE
    intro ξ
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_logarithmicFourierWeight ξ)
  have hpt : ∀ r : ℝ, Zeta23.paperFT (P : ℝ → ℂ) (r : ℂ) = Assembly.FT f (r : ℂ) := by
    intro r
    unfold Zeta23.paperFT Assembly.FT
    apply integral_congr_ae
    filter_upwards [hg] with x hx
    rw [hx]
  have hl : Assembly.elog f ≤ (1 + Real.log (2 * Real.pi)) * ‖g‖ ^ 2 := by
    let G : ℝ → ℝ := fun r => Real.log (1 + |r|) * ‖Assembly.FT f (r : ℂ)‖ ^ 2
    have h := Measure.integral_comp_mul_left G (-2 * Real.pi)
    have habs : |(-2 * Real.pi)⁻¹| = 1 / (2 * Real.pi) := by
      rw [show -2 * Real.pi = -(2 * Real.pi) by ring,
        inv_neg, abs_neg, abs_of_pos (inv_pos.mpr (by positivity))]
      simp only [one_div]
    rw [habs, smul_eq_mul] at h
    have e : Assembly.elog f = ∫ ξ, G (-2 * Real.pi * ξ) := by
      rw [h]
      rfl
    rw [e, hN, ← integral_const_mul]
    have hR : (-2 * Real.pi) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    apply integral_mono_ae (hf.2.2.comp_mul_left' hR) (hE.const_mul _)
    filter_upwards [l2_fourier_paperFT _ P hsupp] with ξ hξ
    show Real.log (1 + |-2 * Real.pi * ξ|)
        * ‖Assembly.FT f ((-2 * Real.pi * ξ : ℝ) : ℂ)‖ ^ 2 ≤ _
    rw [← hpt, ← hξ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (crWeight_le ξ _ (abs_neg_two_pi_mul ξ)) (sq_nonneg _)
  linarith

/-- The complex form of the statement, on the whole carrier: strict positivity on the nonzero
REAL functions gives coercivity for every complex vector. -/
theorem carrier_coercive_of_real_positivity
    (hpos : ∀ f, Assembly.Dom f → ¬ f =ᵐ[volume] 0 → 0 < Assembly.Wlit f) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : NeutralLogHilbertCarrier Assembly.a,
      δ * ‖g‖ ^ 2 ≤ arithmeticForm Assembly.a g := by
  have ha : (0 : ℝ) < Assembly.a := by
    unfold Assembly.a
    norm_num
  have hnn : ∀ f, Assembly.Dom f → 0 ≤ Assembly.Wlit f := by
    intro f hf
    by_cases h : f =ᵐ[volume] 0
    · rw [Wlit_ae_zero f h]
    · exact (hpos f hf h).le
  have hcar : ∀ g : NeutralLogHilbertCarrier Assembly.a,
      neutralLogPhysical g.val ≠ 0 → 0 < arithmeticForm Assembly.a g := by
    intro g hg
    obtain ⟨u, v, hu, hv, hs⟩ := decompose g
    rw [formula g u v hu hv hs]
    by_cases h1 : u =ᵐ[volume] 0
    · by_cases h2 : v =ᵐ[volume] 0
      · exfalso
        apply hg
        apply Lp.ext
        filter_upwards [hs, h1, h2, Lp.coeFn_zero ℂ 2 volume] with x hx a1 a2 a3
        rw [hx, a1, a2, a3]
        simp
      · have := hpos v hv h2
        have := hnn u hu
        linarith
    · have := hpos u hu h1
      have := hnn v hv
      linarith
  exact coercive_of_strict Assembly.a ha hcar

/-- Strict positivity on the nonzero real functions of the domain is enough. -/
theorem coercive_of_real_positivity
    (hpos : ∀ f, Assembly.Dom f → ¬ f =ᵐ[volume] 0 → 0 < Assembly.Wlit f) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f, Assembly.Dom f →
      ε * (Assembly.normSq f + Assembly.elog f) ≤ Assembly.Wlit f := by
  obtain ⟨δ, hδ, hgap⟩ := carrier_coercive_of_real_positivity hpos
  have hC : (0 : ℝ) < 2 + Real.log (2 * Real.pi) := by
    have := log_two_pi_nonneg
    linarith
  refine ⟨δ / (2 + Real.log (2 * Real.pi)), div_pos hδ hC, fun f hf => ?_⟩
  obtain ⟨g, hg⟩ := real_embed f hf
  have hs : (neutralLogPhysical g.val : ℝ → ℂ) =ᵐ[volume]
      fun x => (f x : ℂ) + Complex.I * (((0 : ℝ → ℝ) x : ℝ) : ℂ) := by
    filter_upwards [hg] with x hx
    rw [hx]
    simp
  have e : arithmeticForm Assembly.a g = Assembly.Wlit f := by
    rw [formula g f 0 hf zero_dom hs,
      Wlit_ae_zero 0 Filter.EventuallyEq.rfl, add_zero]
  have h1 := norms_le f hf g hg
  have h2 := hgap g
  rw [e] at h2
  rw [div_mul_eq_mul_div, div_le_iff₀ hC]
  have h3 := mul_le_mul_of_nonneg_left h1 hδ.le
  have h4 := mul_le_mul_of_nonneg_right h2 hC.le
  have h5 : δ * ((2 + Real.log (2 * Real.pi)) * ‖g‖ ^ 2)
      = δ * ‖g‖ ^ 2 * (2 + Real.log (2 * Real.pi)) := by ring
  linarith

/-- The form in which CR-ALP's sector argument delivers positivity: an L² bound. No separate
Garding hypothesis is used. -/
theorem coercive_of_l2_bound
    (h : ∃ K : ℝ, 0 < K ∧ ∀ f, Assembly.Dom f → Assembly.normSq f ≤ K * Assembly.Wlit f) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f, Assembly.Dom f →
      ε * (Assembly.normSq f + Assembly.elog f) ≤ Assembly.Wlit f := by
  obtain ⟨K, hK, hb⟩ := h
  apply coercive_of_real_positivity
  intro f hf hne
  have hi : Integrable (fun x => f x ^ 2) := hf.1.integrable_sq
  have h0 : 0 ≤ Assembly.normSq f := integral_nonneg (fun x => sq_nonneg _)
  have h1 : Assembly.normSq f ≠ 0 := by
    intro hz
    apply hne
    have h2 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (f x)) hi).mp hz
    filter_upwards [h2] with x hx
    exact pow_eq_zero_iff (n := 2) two_ne_zero |>.mp hx
  have h3 : 0 < K * Assembly.Wlit f :=
    lt_of_lt_of_le (lt_of_le_of_ne h0 (Ne.symm h1)) (hb f hf)
  exact pos_of_mul_pos_right h3 hK.le

end CRALP.ReturnBridge

#print axioms CRALP.ReturnBridge.coercive_of_strict
#print axioms CRALP.ReturnBridge.real_embed
#print axioms CRALP.ReturnBridge.decompose
#print axioms CRALP.ReturnBridge.formula
#print axioms CRALP.ReturnBridge.carrier_coercive_of_real_positivity
#print axioms CRALP.ReturnBridge.coercive_of_real_positivity
#print axioms CRALP.ReturnBridge.coercive_of_l2_bound
