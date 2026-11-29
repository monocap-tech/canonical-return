import WeilDefect.MasterReturn.LogCarrierCompactFactor
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! RETURN109-I: positivity seed and first-critical neutral mode.
The arithmetic form of every aperture below a fixed bound is the restriction of
one continuous functional on the common spectral coordinate space. Compactness
of the physical inclusion at the bound then gives an aperture with nonnegative
form, and, if some aperture has a negative value, a largest nonnegative aperture
carrying a unit vector in the kernel of the signed operator.
No neutral exclusion, strict aperture monotonicity or global positivity is
claimed. -/
namespace WeilDefect.MasterReturn.LogCarrierFirstCrossing

open MeasureTheory Filter InnerProductSpace
open scoped InnerProduct FourierTransform Topology ComplexConjugate ENNReal
open WeilDefect.MasterRecon
open LogCarrierContinuous LogCarrierPrimePole LogCarrierClosedDomainIdentity
open LogCarrierCompactFactor LogCarrierInteriorDensity LogCarrierCompressionLift
open LogCarrierCompressionL2
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

/- Aperture structure of the supported carriers. -/

theorem mem_carrier_iff (a : ℝ) (v : V08I.FullL2) :
    v ∈ V08I.logCarrier a ↔
      ∀ᵐ x ∂volume, x ∉ Set.Icc (-a) a → V08I.physicalMap v x = 0 := by
  constructor
  · intro h
    exact V08I.physicalInclusion_support a ⟨v, h⟩
  · intro h
    change V08I.supportConstraint a v = 0
    apply Lp.ext
    filter_upwards [V08I.multiplier_ae (V08I.outsideMask a) (V08I.outsideMask_measurable a)
        1 (V08I.outsideMask_bound a) (V08I.physicalMap v),
      Lp.coeFn_zero ℂ 2 (volume : Measure ℝ), h] with x h1 h0 h2
    change (V08I.multiplier (V08I.outsideMask a) (V08I.outsideMask_measurable a) 1
      (V08I.outsideMask_bound a) (V08I.physicalMap v) : ℝ → ℂ) x = (0 : V08I.FullL2) x
    rw [h1, show (0 : V08I.FullL2) x = 0 from h0]
    unfold V08I.outsideMask
    by_cases hx : x ∈ Set.Icc (-a) a
    · rw [Set.indicator_of_notMem (show x ∉ (Set.Icc (-a) a)ᶜ from fun hc => hc hx), zero_mul]
    · rw [h2 hx, mul_zero]

theorem carrier_mono {a b : ℝ} (hab : a ≤ b) {v : V08I.FullL2}
    (hv : v ∈ V08I.logCarrier a) : v ∈ V08I.logCarrier b := by
  rw [mem_carrier_iff] at hv ⊢
  filter_upwards [hv] with x hx hout
  exact hx fun h => hout (Set.Icc_subset_Icc (neg_le_neg hab) hab h)

theorem carrier_of_forall_gt {a : ℝ} {v : V08I.FullL2}
    (h : ∀ c, a < c → v ∈ V08I.logCarrier c) : v ∈ V08I.logCarrier a := by
  have hall : ∀ n : ℕ, ∀ᵐ x ∂volume,
      x ∉ Set.Icc (-(a + 1 / ((n : ℝ) + 1))) (a + 1 / ((n : ℝ) + 1)) →
        V08I.physicalMap v x = 0 := fun n =>
    (mem_carrier_iff _ _).1 (h _ (lt_add_of_pos_right a (by positivity)))
  rw [mem_carrier_iff]
  filter_upwards [ae_all_iff.mpr hall] with x hx hout
  have habs : a < |x| := by
    by_contra hc
    exact hout (abs_le.mp (not_lt.mp hc))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr habs)
  apply hx n
  intro hin
  have := abs_le.mpr hin
  linarith

theorem carrier_zero {v : V08I.FullL2} (hv : v ∈ V08I.logCarrier 0) :
    V08I.physicalMap v = 0 := by
  rw [mem_carrier_iff] at hv
  apply Lp.ext
  filter_upwards [hv, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ),
    Measure.ae_ne (volume : Measure ℝ) 0] with x hx h0 hne
  rw [show (0 : V08I.FullL2) x = 0 from h0]
  apply hx
  intro hin
  exact hne (le_antisymm hin.2 (by simpa using hin.1))

/- Compactness with lower semicontinuity of the spectral norm. -/

theorem fourier_physical (v : V08I.FullL2) :
    (Lp.fourierTransformₗᵢ ℝ ℂ) (V08I.physicalMap v) = V08I.unweight v :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply _

theorem limit_realization (w : ℕ → V08I.FullL2) (hw : ∀ n, ‖w n‖ ≤ 1)
    (f : V08I.FullL2)
    (hf : Tendsto (fun n => V08I.physicalMap (w n)) atTop (𝓝 f)) :
    ∃ y : V08I.FullL2, ‖y‖ ≤ 1 ∧ V08I.physicalMap y = f := by
  set Ff : V08I.FullL2 := (Lp.fourierTransformₗᵢ ℝ ℂ) f with hFf
  have hu : Tendsto (fun n => V08I.unweight (w n)) atTop (𝓝 Ff) := by
    have h := ((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.tendsto f).comp hf
    exact h.congr fun n => fourier_physical (w n)
  obtain ⟨ns, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  let s : ℝ → ℂ := fun u => (Real.sqrt (V08I.logWeight u) : ℂ)
  have hs0 : ∀ u, s u ≠ 0 := fun u =>
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (V08I.logWeight_pos u)).ne'
  have hinv : ∀ u, V08I.inverseWeight u = (s u)⁻¹ := fun u => by
    unfold V08I.inverseWeight
    exact Complex.ofReal_inv _
  have hmul : ∀ n, ∀ᵐ u ∂volume,
      (V08I.unweight (w n) : ℝ → ℂ) u = V08I.inverseWeight u * (w n : ℝ → ℂ) u := fun n =>
    V08I.multiplier_ae V08I.inverseWeight V08I.inverseWeight_measurable _
      V08I.inverseWeight_bound (w n)
  let g : ℝ → ℂ := fun u => s u * (Ff : ℝ → ℂ) u
  have hsm : Measurable s :=
    Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp V08I.logWeight_continuous.measurable)
  have hgm : AEStronglyMeasurable g volume :=
    hsm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable Ff)
  have hlim : ∀ᵐ u ∂volume,
      Tendsto (fun k => (w (ns k) : ℝ → ℂ) u) atTop (𝓝 (g u)) := by
    filter_upwards [hae, ae_all_iff.mpr hmul] with u h1 h2
    have h3 := h1.const_mul (s u)
    refine h3.congr fun k => ?_
    rw [h2 (ns k), hinv, ← mul_assoc, mul_inv_cancel₀ (hs0 u), one_mul]
  have hle : eLpNorm g 2 volume ≤ 1 := by
    refine le_trans (Lp.eLpNorm_lim_le_liminf_eLpNorm
      (fun k => Lp.aestronglyMeasurable (w (ns k))) g hgm hlim) ?_
    refine liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_)
    rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (w (ns k))), ← Lp.norm_def]
    exact ENNReal.ofReal_le_one.mpr (hw _)
  have hg : MemLp g 2 volume := memLp_iff.mpr (lt_of_le_of_lt hle ENNReal.one_lt_top)
  refine ⟨hg.toLp g, ?_, ?_⟩
  · rw [Lp.norm_def, eLpNorm_congr_ae hg.coeFn_toLp]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
  · apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
    rw [fourier_physical, ← hFf]
    apply Lp.ext
    filter_upwards [V08I.multiplier_ae V08I.inverseWeight V08I.inverseWeight_measurable _
      V08I.inverseWeight_bound (hg.toLp g), hg.coeFn_toLp] with u h1 h2
    change (V08I.multiplier V08I.inverseWeight V08I.inverseWeight_measurable _
      V08I.inverseWeight_bound (hg.toLp g) : ℝ → ℂ) u = (Ff : ℝ → ℂ) u
    rw [h1, h2, hinv]
    change (s u)⁻¹ * (s u * (Ff : ℝ → ℂ) u) = (Ff : ℝ → ℂ) u
    rw [← mul_assoc, inv_mul_cancel₀ (hs0 u), one_mul]

theorem physical_subsequence (A : ℝ) (hA : 0 ≤ A) (v : ℕ → V08I.FullL2)
    (hm : ∀ n, v n ∈ V08I.logCarrier A) (hn : ∀ n, ‖v n‖ ≤ 1) :
    ∃ f : V08I.FullL2, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => V08I.physicalMap (v (φ k))) atTop (𝓝 f) := by
  have hK : IsCompactOperator ((V08I.physicalInclusion A).toLinearMap) :=
    V08K.physicalInclusion_compact A hA
  have hc := hK.isCompact_closure_image_closedBall 1
  have hmem : ∀ n, V08I.physicalMap (v n) ∈
      closure (V08I.physicalInclusion A '' Metric.closedBall 0 1) := fun n =>
    subset_closure ⟨⟨v n, hm n⟩, mem_closedBall_zero_iff.mpr (hn n), rfl⟩
  obtain ⟨f, _, φ, hφ, ht⟩ := hc.tendsto_subseq hmem
  exact ⟨f, φ, hφ, ht⟩

/- One functional for all apertures below a bound. -/

def bform (A : ℝ) (N : ℕ) (f : V08I.FullL2) : ℝ :=
  (inner ℂ ((Lp.fourierTransformₗᵢ ℝ ℂ) f)
      (remainderOp ((Lp.fourierTransformₗᵢ ℝ ℂ) f)) +
    (inner ℂ (neutralSourceWindowMomentCLM A (-(1/2)) f)
        (neutralSourceWindowMomentCLM A (1/2) f) +
      inner ℂ (neutralSourceWindowMomentCLM A (1/2) f)
        (neutralSourceWindowMomentCLM A (-(1/2)) f)) -
    inner ℂ f (primeB N f)).re

def phiForm (A : ℝ) (N : ℕ) (v : V08I.FullL2) : ℝ :=
  ‖v‖ ^ 2 + bform A N (V08I.physicalMap v)

theorem bform_continuous (A : ℝ) (N : ℕ) : Continuous (bform A N) := by
  have hF : Continuous fun f : V08I.FullL2 => (Lp.fourierTransformₗᵢ ℝ ℂ) f :=
    (Lp.fourierTransformₗᵢ ℝ ℂ).continuous
  have hm : Continuous fun f : V08I.FullL2 => neutralSourceWindowMomentCLM A (-(1/2)) f :=
    (neutralSourceWindowMomentCLM A (-(1/2))).continuous
  have hp : Continuous fun f : V08I.FullL2 => neutralSourceWindowMomentCLM A (1/2) f :=
    (neutralSourceWindowMomentCLM A (1/2)).continuous
  exact Complex.continuous_re.comp
    (((hF.inner (𝕜 := ℂ) (remainderOp.continuous.comp hF)).add
      ((hm.inner (𝕜 := ℂ) hp).add (hp.inner (𝕜 := ℂ) hm))).sub
        (continuous_id.inner (𝕜 := ℂ) (primeB N).continuous))

theorem phiForm_continuous (A : ℝ) (N : ℕ) : Continuous (phiForm A N) :=
  (continuous_norm.pow 2).add
    ((bform_continuous A N).comp V08I.physicalMap.continuous)

theorem bform_smul (A : ℝ) (N : ℕ) (c : ℝ) (f : V08I.FullL2) :
    bform A N ((c : ℂ) • f) = c ^ 2 * bform A N f := by
  have hF : (Lp.fourierTransformₗᵢ ℝ ℂ) ((c : ℂ) • f) =
      (c : ℂ) • (Lp.fourierTransformₗᵢ ℝ ℂ) f :=
    (Lp.fourierTransformₗᵢ ℝ ℂ).map_smul _ _
  unfold bform
  rw [← Complex.re_ofReal_mul, Complex.ofReal_pow]
  congr 1
  simp only [hF, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  ring

theorem bform_zero (A : ℝ) (N : ℕ) : bform A N 0 = 0 := by
  have h := bform_smul A N 0 0
  simpa using h

theorem phiForm_smul (A : ℝ) (N : ℕ) (c : ℝ) (v : V08I.FullL2) :
    phiForm A N ((c : ℂ) • v) = c ^ 2 * phiForm A N v := by
  unfold phiForm
  rw [map_smul, bform_smul, norm_smul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

theorem phiForm_zero (A : ℝ) (N : ℕ) : phiForm A N 0 = 0 := by
  have h := phiForm_smul A N 0 0
  simpa using h

theorem moment_aperture {a A : ℝ} (haA : a ≤ A) (s : ℝ) (f : V08I.FullL2)
    (hs : ∀ᵐ x ∂volume, x ∉ Set.Icc (-a) a → f x = 0) :
    neutralSourceWindowMomentCLM a s f = neutralSourceWindowMomentCLM A s f := by
  rw [neutralSourceWindowMomentCLM_eq, neutralSourceWindowMomentCLM_eq]
  change (∫ x in Set.Icc (-a) a, f x * (Real.exp (s * x) : ℂ)) =
    ∫ x in Set.Icc (-A) A, f x * (Real.exp (s * x) : ℂ)
  rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  by_cases h : x ∈ Set.Icc (-a) a
  · have hA : x ∈ Set.Icc (-A) A := Set.Icc_subset_Icc (neg_le_neg haA) haA h
    rw [Set.indicator_of_mem h, Set.indicator_of_mem hA]
  · rw [Set.indicator_of_notMem h]
    by_cases hA : x ∈ Set.Icc (-A) A
    · rw [Set.indicator_of_mem hA, hx h, zero_mul]
    · rw [Set.indicator_of_notMem hA]

theorem arithmeticForm_eq_phi {a A : ℝ} (haA : a ≤ A) (N : ℕ)
    (hN : Real.exp (2 * A) < (N : ℝ)) (g : NeutralLogHilbertCarrier a) :
    arithmeticForm a g =
      phiForm A N (carrierContinuousEquiv a g : V08I.FullL2) := by
  have hN' : Real.exp (2 * a) < (N : ℝ) :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) hN
  rw [arithmeticForm_compact a N hN' g]
  set x := carrierContinuousEquiv a g with hx
  have hsupp := V08I.physicalInclusion_support a x
  have hmom : ∀ s, moment a s x =
      neutralSourceWindowMomentCLM A s (V08I.physicalInclusion a x) := fun s =>
    moment_aperture haA s _ hsupp
  have harch : inner ℂ x (archK a x) =
      inner ℂ (spectral a x) (remainderOp (spectral a x)) := by
    unfold archK
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
  have hpole : inner ℂ x (poleK a x) =
      inner ℂ (moment a (-(1/2)) x) (moment a (1/2) x) +
        inner ℂ (moment a (1/2) x) (moment a (-(1/2)) x) := by
    unfold poleK
    rw [ContinuousLinearMap.add_apply, inner_add_right,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right]
  have hprime : inner ℂ x (primeK a N x) =
      inner ℂ (V08I.physicalInclusion a x) (primeB N (V08I.physicalInclusion a x)) := by
    unfold primeK
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
  have hself : (inner ℂ x x).re = ‖(x : V08I.FullL2)‖ ^ 2 := by
    have h := inner_self_eq_norm_sq (𝕜 := ℂ) x
    exact h
  unfold compactPart
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply, inner_add_right, inner_sub_right]
  rw [harch, hpole, hprime, hmom, hmom, Complex.add_re, hself]
  rfl

/- Nonnegativity at an aperture. -/

def ArithmeticNonneg (a : ℝ) : Prop :=
  ∀ g : NeutralLogHilbertCarrier a, 0 ≤ arithmeticForm a g

def PhiNonneg (A : ℝ) (N : ℕ) (a : ℝ) : Prop :=
  ∀ v ∈ V08I.logCarrier a, 0 ≤ phiForm A N v

theorem nonneg_iff {a A : ℝ} (haA : a ≤ A) (N : ℕ)
    (hN : Real.exp (2 * A) < (N : ℝ)) :
    ArithmeticNonneg a ↔ PhiNonneg A N a := by
  constructor
  · intro h v hv
    obtain ⟨g, hg⟩ := (carrierContinuousEquiv a).surjective ⟨v, hv⟩
    have h1 := h g
    rw [arithmeticForm_eq_phi haA N hN g, hg] at h1
    exact h1
  · intro h g
    rw [arithmeticForm_eq_phi haA N hN g]
    exact h _ (carrierContinuousEquiv a g).property

theorem phiNonneg_mono {A : ℝ} {N : ℕ} {a b : ℝ} (hab : a ≤ b)
    (h : PhiNonneg A N b) : PhiNonneg A N a :=
  fun v hv => h v (carrier_mono hab hv)

theorem arithmeticNonneg_mono {a b : ℝ} (hab : a ≤ b) (h : ArithmeticNonneg b) :
    ArithmeticNonneg a := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (2 * b))
  exact (nonneg_iff hab N hN).2 (phiNonneg_mono hab ((nonneg_iff le_rfl N hN).1 h))

theorem phiNonneg_left_closed {A : ℝ} {N : ℕ} {c : ℝ} (hc : 0 < c)
    (h : ∀ b, 0 ≤ b → b < c → PhiNonneg A N b) : PhiNonneg A N c := by
  intro v hv
  let g : V08I.logCarrier c := ⟨v, hv⟩
  let s : ℕ → ℝ := fun n => 1 - radius 1 n
  have hs (n : ℕ) : (1/2 : ℝ) ≤ s n := by
    dsimp [s, radius]
    have h2 : (1:ℝ)/(2*((n:ℝ)+1)) ≤ 1/2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  have hslt (n : ℕ) : s n < 1 := by
    dsimp [s]
    linarith [radius_pos 1 (by norm_num) n]
  have hs' (n : ℕ) : s n ≤ 1 := (hslt n).le
  have ht : Tendsto s atTop (𝓝 1) := by
    simpa [s] using (tendsto_const_nhds (x := (1:ℝ))).sub (radius_tendsto 1)
  let q : ℕ → V08I.logCarrier c := fun n => compression c (s n) hc.le (hs n) (hs' n) g
  have hq : Tendsto (fun n => (q n : V08I.FullL2)) atTop (𝓝 v) :=
    (continuous_subtype_val.tendsto g).comp (compression_tendsto c hc.le g s hs hs' ht)
  have hqs (n : ℕ) : (q n : V08I.FullL2) ∈ V08I.logCarrier (s n * c) := by
    rw [mem_carrier_iff]
    have hsupp := compressedL2_support c (s n) hc.le (by linarith [hs n]) g
    have he : V08I.physicalMap (q n : V08I.FullL2) =
        compressedL2 c (s n) (by linarith [hs n]) g :=
      compression_physical c (s n) hc.le (hs n) (hs' n) g
    rw [he]
    exact hsupp
  have hpos (n : ℕ) : 0 ≤ phiForm A N (q n : V08I.FullL2) :=
    h (s n * c) (mul_nonneg (by linarith [hs n]) hc.le)
      (by nlinarith [mul_pos hc (sub_pos.mpr (hslt n))]) _ (hqs n)
  exact ge_of_tendsto' (((phiForm_continuous A N).tendsto v).comp hq) hpos

theorem negative_unit {A : ℝ} {N : ℕ} {a : ℝ} (h : ¬ PhiNonneg A N a) :
    ∃ v ∈ V08I.logCarrier a, ‖v‖ = 1 ∧ phiForm A N v < 0 := by
  unfold PhiNonneg at h
  push Not at h
  obtain ⟨v, hv, hneg⟩ := h
  have hv0 : v ≠ 0 := by
    intro h0
    rw [h0, phiForm_zero] at hneg
    exact lt_irrefl _ hneg
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, Submodule.smul_mem _ _ hv, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  · rw [phiForm_smul]
    exact mul_neg_of_pos_of_neg (pow_pos (inv_pos.mpr hn) 2) hneg

theorem negative_limit (A : ℝ) (hA : 0 ≤ A) (N : ℕ) (c : ℝ) (a : ℕ → ℝ)
    (haA : ∀ n, a n ≤ A) (hat : Tendsto a atTop (𝓝 c))
    (v : ℕ → V08I.FullL2) (hv : ∀ n, v n ∈ V08I.logCarrier (a n))
    (hnorm : ∀ n, ‖v n‖ = 1) (hneg : ∀ n, phiForm A N (v n) < 0) :
    ∃ y ∈ V08I.logCarrier c, ‖y‖ ≤ 1 ∧ bform A N (V08I.physicalMap y) ≤ -1 := by
  obtain ⟨f, φ, hφ, ht⟩ := physical_subsequence A hA v
    (fun n => carrier_mono (haA n) (hv n)) (fun n => (hnorm n).le)
  obtain ⟨y, hy1, hyf⟩ := limit_realization (fun k => v (φ k))
    (fun k => (hnorm _).le) f ht
  refine ⟨y, ?_, hy1, ?_⟩
  · apply carrier_of_forall_gt
    intro d hd
    have hev : ∀ᶠ k in atTop, V08I.supportConstraint d (v (φ k)) = 0 := by
      filter_upwards [(hat.comp hφ.tendsto_atTop).eventually_lt_const hd] with k hk
      exact carrier_mono (le_of_lt hk) (hv (φ k))
    let M := V08I.multiplier (V08I.outsideMask d) (V08I.outsideMask_measurable d) 1
      (V08I.outsideMask_bound d)
    have h1 : Tendsto (fun k => M (V08I.physicalMap (v (φ k)))) atTop (𝓝 (M f)) :=
      (M.continuous.tendsto f).comp ht
    have h2 : Tendsto (fun k => M (V08I.physicalMap (v (φ k)))) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (hev.mono fun k hk => hk.symm)
    change M (V08I.physicalMap y) = 0
    rw [hyf]
    exact tendsto_nhds_unique h1 h2
  · rw [hyf]
    refine le_of_tendsto' (((bform_continuous A N).tendsto f).comp ht) fun k => ?_
    have h := hneg (φ k)
    unfold phiForm at h
    rw [hnorm, one_pow] at h
    change bform A N (V08I.physicalMap (v (φ k))) ≤ -1
    linarith

/- Existential initial positivity seed. -/

theorem positivity_seed : ∃ a : ℝ, 0 < a ∧ ArithmeticNonneg a := by
  by_contra hcon
  push Not at hcon
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (2 * 1))
  let a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ha0 (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have ha1 (n : ℕ) : a n ≤ 1 := by
    dsimp [a]
    apply (div_le_one (by positivity)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hat : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hbad (n : ℕ) : ¬ PhiNonneg 1 N (a n) := fun h =>
    hcon (a n) (ha0 n) ((nonneg_iff (ha1 n) N hN).2 h)
  choose v hv hnorm hneg using fun n => negative_unit (hbad n)
  obtain ⟨y, hy, _, hb⟩ := negative_limit 1 zero_le_one N 0 a ha1 hat v hv hnorm hneg
  rw [carrier_zero hy, bform_zero] at hb
  linarith

/- First crossing on the common functional. -/

theorem first_crossing (A : ℝ) (N : ℕ) (a₀ : ℝ) (ha₀ : 0 < a₀) (ha₀A : a₀ ≤ A)
    (h0 : PhiNonneg A N a₀) (hbad : ¬ PhiNonneg A N A) :
    ∃ c : ℝ, a₀ ≤ c ∧ c < A ∧ PhiNonneg A N c ∧
      (∀ a, c < a → ¬ PhiNonneg A N a) ∧
      ∃ y ∈ V08I.logCarrier c, ‖y‖ = 1 ∧ phiForm A N y = 0 := by
  let S : Set ℝ := {a | a ≤ A ∧ PhiNonneg A N a}
  have hne : S.Nonempty := ⟨a₀, ha₀A, h0⟩
  have hbdd : BddAbove S := ⟨A, fun a ha => ha.1⟩
  let c := sSup S
  have h0c : a₀ ≤ c := le_csSup hbdd ⟨ha₀A, h0⟩
  have hcA : c ≤ A := csSup_le hne fun a ha => ha.1
  have hc0 : 0 < c := lt_of_lt_of_le ha₀ h0c
  have hpos : PhiNonneg A N c := by
    apply phiNonneg_left_closed hc0
    intro b _ hb
    obtain ⟨s, hs, hbs⟩ := exists_lt_of_lt_csSup hne hb
    exact phiNonneg_mono hbs.le hs.2
  have hlt : c < A := lt_of_le_of_ne hcA fun h => by
    rw [h] at hpos
    exact hbad hpos
  have habove : ∀ a, c < a → ¬ PhiNonneg A N a := by
    intro a ha h
    rcases le_or_gt a A with haA | haA
    · exact absurd (le_csSup hbdd (show a ∈ S from ⟨haA, h⟩)) (not_le.mpr ha)
    · exact hbad (phiNonneg_mono haA.le h)
  refine ⟨c, h0c, hlt, hpos, habove, ?_⟩
  let a : ℕ → ℝ := fun n => c + (A - c) * (1 / ((n : ℝ) + 1))
  have hac (n : ℕ) : c < a n := by
    have h1 : 0 < (A - c) * (1 / ((n : ℝ) + 1)) :=
      mul_pos (sub_pos.mpr hlt) (by positivity)
    dsimp [a]
    linarith
  have haA (n : ℕ) : a n ≤ A := by
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      apply (div_le_one (by positivity)).mpr
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 := mul_le_mul_of_nonneg_left h1 (sub_pos.mpr hlt).le
    dsimp [a]
    linarith
  have hat : Tendsto a atTop (𝓝 c) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (A - c)
    rw [mul_zero] at h
    simpa [a] using h.const_add c
  choose v hv hnorm hneg using fun n => negative_unit (habove _ (hac n))
  obtain ⟨y, hy, hy1, hb⟩ := negative_limit A (le_trans hc0.le hcA) N c a haA hat v hv
    hnorm hneg
  have hy0 : 0 ≤ ‖y‖ ^ 2 + bform A N (V08I.physicalMap y) := hpos y hy
  have hn2 : ‖y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg y) hy1
  have h1 : ‖y‖ ^ 2 = 1 := le_antisymm hn2 (by linarith)
  refine ⟨y, hy, ?_, ?_⟩
  · exact (pow_eq_one_iff_of_nonneg (norm_nonneg y) two_ne_zero).mp h1
  · unfold phiForm
    linarith

/- The zero minimizer is in the radical. -/

theorem kernel_of_nonneg_form {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) (hsym : ∀ u w : E, inner ℂ (T u) w = inner ℂ u (T w))
    (hpos : ∀ u : E, 0 ≤ (inner ℂ u (T u)).re) (y : E)
    (hy : (inner ℂ y (T y)).re = 0) : T y = 0 := by
  set h := T y with hh
  have hself : (inner ℂ h h).re = ‖h‖ ^ 2 := by
    have e := inner_self_eq_norm_sq (𝕜 := ℂ) h
    exact e
  have h1 : inner ℂ y (T h) = inner ℂ h h := by rw [← hsym, ← hh]
  have hq : ∀ t : ℝ, 0 ≤ (inner ℂ h (T h)).re * (t * t) + (2 * ‖h‖ ^ 2) * t + 0 := by
    intro t
    have e : inner ℂ (y + (t : ℂ) • h) (T (y + (t : ℂ) • h)) =
        inner ℂ y h + (t : ℂ) * inner ℂ h h + (t : ℂ) * inner ℂ h h +
          ((t * t : ℝ) : ℂ) * inner ℂ h (T h) := by
      rw [map_add, map_smul, ← hh]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, h1]
      push_cast
      ring
    have h2 := hpos (y + (t : ℂ) • h)
    rw [e] at h2
    simp only [Complex.add_re, Complex.re_ofReal_mul] at h2
    rw [hy, hself] at h2
    nlinarith only [h2]
  have hd := discrim_le_zero hq
  unfold discrim at hd
  have h4 : (‖h‖ ^ 2) ^ 2 ≤ 0 := by nlinarith only [hd]
  have h5 : ‖h‖ ^ 2 = 0 := sq_eq_zero_iff.mp (le_antisymm h4 (sq_nonneg _))
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h5)

theorem compactPart_symmetric (a : ℝ) (N : ℕ) (u w : V08I.logCarrier a) :
    inner ℂ ((1 + compactPart a N : V08I.logCarrier a →L[ℂ] V08I.logCarrier a) u) w =
      inner ℂ u ((1 + compactPart a N : V08I.logCarrier a →L[ℂ] V08I.logCarrier a) w) := by
  have h : inner ℂ (compactPart a N u) w = inner ℂ u (compactPart a N w) := by
    have e := ContinuousLinearMap.adjoint_inner_right (compactPart a N) u w
    rw [compactPart_selfAdjoint] at e
    exact e.symm
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
    inner_add_left, inner_add_right, h]

theorem neutral_of_zero {c : ℝ} (N : ℕ) (hN : Real.exp (2 * c) < (N : ℝ))
    (hpos : ArithmeticNonneg c) (g : NeutralLogHilbertCarrier c)
    (hg : arithmeticForm c g = 0) :
    (1 + compactPart c N : V08I.logCarrier c →L[ℂ] V08I.logCarrier c)
      (carrierContinuousEquiv c g) = 0 := by
  apply kernel_of_nonneg_form _ (compactPart_symmetric c N)
  · intro u
    obtain ⟨k, rfl⟩ := (carrierContinuousEquiv c).surjective u
    rw [← arithmeticForm_compact c N hN k]
    exact hpos k
  · rw [← arithmeticForm_compact c N hN g]
    exact hg

/- Terminal first-critical statement. -/

theorem first_crossing_neutral_mode (hbad : ∃ a : ℝ, ¬ ArithmeticNonneg a) :
    ∃ c : ℝ, 0 < c ∧ ArithmeticNonneg c ∧
      (∀ a, c < a → ¬ ArithmeticNonneg a) ∧
      ∃ N : ℕ, Real.exp (2 * c) < (N : ℝ) ∧
        ∃ x : V08I.logCarrier c, x ≠ 0 ∧
          (1 + compactPart c N : V08I.logCarrier c →L[ℂ] V08I.logCarrier c) x = 0 := by
  obtain ⟨A, hA⟩ := hbad
  obtain ⟨a₀, ha₀, h0⟩ := positivity_seed
  have ha₀A : a₀ ≤ A := by
    by_contra h
    exact hA (arithmeticNonneg_mono (le_of_lt (not_le.mp h)) h0)
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (2 * A))
  obtain ⟨c, h0c, hcA, hpos, habove, y, hy, hy1, hyz⟩ :=
    first_crossing A N a₀ ha₀ ha₀A ((nonneg_iff ha₀A N hN).1 h0)
      (fun h => hA ((nonneg_iff le_rfl N hN).2 h))
  have hc0 : 0 < c := lt_of_lt_of_le ha₀ h0c
  have hposc : ArithmeticNonneg c := (nonneg_iff hcA.le N hN).2 hpos
  have hNc : Real.exp (2 * c) < (N : ℝ) :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) hN
  refine ⟨c, hc0, hposc, ?_, N, hNc, ?_⟩
  · intro a ha h
    rcases le_or_gt a A with haA | haA
    · exact habove a ha ((nonneg_iff haA N hN).1 h)
    · exact hA (arithmeticNonneg_mono haA.le h)
  · obtain ⟨g, hg⟩ := (carrierContinuousEquiv c).surjective ⟨y, hy⟩
    have hz : arithmeticForm c g = 0 := by
      rw [arithmeticForm_eq_phi hcA.le N hN g, hg]
      exact hyz
    refine ⟨⟨y, hy⟩, ?_, ?_⟩
    · intro h
      have h' : y = 0 := congrArg Subtype.val h
      rw [h', norm_zero] at hy1
      exact zero_ne_one hy1
    · rw [← hg]
      exact neutral_of_zero N hNc hposc g hz

/-- Conditional implication only: the neutral exclusion hypothesis is not
established here. -/
theorem nonneg_of_neutral_exclusion
    (hex : ∀ c : ℝ, 0 < c → ∀ N : ℕ, Real.exp (2 * c) < (N : ℝ) →
      ∀ x : V08I.logCarrier c,
        (1 + compactPart c N : V08I.logCarrier c →L[ℂ] V08I.logCarrier c) x = 0 → x = 0) :
    ∀ a : ℝ, ArithmeticNonneg a := by
  intro a
  by_contra h
  obtain ⟨c, hc, _, _, N, hN, x, hx, hz⟩ := first_crossing_neutral_mode ⟨a, h⟩
  exact hx (hex c hc N hN x hz)

end
end WeilDefect.MasterReturn.LogCarrierFirstCrossing

#print axioms WeilDefect.MasterReturn.LogCarrierFirstCrossing.mem_carrier_iff
#print axioms WeilDefect.MasterReturn.LogCarrierFirstCrossing.carrier_mono
#print axioms WeilDefect.MasterReturn.LogCarrierFirstCrossing.carrier_of_forall_gt
#print axioms WeilDefect.MasterReturn.LogCarrierFirstCrossing.carrier_zero
#print axioms WeilDefect.MasterReturn.LogCarrierFirstCrossing.fourier_physical
#print axioms WeilDefect.MasterReturn.LogCarrierFirstCrossing.limit_realization
#print axioms WeilDefect.MasterReturn.LogCarrierFirstCrossing.physical_subsequence
#print axioms WeilDefect.MasterReturn.LogCarrierFirstCrossing.bform_continuous
#print axioms WeilDefect.MasterReturn.LogCarrierFirstCrossing.phiForm_continuous
#print axioms WeilDefect.MasterReturn.LogCarrierFirstCrossing.bform_smul
#print axioms WeilDefect.MasterReturn.LogCarrierFirstCrossing.bform_zero
#print axioms WeilDefect.MasterReturn.LogCarrierFirstCrossing.phiForm_smul
#print axioms WeilDefect.MasterReturn.LogCarrierFirstCrossing.phiForm_zero
#print axioms WeilDefect.MasterReturn.LogCarrierFirstCrossing.moment_aperture
#print axioms WeilDefect.MasterReturn.LogCarrierFirstCrossing.arithmeticForm_eq_phi
#print axioms WeilDefect.MasterReturn.LogCarrierFirstCrossing.nonneg_iff
#print axioms WeilDefect.MasterReturn.LogCarrierFirstCrossing.phiNonneg_mono
#print axioms WeilDefect.MasterReturn.LogCarrierFirstCrossing.arithmeticNonneg_mono
#print axioms WeilDefect.MasterReturn.LogCarrierFirstCrossing.phiNonneg_left_closed
#print axioms WeilDefect.MasterReturn.LogCarrierFirstCrossing.negative_unit
#print axioms WeilDefect.MasterReturn.LogCarrierFirstCrossing.negative_limit
#print axioms WeilDefect.MasterReturn.LogCarrierFirstCrossing.positivity_seed
#print axioms WeilDefect.MasterReturn.LogCarrierFirstCrossing.first_crossing
#print axioms WeilDefect.MasterReturn.LogCarrierFirstCrossing.kernel_of_nonneg_form
#print axioms WeilDefect.MasterReturn.LogCarrierFirstCrossing.compactPart_symmetric
#print axioms WeilDefect.MasterReturn.LogCarrierFirstCrossing.neutral_of_zero
#print axioms WeilDefect.MasterReturn.LogCarrierFirstCrossing.first_crossing_neutral_mode
#print axioms WeilDefect.MasterReturn.LogCarrierFirstCrossing.nonneg_of_neutral_exclusion
