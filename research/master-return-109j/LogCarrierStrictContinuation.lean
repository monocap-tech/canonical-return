import WeilDefect.MasterReturn.LogCarrierFirstCrossing
import WeilDefect.MasterReturn.MellinKernelCore
import Mathlib.Tactic

/-! RETURN109-J: strict aperture monotonicity and the full-support consequence.
The arithmetic functional is invariant under translations that stay inside the
receiving aperture. A level bound at a larger aperture therefore improves by a
positive amount at every smaller aperture: otherwise compactness gives a smaller
aperture vector attaining the level, whose translates would be arbitrarily many
independent vectors in the kernel of identity plus compact.
Consequently a neutral vector at a nonnegative aperture cannot be supported,
after any translation, in a shorter interval.
No neutral exclusion, global positivity or Weil criterion is claimed. -/
namespace WeilDefect.MasterReturn.LogCarrierStrictContinuation

open MeasureTheory Filter InnerProductSpace Set
open scoped InnerProduct FourierTransform Topology ComplexConjugate BigOperators
open WeilDefect.MasterRecon
open LogCarrierContinuous LogCarrierPrimePole LogCarrierClosedDomainIdentity
open LogCarrierCompactFactor LogCarrierFirstCrossing CarrierTranslation
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

/- Translation invariance of the functional. -/

theorem shift_inner (t : ℝ) (u w : V08I.FullL2) :
    inner ℂ (shiftPhysical t u) (shiftPhysical t w) = inner ℂ u w :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ => x - t)
    (shift_preserving t)).inner_map_map u w

theorem shift_norm (t : ℝ) (u : V08I.FullL2) : ‖shiftPhysical t u‖ = ‖u‖ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ => x - t)
    (shift_preserving t)).norm_map u

theorem shift_commute (s t : ℝ) (f : V08I.FullL2) :
    shiftPhysical s (shiftPhysical t f) = shiftPhysical t (shiftPhysical s f) := by
  apply Lp.ext
  filter_upwards [shiftPhysical_ae s (shiftPhysical t f),
    (shift_preserving s).quasiMeasurePreserving.ae (shiftPhysical_ae t f),
    shiftPhysical_ae t (shiftPhysical s f),
    (shift_preserving t).quasiMeasurePreserving.ae (shiftPhysical_ae s f)]
    with x h1 h2 h3 h4
  rw [h1, h3]
  change (shiftPhysical t f : ℝ → ℂ) (x - s) = (shiftPhysical s f : ℝ → ℂ) (x - t)
  rw [h2, h4]
  change (f : ℝ → ℂ) (x - s - t) = (f : ℝ → ℂ) (x - t - s)
  rw [sub_right_comm]

theorem prime_invariant (N : ℕ) (t : ℝ) (f : V08I.FullL2) :
    inner ℂ (shiftPhysical t f) (primeB N (shiftPhysical t f)) =
      inner ℂ f (primeB N f) := by
  unfold primeB
  rw [_root_.sum_apply, _root_.sum_apply, inner_sum, inner_sum]
  apply Finset.sum_congr rfl
  intro n _
  have hc : shiftCLM (Real.log n) (shiftPhysical t f) =
      shiftPhysical t (shiftCLM (Real.log n) f) := by
    rw [shiftCLM_apply, shiftCLM_apply]
    exact shift_commute _ _ _
  have h1 : inner ℂ (shiftPhysical t f)
      (shiftCLM (Real.log n) (shiftPhysical t f)) =
      inner ℂ f (shiftCLM (Real.log n) f) := by
    rw [hc, shift_inner]
  have h2 : inner ℂ (shiftPhysical t f)
      ((shiftCLM (Real.log n)).adjoint (shiftPhysical t f)) =
      inner ℂ f ((shiftCLM (Real.log n)).adjoint f) := by
    rw [ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, hc, shift_inner]
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
    inner_smul_right, inner_smul_right, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.add_apply, inner_add_right, inner_add_right, h1, h2]

theorem arch_invariant (g g' : V08I.FullL2)
    (h : ∀ᵐ u ∂volume, ‖(g' : ℝ → ℂ) u‖ = ‖(g : ℝ → ℂ) u‖) :
    inner ℂ g' (remainderOp g') = inner ℂ g (remainderOp g) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [remainder_ae g, remainder_ae g', h] with u hg hg' hn
  have key : ∀ x r : ℂ, inner ℂ x (r * x) = r * ((Complex.normSq x : ℝ) : ℂ) := by
    intro x r
    rw [RCLike.inner_apply', Complex.normSq_eq_conj_mul_self]
    ring
  rw [hg, hg', key, key, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hn]

theorem moment_mellin (A s : ℝ) (f : V08I.FullL2)
    (hs : ∀ᵐ x ∂volume, x ∉ Set.Icc (-A) A → f x = 0) :
    neutralSourceWindowMomentCLM A s f = V07A.mellin (f : ℝ → ℂ) (s : ℂ) := by
  rw [neutralSourceWindowMomentCLM_eq]
  change (∫ x in Set.Icc (-A) A, f x * (Real.exp (s * x) : ℂ)) =
    ∫ x : ℝ, Complex.exp ((s : ℂ) * (x : ℂ)) * f x
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  by_cases h : x ∈ Set.Icc (-A) A
  · rw [Set.indicator_of_mem h, Complex.ofReal_exp, Complex.ofReal_mul, mul_comm]
  · rw [Set.indicator_of_notMem h, hx h, mul_zero]

theorem pole_invariant (t : ℝ) (m p : ℂ) :
    inner ℂ (Complex.exp (((-(1/2) : ℝ) : ℂ) * (t : ℂ)) * m)
        (Complex.exp (((1/2 : ℝ) : ℂ) * (t : ℂ)) * p) = inner ℂ m p ∧
    inner ℂ (Complex.exp (((1/2 : ℝ) : ℂ) * (t : ℂ)) * p)
        (Complex.exp (((-(1/2) : ℝ) : ℂ) * (t : ℂ)) * m) = inner ℂ p m := by
  have hα : Complex.exp (((-(1/2) : ℝ) : ℂ) * (t : ℂ)) =
      ((Real.exp (-(1/2) * t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp, Complex.ofReal_mul]
  have hβ : Complex.exp (((1/2 : ℝ) : ℂ) * (t : ℂ)) =
      ((Real.exp ((1/2) * t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp, Complex.ofReal_mul]
  have h1 : ((Real.exp (-(1/2) * t) : ℝ) : ℂ) * ((Real.exp ((1/2) * t) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add,
      show -(1/2) * t + (1/2) * t = 0 by ring, Real.exp_zero, Complex.ofReal_one]
  rw [hα, hβ]
  constructor
  · rw [RCLike.inner_apply', RCLike.inner_apply', map_mul, Complex.conj_ofReal]
    linear_combination (conj m * p) * h1
  · rw [RCLike.inner_apply', RCLike.inner_apply', map_mul, Complex.conj_ofReal]
    linear_combination (conj p * m) * h1

theorem phi_shift (a b s A : ℝ) (hab : a + |s| ≤ b) (hbA : b ≤ A) (N : ℕ)
    (g : V08I.logCarrier a) :
    phiForm A N (shiftCarrier a b s hab g : V08I.FullL2) =
      phiForm A N (g : V08I.FullL2) := by
  have haA : a ≤ A := le_trans (le_trans (le_add_of_nonneg_right (abs_nonneg s)) hab) hbA
  have hn : ‖(shiftCarrier a b s hab g : V08I.FullL2)‖ = ‖(g : V08I.FullL2)‖ :=
    shiftCarrier_norm a b s hab g
  have hp : V08I.physicalMap (shiftCarrier a b s hab g : V08I.FullL2) =
      shiftPhysical s (V08I.physicalInclusion a g) :=
    shiftCarrier_physical a b s hab g
  have hg : V08I.physicalMap (g : V08I.FullL2) = V08I.physicalInclusion a g := rfl
  set f := V08I.physicalInclusion a g with hf
  have hfs : ∀ᵐ x ∂volume, x ∉ Set.Icc (-A) A → f x = 0 := by
    filter_upwards [V08I.physicalInclusion_support a g] with x hx hout
    exact hx fun h => hout (Set.Icc_subset_Icc (neg_le_neg haA) haA h)
  have hts : ∀ᵐ x ∂volume, x ∉ Set.Icc (-A) A → shiftPhysical s f x = 0 := by
    filter_upwards [shiftPhysical_support a b s hab g] with x hx hout
    exact hx fun h => hout (Set.Icc_subset_Icc (neg_le_neg hbA) hbA h)
  have harch : inner ℂ ((Lp.fourierTransformₗᵢ ℝ ℂ) (shiftPhysical s f))
        (remainderOp ((Lp.fourierTransformₗᵢ ℝ ℂ) (shiftPhysical s f))) =
      inner ℂ ((Lp.fourierTransformₗᵢ ℝ ℂ) f)
        (remainderOp ((Lp.fourierTransformₗᵢ ℝ ℂ) f)) :=
    arch_invariant _ _ (shiftPhysical_fourier_norm_ae a b s hab g)
  have hm : ∀ r : ℝ, neutralSourceWindowMomentCLM A r (shiftPhysical s f) =
      Complex.exp ((r : ℂ) * (s : ℂ)) * neutralSourceWindowMomentCLM A r f := by
    intro r
    rw [moment_mellin A r _ hts, moment_mellin A r _ hfs, shiftPhysical_mellin]
  unfold phiForm bform
  rw [hn, hp, hg, harch, hm, hm, prime_invariant,
    (pole_invariant s _ _).1, (pole_invariant s _ _).2]

/- The level operator and its quadratic form. -/

def levelOp (b : ℝ) (N : ℕ) (l : ℝ) : V08I.logCarrier b →L[ℂ] V08I.logCarrier b :=
  ContinuousLinearMap.id ℂ (V08I.logCarrier b) +
    (compactPart b N - (l : ℂ) •
      ((V08I.physicalInclusion b).adjoint ∘L V08I.physicalInclusion b))

theorem level_compact (b : ℝ) (hb : 0 ≤ b) (N : ℕ) (l : ℝ) :
    IsCompactOperator (compactPart b N - (l : ℂ) •
      ((V08I.physicalInclusion b).adjoint ∘L V08I.physicalInclusion b)) :=
  (compactPart_compact b hb N).sub
    (((V08K.physicalInclusion_compact b hb).clm_comp
      (V08I.physicalInclusion b).adjoint).smul (l : ℂ))

theorem level_apply (b : ℝ) (N : ℕ) (l : ℝ) (x : V08I.logCarrier b) :
    levelOp b N l x =
      (1 + compactPart b N : V08I.logCarrier b →L[ℂ] V08I.logCarrier b) x -
        (l : ℂ) • (V08I.physicalInclusion b).adjoint (V08I.physicalInclusion b x) := by
  unfold levelOp
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.one_apply]
  abel

theorem level_symmetric (b : ℝ) (N : ℕ) (l : ℝ) (u w : V08I.logCarrier b) :
    inner ℂ (levelOp b N l u) w = inner ℂ u (levelOp b N l w) := by
  have s1 : ∀ x y : V08I.logCarrier b,
      inner ℂ ((l : ℂ) • x) y = (l : ℂ) * inner ℂ x y := fun x y => by
    have h := inner_smul_left (𝕜 := ℂ) x y (l : ℂ)
    rw [Complex.conj_ofReal] at h
    exact h
  have s2 : ∀ x y : V08I.logCarrier b,
      inner ℂ x ((l : ℂ) • y) = (l : ℂ) * inner ℂ x y := fun x y =>
    inner_smul_right (𝕜 := ℂ) x y (l : ℂ)
  rw [level_apply, level_apply, inner_sub_left, inner_sub_right,
    compactPart_symmetric, s1, s2,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]

theorem level_quadratic (b A : ℝ) (hbA : b ≤ A) (N : ℕ)
    (hN : Real.exp (2 * A) < (N : ℝ)) (l : ℝ) (x : V08I.logCarrier b) :
    (inner ℂ x (levelOp b N l x)).re =
      phiForm A N (x : V08I.FullL2) - l * ‖V08I.physicalMap (x : V08I.FullL2)‖ ^ 2 := by
  have hNb : Real.exp (2 * b) < (N : ℝ) :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) hN
  have h1 : (inner ℂ x ((1 + compactPart b N :
        V08I.logCarrier b →L[ℂ] V08I.logCarrier b) x)).re =
      phiForm A N (x : V08I.FullL2) := by
    obtain ⟨g, rfl⟩ := (carrierContinuousEquiv b).surjective x
    rw [← arithmeticForm_compact b N hNb g]
    exact arithmeticForm_eq_phi hbA N hN g
  have h2 : (inner ℂ x ((V08I.physicalInclusion b).adjoint
        (V08I.physicalInclusion b x))).re =
      ‖V08I.physicalMap (x : V08I.FullL2)‖ ^ 2 := by
    rw [ContinuousLinearMap.adjoint_inner_right]
    have h := inner_self_eq_norm_sq (𝕜 := ℂ) (V08I.physicalInclusion b x)
    exact h
  have s2 : ∀ x y : V08I.logCarrier b,
      inner ℂ x ((l : ℂ) • y) = (l : ℂ) * inner ℂ x y := fun x y =>
    inner_smul_right (𝕜 := ℂ) x y (l : ℂ)
  rw [level_apply, inner_sub_right, s2, Complex.sub_re,
    Complex.re_ofReal_mul, h1, h2]

/-- A smaller aperture vector at or below a level of the larger aperture vanishes. -/
theorem strict_at_level (a b A : ℝ) (ha : 0 ≤ a) (hab : a < b) (hbA : b ≤ A) (N : ℕ)
    (hN : Real.exp (2 * A) < (N : ℝ)) (l : ℝ)
    (hlev : ∀ v ∈ V08I.logCarrier b,
      l * ‖V08I.physicalMap v‖ ^ 2 ≤ phiForm A N v)
    (y : V08I.logCarrier a)
    (hy : phiForm A N (y : V08I.FullL2) ≤
      l * ‖V08I.physicalMap (y : V08I.FullL2)‖ ^ 2) : y = 0 := by
  have hb : 0 ≤ b := ha.trans hab.le
  have hfin : FiniteDimensional ℂ (levelOp b N l).toLinearMap.ker := by
    refine KernelCompleteness.fullKernel_finite_of_compactSigned (levelOp b N l)
      (ContinuousLinearMap.id ℂ (V08I.logCarrier b)) _ (level_compact b hb N l) ?_
    rw [ContinuousLinearMap.id_comp]
    rfl
  have hmem : ∀ (s : ℝ) (hs : a + |s| ≤ b),
      shiftCarrier a b s hs y ∈ (levelOp b N l).toLinearMap.ker := by
    intro s hs
    change levelOp b N l (shiftCarrier a b s hs y) = 0
    apply kernel_of_nonneg_form (levelOp b N l) (level_symmetric b N l)
    · intro u
      rw [level_quadratic b A hbA N hN l u]
      exact sub_nonneg.mpr (hlev _ u.property)
    · have hq := level_quadratic b A hbA N hN l (shiftCarrier a b s hs y)
      have hmass : ‖V08I.physicalMap (shiftCarrier a b s hs y : V08I.FullL2)‖ =
          ‖V08I.physicalMap (y : V08I.FullL2)‖ := by
        have hp : V08I.physicalMap (shiftCarrier a b s hs y : V08I.FullL2) =
            shiftPhysical s (V08I.physicalInclusion a y) :=
          shiftCarrier_physical a b s hs y
        exact (congrArg norm hp).trans (shift_norm _ _)
      have h0 := hlev _ (shiftCarrier a b s hs y).property
      rw [phi_shift a b s A hs hbA N y] at hq h0
      rw [hmass] at hq h0
      rw [hq]
      linarith
  refine KernelCompleteness.zero_of_arbitrarily_large_kernel_banks (levelOp b N l)
    hfin y (fun hnz n => ?_)
  obtain ⟨z, r, hr, hF⟩ := MellinKernelCore.nonzero_mellin_neighborhood a ha y hnz
  obtain ⟨d, e, _, _, hs, hz, hinj⟩ := MellinKernelCore.finite_meshes a b hab z r hr n
  let w : Fin n → ℂ := fun j => z + ((j.val : ℝ) * e : ℝ)
  let v : Fin n → (levelOp b N l).toLinearMap.ker := fun i =>
    ⟨shiftCarrier a b ((i.val : ℝ) * d) (hs i) y, hmem _ (hs i)⟩
  refine ⟨v, KernelCompleteness.independent_of_vandermonde_observations v
    (fun j => (MellinKernelCore.observation b hb (w j)).comp
      (levelOp b N l).toLinearMap.ker.subtype)
    (fun j => Complex.exp (w j * (d : ℂ)))
    (fun j => V07A.mellin (V08I.physicalInclusion a y : ℝ → ℂ) (w j))
    hinj (fun j => hF _ (hz j)) ?_⟩
  intro j i
  change V07A.mellin (V08I.physicalInclusion b
    (shiftCarrier a b ((i.val : ℝ) * d) (hs i) y) : ℝ → ℂ) (w j) = _
  rw [shiftCarrier_mellin]
  have h : w j * (((i.val : ℝ) * d : ℝ) : ℂ) = (i.val : ℂ) * (w j * (d : ℂ)) := by
    push_cast
    ring
  rw [h, Complex.exp_nat_mul, mul_comm]

/- Compact attainment. -/

theorem physical_injective : Function.Injective V08I.physicalMap := by
  intro u v h
  have h1 : V08I.unweight u = V08I.unweight v := by
    rw [← fourier_physical, ← fourier_physical, h]
  apply Lp.ext
  have hu := V08I.multiplier_ae V08I.inverseWeight V08I.inverseWeight_measurable _
    V08I.inverseWeight_bound u
  have hv := V08I.multiplier_ae V08I.inverseWeight V08I.inverseWeight_measurable _
    V08I.inverseWeight_bound v
  change (V08I.unweight u : ℝ → ℂ) =ᵐ[volume] _ at hu
  change (V08I.unweight v : ℝ → ℂ) =ᵐ[volume] _ at hv
  rw [h1] at hu
  filter_upwards [hu, hv] with x h2 h3
  have h4 : V08I.inverseWeight x ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (inv_pos.mpr (Real.sqrt_pos.2 (V08I.logWeight_pos x))).ne'
  exact mul_left_cancel₀ h4 (h2.symm.trans h3)

theorem bform_bound (A : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : V08I.FullL2, |bform A N f| ≤ C * ‖f‖ ^ 2 := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp
    ((bform_continuous A N).continuousAt (x := 0)) 1 one_pos
  refine ⟨4 / δ ^ 2, by positivity, fun f => ?_⟩
  by_cases hf : f = 0
  · rw [hf, bform_zero, abs_zero, norm_zero]
    simp
  have hn : 0 < ‖f‖ := norm_pos_iff.mpr hf
  set c : ℝ := δ / (2 * ‖f‖) with hc
  have hc0 : 0 < c := by positivity
  have hd : dist ((c : ℂ) • f) 0 < δ := by
    rw [dist_zero_right, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
    have : c * ‖f‖ = δ / 2 := by
      rw [hc, div_mul_eq_mul_div, mul_div_mul_right δ 2 hn.ne']
    rw [this]
    linarith
  have h1 := h hd
  rw [bform_zero, dist_zero_right, bform_smul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (pow_pos hc0 2)] at h1
  have h2 : 4 / δ ^ 2 * ‖f‖ ^ 2 = 1 / c ^ 2 := by
    rw [hc, div_pow, one_div_div, mul_pow]
    ring
  rw [h2, le_div_iff₀ (pow_pos hc0 2), mul_comm]
  exact h1.le

theorem realization_of_bound (u : ℕ → V08I.FullL2) (B : ℝ) (hB : 0 < B)
    (hu : ∀ᶠ k in atTop, ‖u k‖ ^ 2 ≤ B) (f : V08I.FullL2)
    (hf : Tendsto (fun k => V08I.physicalMap (u k)) atTop (𝓝 f)) :
    ∃ y : V08I.FullL2, ‖y‖ ^ 2 ≤ B ∧ V08I.physicalMap y = f := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp hu
  set r : ℝ := Real.sqrt B with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hB
  have hr2 : r ^ 2 = B := Real.sq_sqrt hB.le
  let w : ℕ → V08I.FullL2 := fun k => ((r⁻¹ : ℝ) : ℂ) • u (k + K)
  have hw : ∀ k, ‖w k‖ ≤ 1 := by
    intro k
    have h1 : ‖u (k + K)‖ ≤ r := by
      have h2 := hK (k + K) (Nat.le_add_left K k)
      rw [← hr2] at h2
      exact le_of_pow_le_pow_left₀ two_ne_zero hr0.le h2
    dsimp only [w]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0),
      inv_mul_eq_div, div_le_one hr0]
    exact h1
  have hwf : Tendsto (fun k => V08I.physicalMap (w k)) atTop
      (𝓝 (((r⁻¹ : ℝ) : ℂ) • f)) := by
    have h := (hf.comp (tendsto_add_atTop_nat K)).const_smul ((r⁻¹ : ℝ) : ℂ)
    refine h.congr fun k => ?_
    exact (map_smul V08I.physicalMap _ _).symm
  obtain ⟨y, hy, hyf⟩ := limit_realization w hw _ hwf
  refine ⟨(r : ℂ) • y, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, mul_pow, hr2]
    exact mul_le_of_le_one_right hB.le (pow_le_one₀ (norm_nonneg y) hy)
  · rw [map_smul, hyf, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr0.ne',
      Complex.ofReal_one, one_smul]

theorem closed_support {c : ℝ} (u : ℕ → V08I.FullL2) (y : V08I.FullL2)
    (hu : ∀ k, u k ∈ V08I.logCarrier c)
    (h : Tendsto (fun k => V08I.physicalMap (u k)) atTop (𝓝 (V08I.physicalMap y))) :
    y ∈ V08I.logCarrier c := by
  let M := V08I.multiplier (V08I.outsideMask c) (V08I.outsideMask_measurable c) 1
    (V08I.outsideMask_bound c)
  have h1 : Tendsto (fun k => M (V08I.physicalMap (u k))) atTop
      (𝓝 (M (V08I.physicalMap y))) := (M.continuous.tendsto _).comp h
  have h2 : Tendsto (fun k => M (V08I.physicalMap (u k))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun k => ?_
    have h3 : V08I.supportConstraint c (u k) = 0 := hu k
    exact h3.symm
  change M (V08I.physicalMap y) = 0
  exact tendsto_nhds_unique h1 h2

/-- Strict aperture monotonicity: a level bound improves at smaller apertures. -/
theorem strict_gap (a b A : ℝ) (ha : 0 ≤ a) (hab : a < b) (hbA : b ≤ A) (N : ℕ)
    (hN : Real.exp (2 * A) < (N : ℝ)) (l : ℝ)
    (hlev : ∀ v ∈ V08I.logCarrier b,
      l * ‖V08I.physicalMap v‖ ^ 2 ≤ phiForm A N v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ V08I.logCarrier a,
      (l + δ) * ‖V08I.physicalMap v‖ ^ 2 ≤ phiForm A N v := by
  by_contra hcon
  push Not at hcon
  have haA : a ≤ A := hab.le.trans hbA
  have hA : 0 ≤ A := ha.trans haA
  have hx : ∀ n : ℕ, ∃ u : V08I.FullL2, u ∈ V08I.logCarrier a ∧
      ‖V08I.physicalMap u‖ = 1 ∧ phiForm A N u < l + 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨x, hxm, hlt⟩ := hcon (1 / ((n : ℝ) + 1)) (by positivity)
    have hj : V08I.physicalMap x ≠ 0 := by
      intro h0
      unfold phiForm at hlt
      rw [h0, bform_zero, norm_zero] at hlt
      nlinarith [sq_nonneg ‖x‖]
    have hn : 0 < ‖V08I.physicalMap x‖ := norm_pos_iff.mpr hj
    set c : ℝ := ‖V08I.physicalMap x‖⁻¹ with hc
    have hc0 : 0 < c := inv_pos.mpr hn
    have hcn : c * ‖V08I.physicalMap x‖ = 1 := inv_mul_cancel₀ hn.ne'
    refine ⟨(c : ℂ) • x, Submodule.smul_mem _ _ hxm, ?_, ?_⟩
    · rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0, hcn]
    · rw [phiForm_smul]
      have h := mul_lt_mul_of_pos_left hlt (pow_pos hc0 2)
      have e : c ^ 2 * ((l + 1 / ((n : ℝ) + 1)) * ‖V08I.physicalMap x‖ ^ 2) =
          (l + 1 / ((n : ℝ) + 1)) * (c * ‖V08I.physicalMap x‖) ^ 2 := by ring
      rw [e, hcn, one_pow, mul_one] at h
      exact h
  choose u hum hu1 hulv using hx
  obtain ⟨C, hC, hCb⟩ := bform_bound A N
  set R : ℝ := Real.sqrt (|l| + 1 + C) with hR
  have hR0 : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hR2 : R ^ 2 = |l| + 1 + C := Real.sq_sqrt (by positivity)
  have hδ1 (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hnorm (n : ℕ) : ‖u n‖ ≤ R := by
    apply le_of_pow_le_pow_left₀ two_ne_zero hR0.le
    have h1 := hulv n
    unfold phiForm at h1
    have h2 := hCb (V08I.physicalMap (u n))
    rw [hu1 n, one_pow, mul_one] at h2
    have h3 := neg_le_of_abs_le h2
    rw [hR2]
    linarith [le_abs_self l, hδ1 n]
  have hsm : ∀ n, ((R⁻¹ : ℝ) : ℂ) • u n ∈ V08I.logCarrier A := fun n =>
    Submodule.smul_mem _ _ (carrier_mono haA (hum n))
  have hsn : ∀ n, ‖((R⁻¹ : ℝ) : ℂ) • u n‖ ≤ 1 := by
    intro n
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR0),
      inv_mul_eq_div, div_le_one hR0]
    exact hnorm n
  obtain ⟨f0, φ, hφ, ht⟩ := physical_subsequence A hA _ hsm hsn
  set f : V08I.FullL2 := (R : ℂ) • f0 with hfdef
  have htf : Tendsto (fun k => V08I.physicalMap (u (φ k))) atTop (𝓝 f) := by
    have h := ht.const_smul (R : ℂ)
    refine h.congr fun k => ?_
    rw [map_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hR0.ne',
      Complex.ofReal_one, one_smul]
  have hf1 : ‖f‖ = 1 := by
    have h1 : (fun k => ‖V08I.physicalMap (u (φ k))‖) = fun _ => (1 : ℝ) :=
      funext fun k => hu1 _
    have h2 := htf.norm
    rw [h1] at h2
    exact tendsto_nhds_unique h2 tendsto_const_nhds
  set M : ℝ := l - bform A N f with hM
  have hlim : Tendsto (fun k => l + 1 / ((φ k : ℝ) + 1) -
      bform A N (V08I.physicalMap (u (φ k)))) atTop (𝓝 M) := by
    have h1 : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    have h2 := (h1.const_add l).sub (((bform_continuous A N).tendsto f).comp htf)
    rw [add_zero] at h2
    exact h2
  have hsq (k : ℕ) : ‖u (φ k)‖ ^ 2 ≤ l + 1 / ((φ k : ℝ) + 1) -
      bform A N (V08I.physicalMap (u (φ k))) := by
    have h1 := hulv (φ k)
    unfold phiForm at h1
    linarith
  have hM0 : 0 ≤ M :=
    ge_of_tendsto' hlim fun k => le_trans (sq_nonneg _) (hsq k)
  have hreal : ∀ ε : ℝ, 0 < ε →
      ∃ y : V08I.FullL2, ‖y‖ ^ 2 ≤ M + ε ∧ V08I.physicalMap y = f := by
    intro ε hε
    refine realization_of_bound (fun k => u (φ k)) (M + ε) (by linarith) ?_ f htf
    filter_upwards [hlim.eventually_le_const (show M < M + ε by linarith)] with k hk
    exact (hsq k).trans hk
  obtain ⟨y, _, hyf⟩ := hreal 1 one_pos
  have hyM : ‖y‖ ^ 2 ≤ M := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨y', hy', hyf'⟩ := hreal ε hε
    have h : y' = y := physical_injective (hyf'.trans hyf.symm)
    rwa [h] at hy'
  have hya : y ∈ V08I.logCarrier a :=
    closed_support (fun k => u (φ k)) y (fun k => hum _) (by rw [hyf]; exact htf)
  have hyphi : phiForm A N y ≤ l * ‖V08I.physicalMap y‖ ^ 2 := by
    unfold phiForm
    rw [hyf, hf1, one_pow, mul_one]
    linarith
  have h0 := strict_at_level a b A ha hab hbA N hN l hlev ⟨y, hya⟩ hyphi
  have hy0 : y = 0 := congrArg Subtype.val h0
  rw [hy0, map_zero] at hyf
  rw [← hyf, norm_zero] at hf1
  exact zero_ne_one hf1

/- Arithmetic consequences. -/

theorem arithmetic_gap_below {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : ArithmeticNonneg b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : NeutralLogHilbertCarrier a,
      δ * ‖neutralLogPhysical g.val‖ ^ 2 ≤ arithmeticForm a g := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (2 * b))
  have hlev : ∀ v ∈ V08I.logCarrier b,
      0 * ‖V08I.physicalMap v‖ ^ 2 ≤ phiForm b N v := by
    intro v hv
    rw [zero_mul]
    exact (nonneg_iff le_rfl N hN).1 hb v hv
  obtain ⟨δ, hδ, h⟩ := strict_gap a b b ha hab le_rfl N hN 0 hlev
  refine ⟨δ, hδ, fun g => ?_⟩
  have h1 := h _ (carrierContinuousEquiv a g).property
  have hp : V08I.physicalMap (carrierContinuousEquiv a g : V08I.FullL2) =
      neutralLogPhysical g.val := carrierContinuousEquiv_physical a g
  rw [zero_add, hp] at h1
  rw [arithmeticForm_eq_phi hab.le N hN g]
  exact h1

theorem neutral_full_support {c : ℝ} (hc : ArithmeticNonneg c)
    (g : NeutralLogHilbertCarrier c) (hg : arithmeticForm c g = 0)
    (a s : ℝ) (ha : 0 ≤ a) (hac : a < c)
    (hsupp : ∀ᵐ x ∂volume, x ∉ Set.Icc (s - a) (s + a) →
      neutralLogPhysical g.val x = 0) :
    carrierContinuousEquiv c g = 0 := by
  set y := carrierContinuousEquiv c g with hy
  set A : ℝ := c + |s| with hAdef
  have hcA : c ≤ A := le_add_of_nonneg_right (abs_nonneg s)
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (2 * A))
  have hs : c + |-s| ≤ A := by simp [hAdef, abs_neg]
  set τ := shiftCarrier c A (-s) hs y with hτ
  have hp : V08I.physicalInclusion c y = neutralLogPhysical g.val :=
    carrierContinuousEquiv_physical c g
  have hτa : (τ : V08I.FullL2) ∈ V08I.logCarrier a := by
    rw [mem_carrier_iff]
    have hτp : V08I.physicalMap (τ : V08I.FullL2) =
        shiftPhysical (-s) (neutralLogPhysical g.val) := by
      rw [← hp]
      exact shiftCarrier_physical c A (-s) hs y
    rw [hτp]
    filter_upwards [shiftPhysical_ae (-s) (neutralLogPhysical g.val),
      (shift_preserving (-s)).quasiMeasurePreserving.ae hsupp] with x h1 h2 hout
    rw [h1]
    change (neutralLogPhysical g.val : ℝ → ℂ) (x - -s) = 0
    apply h2
    intro hin
    apply hout
    exact ⟨by linarith [hin.1], by linarith [hin.2]⟩
  have hlev : ∀ v ∈ V08I.logCarrier c,
      0 * ‖V08I.physicalMap v‖ ^ 2 ≤ phiForm A N v := by
    intro v hv
    rw [zero_mul]
    exact (nonneg_iff hcA N hN).1 hc v hv
  have hphi : phiForm A N (τ : V08I.FullL2) = 0 := by
    rw [hτ, phi_shift c A (-s) A hs le_rfl N y, hy,
      ← arithmeticForm_eq_phi hcA N hN g]
    exact hg
  have h0 := strict_at_level a c A ha hac hcA N hN 0 hlev ⟨(τ : V08I.FullL2), hτa⟩
    (by
      change phiForm A N (τ : V08I.FullL2) ≤ 0 * _
      rw [hphi, zero_mul])
  have hτ0 : τ = 0 := by
    apply Subtype.ext
    have h3 := congrArg Subtype.val h0
    exact h3
  have hn : ‖τ‖ = ‖y‖ := shiftCarrier_norm c A (-s) hs y
  rw [hτ0, norm_zero] at hn
  exact norm_eq_zero.mp hn.symm

/- Terminal first-critical statement with strictness and full support. -/

theorem first_crossing_full_support (hbad : ∃ a : ℝ, ¬ ArithmeticNonneg a) :
    ∃ c : ℝ, 0 < c ∧ ArithmeticNonneg c ∧
      (∀ a, c < a → ¬ ArithmeticNonneg a) ∧
      (∀ a, 0 ≤ a → a < c → ∃ δ : ℝ, 0 < δ ∧ ∀ g : NeutralLogHilbertCarrier a,
        δ * ‖neutralLogPhysical g.val‖ ^ 2 ≤ arithmeticForm a g) ∧
      ∃ g : NeutralLogHilbertCarrier c, carrierContinuousEquiv c g ≠ 0 ∧
        arithmeticForm c g = 0 ∧
        (∃ N : ℕ, Real.exp (2 * c) < (N : ℝ) ∧
          (1 + compactPart c N : V08I.logCarrier c →L[ℂ] V08I.logCarrier c)
            (carrierContinuousEquiv c g) = 0) ∧
        ∀ a s : ℝ, 0 ≤ a → a < c →
          ¬ ∀ᵐ x ∂volume, x ∉ Set.Icc (s - a) (s + a) →
            neutralLogPhysical g.val x = 0 := by
  obtain ⟨c, hc, hpos, habove, N, hN, x, hx, hz⟩ := first_crossing_neutral_mode hbad
  obtain ⟨g, rfl⟩ := (carrierContinuousEquiv c).surjective x
  have hg : arithmeticForm c g = 0 := by
    rw [arithmeticForm_compact c N hN g, hz, inner_zero_right, Complex.zero_re]
  refine ⟨c, hc, hpos, habove, fun a ha hac => arithmetic_gap_below ha hac hpos,
    g, hx, hg, ⟨N, hN, hz⟩, fun a s ha hac hsupp => ?_⟩
  exact hx (neutral_full_support hpos g hg a s ha hac hsupp)

end
end WeilDefect.MasterReturn.LogCarrierStrictContinuation

#print axioms WeilDefect.MasterReturn.LogCarrierStrictContinuation.shift_inner
#print axioms WeilDefect.MasterReturn.LogCarrierStrictContinuation.shift_norm
#print axioms WeilDefect.MasterReturn.LogCarrierStrictContinuation.shift_commute
#print axioms WeilDefect.MasterReturn.LogCarrierStrictContinuation.prime_invariant
#print axioms WeilDefect.MasterReturn.LogCarrierStrictContinuation.arch_invariant
#print axioms WeilDefect.MasterReturn.LogCarrierStrictContinuation.moment_mellin
#print axioms WeilDefect.MasterReturn.LogCarrierStrictContinuation.pole_invariant
#print axioms WeilDefect.MasterReturn.LogCarrierStrictContinuation.phi_shift
#print axioms WeilDefect.MasterReturn.LogCarrierStrictContinuation.level_compact
#print axioms WeilDefect.MasterReturn.LogCarrierStrictContinuation.level_apply
#print axioms WeilDefect.MasterReturn.LogCarrierStrictContinuation.level_symmetric
#print axioms WeilDefect.MasterReturn.LogCarrierStrictContinuation.level_quadratic
#print axioms WeilDefect.MasterReturn.LogCarrierStrictContinuation.strict_at_level
#print axioms WeilDefect.MasterReturn.LogCarrierStrictContinuation.physical_injective
#print axioms WeilDefect.MasterReturn.LogCarrierStrictContinuation.bform_bound
#print axioms WeilDefect.MasterReturn.LogCarrierStrictContinuation.realization_of_bound
#print axioms WeilDefect.MasterReturn.LogCarrierStrictContinuation.closed_support
#print axioms WeilDefect.MasterReturn.LogCarrierStrictContinuation.strict_gap
#print axioms WeilDefect.MasterReturn.LogCarrierStrictContinuation.arithmetic_gap_below
#print axioms WeilDefect.MasterReturn.LogCarrierStrictContinuation.neutral_full_support
#print axioms WeilDefect.MasterReturn.LogCarrierStrictContinuation.first_crossing_full_support
