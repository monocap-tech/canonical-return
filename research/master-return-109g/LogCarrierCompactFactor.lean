import WeilDefect.MasterReturn.LogCarrierGammaRemainderBound
import WeilDefect.MasterReturn.LogCarrierClosedDomainIdentity
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Tactic

/-! RETURN109-G2: the signed Gram operator of the literal coordinates equals
identity plus a compact self-adjoint operator in the exact receiving metric.
The compact part is the gamma remainder and the cross-pole term minus the
finite prime sum, each factored through the compact physical inclusion.
No positivity, injectivity, closed range or neutral exclusion is claimed. -/
namespace WeilDefect.MasterReturn.LogCarrierCompactFactor

open MeasureTheory InnerProductSpace
open scoped InnerProduct FourierTransform ComplexConjugate BigOperators
open WeilDefect.MasterRecon
open LogCarrierContinuous LogCarrierPrimePole LogCarrierArchContinuity
open LogCarrierClosedDomainIdentity LogCarrierGammaRemainderBound
open CarrierTranslation
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

/- Archimedean part. -/

def spectral (a : ℝ) : V08I.logCarrier a →L[ℂ] V08I.FullL2 :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (V08I.physicalInclusion a)

theorem spectral_compact (a : ℝ) (ha : 0 ≤ a) : IsCompactOperator (spectral a) :=
  (V08K.physicalInclusion_compact a ha).clm_comp
    (Lp.fourierTransformₗᵢ ℝ ℂ).toContinuousLinearEquiv.toContinuousLinearMap

def remainderC : ℝ := Classical.choose gammaRemainder_bounded

theorem remainder_le (u : ℝ) :
    ‖LogCarrierGammaMetric.gammaRemainder u‖ ≤ remainderC :=
  (Classical.choose_spec gammaRemainder_bounded).2 u

def remainderOp : V08I.FullL2 →L[ℂ] V08I.FullL2 :=
  V08I.multiplier LogCarrierGammaMetric.gammaRemainder gammaRemainder_measurable
    remainderC remainder_le

theorem remainder_ae (f : V08I.FullL2) :
    (remainderOp f : ℝ → ℂ) =ᵐ[volume]
      fun u => LogCarrierGammaMetric.gammaRemainder u * f u :=
  V08I.multiplier_ae _ _ _ _ f

theorem remainder_selfAdjoint : remainderOp.adjoint = remainderOp := by
  have hs : ∀ f g : V08I.FullL2,
      inner ℂ (remainderOp f) g = inner ℂ f (remainderOp g) := by
    intro f g
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [remainder_ae f, remainder_ae g] with u hf hg
    simp only [RCLike.inner_apply']
    rw [hf, hg, map_mul]
    unfold LogCarrierGammaMetric.gammaRemainder
    rw [Complex.conj_ofReal]
    ring
  ext f : 1
  apply ext_inner_right ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (hs f g).symm

def archK (a : ℝ) : V08I.logCarrier a →L[ℂ] V08I.logCarrier a :=
  (spectral a).adjoint ∘L remainderOp ∘L spectral a

theorem archK_compact (a : ℝ) (ha : 0 ≤ a) : IsCompactOperator (archK a) :=
  (spectral_compact a ha).clm_comp ((spectral a).adjoint ∘L remainderOp)

theorem archK_selfAdjoint (a : ℝ) : (archK a).adjoint = archK a := by
  unfold archK
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, remainder_selfAdjoint]
  ext g : 1
  rfl

theorem literalArch_split (a : ℝ) (x : V08I.logCarrier a) :
    literalArch a x = inner ℂ x x + inner ℂ x (archK a x) := by
  obtain ⟨K, _, h⟩ := LogCarrierGammaGrowth.gamma_logWeight_bound
  rw [literalArch_pairing a x K h]
  have e : inner ℂ x (archK a x) =
      inner ℂ (spectral a x) (remainderOp (spectral a x)) := by
    unfold archK
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
  rw [e, Submodule.coe_inner]
  simp only [L2.inner_def]
  rw [← integral_add (L2.integrable_inner (𝕜 := ℂ) _ _)
    (L2.integrable_inner (𝕜 := ℂ) _ _)]
  apply integral_congr_ae
  filter_upwards [
    V08I.multiplier_ae gammaRatio gammaRatio_measurable K
      (gammaRatio_bound K h) (x : V08I.FullL2),
    remainder_ae (spectral a x),
    V08I.physicalInclusion_fourier_ae a x] with u h1 h2 h3
  change gammaOperator K h (x : V08I.FullL2) u =
    gammaRatio u * (x : V08I.FullL2) u at h1
  change (spectral a x : ℝ → ℂ) u =
    V08I.inverseWeight u * (x : V08I.FullL2) u at h3
  rw [h1, h2, h3]
  simp only [RCLike.inner_apply']
  unfold gammaRatio LogCarrierGammaMetric.gammaRemainder V08I.inverseWeight
  have hw : 0 < V08I.logWeight u := V08I.logWeight_pos u
  generalize Zeta23.EF.gammaBracket (2 * Real.pi * u) = G
  generalize V08I.logWeight u = w at hw ⊢
  rw [map_mul, Complex.conj_ofReal]
  have hr : G / w = 1 + (Real.sqrt w)⁻¹ ^ 2 * (G - w) := by
    rw [inv_pow, Real.sq_sqrt hw.le, mul_sub, inv_mul_cancel₀ hw.ne',
      div_eq_inv_mul]
    ring
  rw [hr]
  push_cast
  ring

/- Cross-pole part. -/

def moment (a s : ℝ) : V08I.logCarrier a →L[ℂ] ℂ :=
  (neutralSourceWindowMomentCLM a s).comp (V08I.physicalInclusion a)

theorem moment_eq (a s : ℝ) (g : NeutralLogHilbertCarrier a) :
    moment a s (carrierContinuousEquiv a g) =
      sourceWindowMoment a s (neutralLogPhysical g.val) := by
  unfold moment
  rw [ContinuousLinearMap.comp_apply, carrierContinuousEquiv_physical,
    neutralSourceWindowMomentCLM_eq]

theorem moment_compact (a s : ℝ) (ha : 0 ≤ a) : IsCompactOperator (moment a s) :=
  (V08K.physicalInclusion_compact a ha).clm_comp (neutralSourceWindowMomentCLM a s)

def poleK (a : ℝ) : V08I.logCarrier a →L[ℂ] V08I.logCarrier a :=
  (moment a (-(1/2))).adjoint ∘L moment a (1/2) +
    (moment a (1/2)).adjoint ∘L moment a (-(1/2))

theorem poleK_compact (a : ℝ) (ha : 0 ≤ a) : IsCompactOperator (poleK a) :=
  ((moment_compact a (1/2) ha).clm_comp (moment a (-(1/2))).adjoint).add
    ((moment_compact a (-(1/2)) ha).clm_comp (moment a (1/2)).adjoint)

theorem poleK_selfAdjoint (a : ℝ) : (poleK a).adjoint = poleK a := by
  unfold poleK
  rw [map_add, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.adjoint_adjoint]
  exact add_comm _ _

theorem poleK_pairing (a : ℝ) (g : NeutralLogHilbertCarrier a) :
    poleDiagonal a g =
      inner ℂ (carrierContinuousEquiv a g)
        (poleK a (carrierContinuousEquiv a g)) := by
  unfold poleDiagonal poleK
  rw [neutralLogPoleOperator_mixed, ContinuousLinearMap.add_apply, inner_add_right,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right]
  simp only [moment_eq, RCLike.inner_apply']

/- Finite prime part. -/

def shiftCLM (s : ℝ) : V08I.FullL2 →L[ℂ] V08I.FullL2 :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ => x - s)
    (shift_preserving s)).toContinuousLinearMap

theorem shiftCLM_apply (s : ℝ) (f : V08I.FullL2) :
    shiftCLM s f = shiftPhysical s f := rfl

theorem shift_inverse (s : ℝ) (f : V08I.FullL2) :
    shiftPhysical s (shiftPhysical (-s) f) = f := by
  apply Lp.ext
  filter_upwards [shiftPhysical_ae s (shiftPhysical (-s) f),
    (shift_preserving s).quasiMeasurePreserving.ae (shiftPhysical_ae (-s) f)]
    with x h1 h2
  rw [h1]
  change (shiftPhysical (-s) f : ℝ → ℂ) (x - s) = (f : ℝ → ℂ) x
  rw [h2]
  change (f : ℝ → ℂ) (x - s - -s) = (f : ℝ → ℂ) x
  congr 1
  ring

theorem shift_swap (s : ℝ) (f : V08I.FullL2) :
    inner ℂ (shiftPhysical (-s) f) f = inner ℂ f (shiftPhysical s f) := by
  have h := (Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ => x - s)
    (shift_preserving s)).inner_map_map (shiftPhysical (-s) f) f
  change inner ℂ (shiftPhysical s (shiftPhysical (-s) f)) (shiftPhysical s f) =
    inner ℂ (shiftPhysical (-s) f) f at h
  rw [shift_inverse] at h
  exact h.symm

def primeWeight (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n / Real.sqrt n

def primeB (N : ℕ) : V08I.FullL2 →L[ℂ] V08I.FullL2 :=
  ∑ n ∈ Finset.range N, (primeWeight n : ℂ) •
    (shiftCLM (Real.log n) + (shiftCLM (Real.log n)).adjoint)

theorem primeB_selfAdjoint (N : ℕ) : (primeB N).adjoint = primeB N := by
  unfold primeB
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [map_smulₛₗ, map_add, ContinuousLinearMap.adjoint_adjoint,
    Complex.conj_ofReal, add_comm]

def primeK (a : ℝ) (N : ℕ) : V08I.logCarrier a →L[ℂ] V08I.logCarrier a :=
  (V08I.physicalInclusion a).adjoint ∘L primeB N ∘L V08I.physicalInclusion a

theorem primeK_compact (a : ℝ) (ha : 0 ≤ a) (N : ℕ) :
    IsCompactOperator (primeK a N) :=
  (V08K.physicalInclusion_compact a ha).clm_comp
    ((V08I.physicalInclusion a).adjoint ∘L primeB N)

theorem primeK_selfAdjoint (a : ℝ) (N : ℕ) : (primeK a N).adjoint = primeK a N := by
  unfold primeK
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, primeB_selfAdjoint]
  ext g : 1
  rfl

theorem primeK_pairing (a : ℝ) (N : ℕ) (g : NeutralLogHilbertCarrier a) :
    primeFinite a N g =
      inner ℂ (carrierContinuousEquiv a g)
        (primeK a N (carrierContinuousEquiv a g)) := by
  have hp : V08I.physicalInclusion a (carrierContinuousEquiv a g) = physical a g :=
    carrierContinuousEquiv_physical a g
  unfold primeK
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, hp]
  unfold primeB primeFinite
  rw [_root_.sum_apply, inner_sum]
  apply Finset.sum_congr rfl
  intro n _
  unfold neutralIV085PrimeSummand primeWeight
  rw [correlation_inner, correlation_inner, ContinuousLinearMap.smul_apply,
    inner_smul_right, ContinuousLinearMap.add_apply, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right, shiftCLM_apply, shift_swap]
  ring

/- Assembly. -/

def compactPart (a : ℝ) (N : ℕ) : V08I.logCarrier a →L[ℂ] V08I.logCarrier a :=
  archK a + poleK a - primeK a N

theorem compactPart_compact (a : ℝ) (ha : 0 ≤ a) (N : ℕ) :
    IsCompactOperator (compactPart a N) :=
  ((archK_compact a ha).add (poleK_compact a ha)).sub (primeK_compact a ha N)

theorem compactPart_selfAdjoint (a : ℝ) (N : ℕ) :
    (compactPart a N).adjoint = compactPart a N := by
  unfold compactPart
  rw [map_sub, map_add, archK_selfAdjoint, poleK_selfAdjoint, primeK_selfAdjoint]

theorem arithmeticForm_compact (a : ℝ) (N : ℕ)
    (hN : Real.exp (2*a) < (N : ℝ)) (g : NeutralLogHilbertCarrier a) :
    arithmeticForm a g =
      (inner ℂ (carrierContinuousEquiv a g)
        ((1 + compactPart a N : V08I.logCarrier a →L[ℂ] V08I.logCarrier a)
          (carrierContinuousEquiv a g))).re := by
  rw [arithmeticForm_decompose a N hN g, poleK_pairing, primeK_pairing,
    literalArch_split]
  congr 1
  unfold compactPart
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply, inner_add_right, inner_sub_right]
  ring

theorem selfAdjoint_eq_of_re {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A B : H →L[ℂ] H)
    (hA : A.adjoint = A) (hB : B.adjoint = B)
    (h : ∀ x, (inner ℂ (A x) x).re = (inner ℂ (B x) x).re) : A = B := by
  have hreal : ∀ C : H →L[ℂ] H, C.adjoint = C → ∀ x, (inner ℂ (C x) x).im = 0 := by
    intro C hC x
    have h1 : conj (inner ℂ (C x) x) = inner ℂ (C x) x := by
      rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_left, hC]
    exact Complex.conj_eq_iff_im.mp h1
  have hs : ∀ x, inner ℂ (((A - B : H →L[ℂ] H) : H →ₗ[ℂ] H) x) x = 0 := by
    intro x
    change inner ℂ ((A - B) x) x = 0
    rw [ContinuousLinearMap.sub_apply, inner_sub_left]
    apply Complex.ext
    · rw [Complex.sub_re, h x, sub_self, Complex.zero_re]
    · rw [Complex.sub_im, hreal A hA, hreal B hB, sub_self, Complex.zero_im]
  have hz := (inner_map_self_eq_zero ((A - B : H →L[ℂ] H) : H →ₗ[ℂ] H)).mp hs
  apply sub_eq_zero.mp
  exact ContinuousLinearMap.coe_injective (hz.trans ContinuousLinearMap.toLinearMap_zero.symm)

theorem actual_compact_signed_factor (a : ℝ) (ha : 0 < a) :
    ∃ T : V08I.logCarrier a →L[ℂ] V07C.Coeff V10A.Index,
      ∃ K : V08I.logCarrier a →L[ℂ] V08I.logCarrier a,
        V10B6d.LiteralCoordinates a T ∧
        IsCompactOperator K ∧
        K.adjoint = K ∧
        V10B6c.signedGram T = 1 + K := by
  obtain ⟨T, hT, he, _, _⟩ := actual_closed_domain_identity a ha
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (2*a))
  refine ⟨T, compactPart a N, hT, compactPart_compact a ha.le N,
    compactPart_selfAdjoint a N, ?_⟩
  apply selfAdjoint_eq_of_re
  · exact V10B6c.signedGram_symmetric T
  · rw [map_add, compactPart_selfAdjoint]
    congr 1
    ext g : 1
    apply ext_inner_right ℂ
    intro h
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [ContinuousLinearMap.one_apply]
  · intro x
    obtain ⟨g, rfl⟩ := (carrierContinuousEquiv a).surjective x
    have h1 := he g
    rw [arithmeticForm_compact a N hN g] at h1
    unfold signedForm at h1
    rw [← h1]
    have hs := inner_conj_symm (𝕜 := ℂ) (carrierContinuousEquiv a g)
      ((1 + compactPart a N : V08I.logCarrier a →L[ℂ] V08I.logCarrier a)
        (carrierContinuousEquiv a g))
    rw [← hs]
    exact Complex.conj_re _

end
end WeilDefect.MasterReturn.LogCarrierCompactFactor

#print axioms WeilDefect.MasterReturn.LogCarrierCompactFactor.spectral_compact
#print axioms WeilDefect.MasterReturn.LogCarrierCompactFactor.remainder_le
#print axioms WeilDefect.MasterReturn.LogCarrierCompactFactor.remainder_ae
#print axioms WeilDefect.MasterReturn.LogCarrierCompactFactor.remainder_selfAdjoint
#print axioms WeilDefect.MasterReturn.LogCarrierCompactFactor.archK_compact
#print axioms WeilDefect.MasterReturn.LogCarrierCompactFactor.archK_selfAdjoint
#print axioms WeilDefect.MasterReturn.LogCarrierCompactFactor.literalArch_split
#print axioms WeilDefect.MasterReturn.LogCarrierCompactFactor.moment_eq
#print axioms WeilDefect.MasterReturn.LogCarrierCompactFactor.moment_compact
#print axioms WeilDefect.MasterReturn.LogCarrierCompactFactor.poleK_compact
#print axioms WeilDefect.MasterReturn.LogCarrierCompactFactor.poleK_selfAdjoint
#print axioms WeilDefect.MasterReturn.LogCarrierCompactFactor.poleK_pairing
#print axioms WeilDefect.MasterReturn.LogCarrierCompactFactor.shiftCLM_apply
#print axioms WeilDefect.MasterReturn.LogCarrierCompactFactor.shift_inverse
#print axioms WeilDefect.MasterReturn.LogCarrierCompactFactor.shift_swap
#print axioms WeilDefect.MasterReturn.LogCarrierCompactFactor.primeB_selfAdjoint
#print axioms WeilDefect.MasterReturn.LogCarrierCompactFactor.primeK_compact
#print axioms WeilDefect.MasterReturn.LogCarrierCompactFactor.primeK_selfAdjoint
#print axioms WeilDefect.MasterReturn.LogCarrierCompactFactor.primeK_pairing
#print axioms WeilDefect.MasterReturn.LogCarrierCompactFactor.compactPart_compact
#print axioms WeilDefect.MasterReturn.LogCarrierCompactFactor.compactPart_selfAdjoint
#print axioms WeilDefect.MasterReturn.LogCarrierCompactFactor.arithmeticForm_compact
#print axioms WeilDefect.MasterReturn.LogCarrierCompactFactor.selfAdjoint_eq_of_re
#print axioms WeilDefect.MasterReturn.LogCarrierCompactFactor.actual_compact_signed_factor
