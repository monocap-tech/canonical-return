import WeilDefect.MasterReturn.LogCarrierStrictContinuation
import WeilDefect.MasterReturn.LogCarrierFullKernel
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Tactic

/-! RETURN109-K: finite-dimensional signed radical, contraction on the positive
range, essential gap, and exact characterization of the remaining neutral
obstruction.
The signed radical is the kernel of the signed Gram operator. It is not the
kernel of the full sample coordinates, which is zero (109-H). No exclusion of a
nonzero signed neutral vector, no derivative or translation rigidity, no global
positivity and no statement about zeros is claimed. -/
namespace WeilDefect.MasterReturn.LogCarrierSignedRadical

open Filter Set
open scoped Topology InnerProduct ComplexConjugate
open WeilDefect.MasterRecon
open LogCarrierContinuous LogCarrierPrimePole LogCarrierClosedDomainIdentity
open LogCarrierCompactFactor LogCarrierFirstCrossing LogCarrierFullKernel
noncomputable section
set_option maxHeartbeats 3000000

/- Identity plus compact: finiteness and gap off the kernel. -/

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem radical_finite (K : H →L[ℂ] H) (hK : IsCompactOperator K) :
    FiniteDimensional ℂ (1 + K : H →L[ℂ] H).toLinearMap.ker := by
  refine KernelCompleteness.fullKernel_finite_of_compactSigned (1 + K)
    (ContinuousLinearMap.id ℂ H) K hK ?_
  rw [ContinuousLinearMap.id_comp]
  rfl

theorem norm_sq_le_form (A : H →L[ℂ] H)
    (hsym : ∀ u w : H, inner ℂ (A u) w = inner ℂ u (A w))
    (hpos : ∀ u : H, 0 ≤ (inner ℂ u (A u)).re) (u : H) :
    ‖A u‖ ^ 2 ≤ (‖A‖ + 1) * (inner ℂ u (A u)).re := by
  have hM : 0 ≤ ‖A‖ := norm_nonneg A
  set t : ℝ := (‖A‖ + 1)⁻¹ with ht
  have ht0 : 0 < t := by rw [ht]; positivity
  have h1 : inner ℂ u (A (A u)) = inner ℂ (A u) (A u) := (hsym u (A u)).symm
  have e : inner ℂ (u - (t : ℂ) • A u) (A (u - (t : ℂ) • A u)) =
      inner ℂ u (A u) - (t : ℂ) * inner ℂ (A u) (A u) -
        (t : ℂ) * inner ℂ (A u) (A u) +
        ((t * t : ℝ) : ℂ) * inner ℂ (A u) (A (A u)) := by
    rw [map_sub, map_smul]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, h1]
    push_cast
    ring
  have hp := hpos (u - (t : ℂ) • A u)
  rw [e] at hp
  simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul] at hp
  have hself : (inner ℂ (A u) (A u)).re = ‖A u‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (A u)
  rw [hself] at hp
  have hr : (inner ℂ (A u) (A (A u))).re ≤ ‖A‖ * ‖A u‖ ^ 2 := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    have h := mul_le_mul_of_nonneg_left (A.le_opNorm (A u)) (norm_nonneg (A u))
    exact h.trans (le_of_eq (by ring))
  have htM : t * ‖A‖ ≤ 1 := by
    rw [ht, inv_mul_le_iff₀ (by positivity)]
    linarith
  have h3 : t * t * (inner ℂ (A u) (A (A u))).re ≤ t * ‖A u‖ ^ 2 := by
    calc t * t * (inner ℂ (A u) (A (A u))).re
        ≤ t * t * (‖A‖ * ‖A u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hr (mul_self_nonneg t)
      _ = (t * ‖A‖) * (t * ‖A u‖ ^ 2) := by ring
      _ ≤ 1 * (t * ‖A u‖ ^ 2) :=
          mul_le_mul_of_nonneg_right htM (mul_nonneg ht0.le (sq_nonneg _))
      _ = t * ‖A u‖ ^ 2 := one_mul _
  have h4 : t * ‖A u‖ ^ 2 ≤ (inner ℂ u (A u)).re := by linarith
  rwa [ht, inv_mul_le_iff₀ (by positivity)] at h4

theorem real_smul_form (A : H →L[ℂ] H) (c : ℝ) (x : H) :
    (inner ℂ ((c : ℂ) • x) (A ((c : ℂ) • x))).re = c * c * (inner ℂ x (A x)).re := by
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  ring

theorem re_inner_swap (u v : H) : (inner ℂ u v).re = (inner ℂ v u).re := by
  rw [← inner_conj_symm u v]
  exact Complex.conj_re _

theorem essential_gap (K : H →L[ℂ] H) (hK : IsCompactOperator K)
    (hsym : ∀ u w : H, inner ℂ ((1 + K : H →L[ℂ] H) u) w =
      inner ℂ u ((1 + K : H →L[ℂ] H) w))
    (hpos : ∀ u : H, 0 ≤ (inner ℂ u ((1 + K : H →L[ℂ] H) u)).re) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ ((1 + K : H →L[ℂ] H).toLinearMap.ker)ᗮ,
      δ * ‖x‖ ^ 2 ≤ (inner ℂ x ((1 + K : H →L[ℂ] H) x)).re := by
  set A : H →L[ℂ] H := 1 + K with hA
  set S : Submodule ℂ H := A.toLinearMap.ker with hS
  by_contra h
  push Not at h
  have hx : ∀ n : ℕ, ∃ u : H, u ∈ Sᗮ ∧ ‖u‖ = 1 ∧
      (inner ℂ u (A u)).re ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨x, hxS, hx⟩ := h (1 / ((n : ℝ) + 1)) (by positivity)
    have hx0 : 0 < ‖x‖ := by
      rcases eq_or_ne x 0 with hz | hne
      · rw [hz, map_zero, inner_zero_left, norm_zero] at hx
        simp at hx
      · exact norm_pos_iff.mpr hne
    refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, Sᗮ.smul_mem _ hxS, ?_, ?_⟩
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hx0), inv_mul_cancel₀ hx0.ne']
    · rw [real_smul_form]
      have h2 := mul_le_mul_of_nonneg_left hx.le
        (mul_nonneg (inv_nonneg.mpr hx0.le) (inv_nonneg.mpr hx0.le))
      have e : ‖x‖⁻¹ * ‖x‖⁻¹ * (1 / ((n : ℝ) + 1) * ‖x‖ ^ 2) =
          (‖x‖⁻¹ * ‖x‖) ^ 2 * (1 / ((n : ℝ) + 1)) := by ring
      refine h2.trans (le_of_eq ?_)
      rw [e, inv_mul_cancel₀ hx0.ne', one_pow, one_mul]
  choose u huS hu1 huq using hx
  have hAu : Tendsto (fun n => A (u n)) atTop (𝓝 0) := by
    have hb : ∀ n, ‖A (u n)‖ ≤ Real.sqrt ((‖A‖ + 1) * (1 / ((n : ℝ) + 1))) := by
      intro n
      apply Real.le_sqrt_of_sq_le
      exact (norm_sq_le_form A hsym hpos (u n)).trans
        (mul_le_mul_of_nonneg_left (huq n) (by positivity))
    have ht : Tendsto (fun n : ℕ => Real.sqrt ((‖A‖ + 1) * (1 / ((n : ℝ) + 1))))
        atTop (𝓝 0) := by
      have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (‖A‖ + 1)).sqrt
      rwa [mul_zero, Real.sqrt_zero] at h0
    exact squeeze_zero_norm hb ht
  obtain ⟨C, hC, hsub⟩ :=
    (show IsCompactOperator (K : H →ₗ[ℂ] H) from hK).image_closedBall_subset_compact 1
  have hm : ∀ n, K (u n) ∈ C := fun n => hsub ⟨u n, by simp [hu1 n], rfl⟩
  obtain ⟨y, _, φ, hφ, hy⟩ := hC.tendsto_subseq hm
  have hAφ : Tendsto (fun n => A (u (φ n))) atTop (𝓝 0) := hAu.comp hφ.tendsto_atTop
  have hux : Tendsto (fun n => u (φ n)) atTop (𝓝 (-y)) := by
    have h1 := hAφ.sub hy
    rw [zero_sub] at h1
    refine h1.congr (fun n => ?_)
    have he : A (u (φ n)) = u (φ n) + K (u (φ n)) := by rw [hA]; rfl
    change A (u (φ n)) - K (u (φ n)) = u (φ n)
    rw [he, add_sub_cancel_right]
  have hn : ‖-y‖ = 1 := by
    have h1 : (fun n => ‖u (φ n)‖) = fun _ => (1 : ℝ) := funext fun n => hu1 _
    have h2 := hux.norm
    rw [h1] at h2
    exact tendsto_nhds_unique h2 tendsto_const_nhds
  have hperp : -y ∈ Sᗮ :=
    (Submodule.isClosed_orthogonal S).mem_of_tendsto hux
      (Eventually.of_forall fun n => huS (φ n))
  have h0 : A (-y) = 0 := tendsto_nhds_unique ((A.continuous.tendsto _).comp hux) hAφ
  have hmem : -y ∈ S := by
    rw [hS, LinearMap.mem_ker]
    exact h0
  have hz : -y = 0 :=
    inner_self_eq_zero.mp ((Submodule.mem_orthogonal S (-y)).1 hperp (-y) hmem)
  rw [hz, norm_zero] at hn
  exact zero_ne_one hn

end Abstract

/- A signed pair of coordinate maps whose form is identity plus compact. -/

section SignedPair

variable {H F₁ F₂ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
variable (P : H →L[ℂ] F₁) (N : H →L[ℂ] F₂) (K : H →L[ℂ] H)

theorem negative_le_positive
    (hform : ∀ x : H, (inner ℂ x ((1 + K : H →L[ℂ] H) x)).re = ‖P x‖ ^ 2 - ‖N x‖ ^ 2)
    (hpos : ∀ x : H, 0 ≤ (inner ℂ x ((1 + K : H →L[ℂ] H) x)).re) (x : H) :
    ‖N x‖ ≤ ‖P x‖ := by
  have h := hpos x
  rw [hform] at h
  exact le_of_sq_le_sq (by linarith) (norm_nonneg _)

theorem positive_lower (c : ℝ) (hc : 0 < c)
    (hlow : ∀ x : H, c ^ 2 * ‖x‖ ^ 2 ≤ ‖P x‖ ^ 2 + ‖N x‖ ^ 2)
    (hle : ∀ x : H, ‖N x‖ ≤ ‖P x‖) (x : H) : c / 2 * ‖x‖ ≤ ‖P x‖ := by
  have h1 := hlow x
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (hle x) 2
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, div_pow]
  have h3 : 0 ≤ c ^ 2 * ‖x‖ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  nlinarith only [h1, h2, h3]

theorem range_contraction (c : ℝ) (hc : 0 < c)
    (hlow : ∀ x : H, c * ‖x‖ ≤ ‖P x‖) (hle : ∀ x : H, ‖N x‖ ≤ ‖P x‖) :
    ∃ C : LinearMap.range (P : H →ₗ[ℂ] F₁) →L[ℂ] F₂, ‖C‖ ≤ 1 ∧
      ∀ x : H, C ⟨P x, LinearMap.mem_range_self (P : H →ₗ[ℂ] F₁) x⟩ = N x := by
  have hinj : Function.Injective (P : H →ₗ[ℂ] F₁) := by
    refine (injective_iff_map_eq_zero _).mpr (fun x hx => ?_)
    have h := hlow x
    rw [show P x = 0 from hx, norm_zero] at h
    have h0 : ‖x‖ ≤ 0 := by
      by_contra hn
      exact absurd h (not_le.mpr (mul_pos hc (not_le.mp hn)))
    exact norm_le_zero_iff.mp h0
  let e := LinearEquiv.ofInjective (P : H →ₗ[ℂ] F₁) hinj
  have hbound : ∀ u : LinearMap.range (P : H →ₗ[ℂ] F₁),
      ‖((N : H →ₗ[ℂ] F₂).comp (e.symm : _ →ₗ[ℂ] H)) u‖ ≤ 1 * ‖u‖ := by
    intro u
    have hu : P (e.symm u) = (u : F₁) := congrArg Subtype.val (e.apply_symm_apply u)
    change ‖N (e.symm u)‖ ≤ 1 * ‖(u : F₁)‖
    rw [one_mul, ← hu]
    exact hle _
  refine ⟨LinearMap.mkContinuous _ 1 hbound,
    LinearMap.mkContinuous_norm_le _ zero_le_one _, fun x => ?_⟩
  have hs : e.symm ⟨P x, LinearMap.mem_range_self (P : H →ₗ[ℂ] F₁) x⟩ = x :=
    e.symm_apply_eq.mpr (Subtype.ext rfl)
  change N (e.symm ⟨P x, _⟩) = N x
  rw [hs]

theorem radical_iff_unit_singular
    (hsym : ∀ u w : H, inner ℂ ((1 + K : H →L[ℂ] H) u) w =
      inner ℂ u ((1 + K : H →L[ℂ] H) w))
    (hform : ∀ x : H, (inner ℂ x ((1 + K : H →L[ℂ] H) x)).re = ‖P x‖ ^ 2 - ‖N x‖ ^ 2)
    (hpos : ∀ x : H, 0 ≤ (inner ℂ x ((1 + K : H →L[ℂ] H) x)).re) (x : H) :
    (1 + K : H →L[ℂ] H) x = 0 ↔ ‖N x‖ = ‖P x‖ := by
  constructor
  · intro h
    have h1 := hform x
    rw [h, inner_zero_right, Complex.zero_re] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  · intro h
    refine kernel_of_nonneg_form _ hsym hpos x ?_
    rw [hform, h, sub_self]

theorem strict_off_radical (hK : IsCompactOperator K)
    (hsym : ∀ u w : H, inner ℂ ((1 + K : H →L[ℂ] H) u) w =
      inner ℂ u ((1 + K : H →L[ℂ] H) w))
    (hform : ∀ x : H, (inner ℂ x ((1 + K : H →L[ℂ] H) x)).re = ‖P x‖ ^ 2 - ‖N x‖ ^ 2)
    (hpos : ∀ x : H, 0 ≤ (inner ℂ x ((1 + K : H →L[ℂ] H) x)).re) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ x ∈ ((1 + K : H →L[ℂ] H).toLinearMap.ker)ᗮ, ‖N x‖ ^ 2 ≤ q * ‖P x‖ ^ 2 := by
  obtain ⟨δ, hδ, hgap⟩ := essential_gap K hK hsym hpos
  set M : ℝ := ‖P‖ ^ 2 + δ + 1 with hM
  have hM0 : 0 < M := by rw [hM]; positivity
  have hδM : δ / M ≤ 1 := by
    rw [div_le_one hM0, hM]
    nlinarith [sq_nonneg ‖P‖]
  have hδM0 : 0 < δ / M := div_pos hδ hM0
  refine ⟨1 - δ / M, by linarith, by linarith, fun x hx => ?_⟩
  have h1 := hgap x hx
  rw [hform] at h1
  have h2 : ‖P x‖ ^ 2 ≤ M * ‖x‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (P.le_opNorm x) 2
    rw [mul_pow] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    rw [hM]
    linarith
  have h3 : δ / M * ‖P x‖ ^ 2 ≤ δ * ‖x‖ ^ 2 := by
    refine (mul_le_mul_of_nonneg_left h2 hδM0.le).trans (le_of_eq ?_)
    rw [← mul_assoc, div_mul_cancel₀ δ hM0.ne']
  have e : (1 - δ / M) * ‖P x‖ ^ 2 = ‖P x‖ ^ 2 - δ / M * ‖P x‖ ^ 2 := by ring
  rw [e]
  linarith

theorem trivial_radical_iff_strict (hK : IsCompactOperator K)
    (hsym : ∀ u w : H, inner ℂ ((1 + K : H →L[ℂ] H) u) w =
      inner ℂ u ((1 + K : H →L[ℂ] H) w))
    (hform : ∀ x : H, (inner ℂ x ((1 + K : H →L[ℂ] H) x)).re = ‖P x‖ ^ 2 - ‖N x‖ ^ 2)
    (hpos : ∀ x : H, 0 ≤ (inner ℂ x ((1 + K : H →L[ℂ] H) x)).re)
    (c : ℝ) (hc : 0 < c) (hlow : ∀ x : H, c * ‖x‖ ≤ ‖P x‖) :
    (∀ x : H, (1 + K : H →L[ℂ] H) x = 0 → x = 0) ↔
      ∃ q : ℝ, q < 1 ∧ ∀ x : H, ‖N x‖ ^ 2 ≤ q * ‖P x‖ ^ 2 := by
  constructor
  · intro h
    obtain ⟨q, _, hq, hs⟩ := strict_off_radical P N K hK hsym hform hpos
    refine ⟨q, hq, fun x => hs x ?_⟩
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [h u hu, inner_zero_left]
  · rintro ⟨q, hq, hs⟩ x hx
    have h1 := (radical_iff_unit_singular P N K hsym hform hpos x).mp hx
    have h2 := hs x
    rw [h1] at h2
    have h3 : ‖P x‖ ^ 2 = 0 := by
      refine le_antisymm ?_ (sq_nonneg _)
      by_contra hn
      have := mul_lt_mul_of_pos_right hq (not_le.mp hn)
      linarith
    have h4 : ‖P x‖ = 0 := sq_eq_zero_iff.mp h3
    have h5 := hlow x
    rw [h4] at h5
    have h0 : ‖x‖ ≤ 0 := by
      by_contra hn
      exact absurd h5 (not_le.mpr (mul_pos hc (not_le.mp hn)))
    exact norm_le_zero_iff.mp h0

theorem trivial_radical_iff_gap (hK : IsCompactOperator K)
    (hsym : ∀ u w : H, inner ℂ ((1 + K : H →L[ℂ] H) u) w =
      inner ℂ u ((1 + K : H →L[ℂ] H) w))
    (hpos : ∀ x : H, 0 ≤ (inner ℂ x ((1 + K : H →L[ℂ] H) x)).re) :
    (∀ x : H, (1 + K : H →L[ℂ] H) x = 0 → x = 0) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ x : H,
        δ * ‖x‖ ^ 2 ≤ (inner ℂ x ((1 + K : H →L[ℂ] H) x)).re := by
  constructor
  · intro h
    obtain ⟨δ, hδ, hgap⟩ := essential_gap K hK hsym hpos
    refine ⟨δ, hδ, fun x => hgap x ?_⟩
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [h u hu, inner_zero_left]
  · rintro ⟨δ, hδ, hgap⟩ x hx
    have h1 := hgap x
    rw [hx, inner_zero_right, Complex.zero_re] at h1
    have h2 : ‖x‖ ^ 2 = 0 := by
      refine le_antisymm ?_ (sq_nonneg _)
      by_contra hn
      exact absurd h1 (not_le.mpr (mul_pos hδ (not_le.mp hn)))
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)

end SignedPair

/- The actual signed operator at a positive aperture. -/

theorem actual_signed_gram (a : ℝ) (ha : 0 < a) :
    ∃ T : V08I.logCarrier a →L[ℂ] V07C.Coeff V10A.Index,
      V10B6d.LiteralCoordinates a T ∧
      (∀ g : NeutralLogHilbertCarrier a, arithmeticForm a g = signedForm a T g) ∧
      ∀ N : ℕ, Real.exp (2 * a) < (N : ℝ) →
        V10B6c.signedGram T = 1 + compactPart a N := by
  obtain ⟨T, hT, he, _, _⟩ := actual_closed_domain_identity a ha
  refine ⟨T, hT, he, fun N hN => ?_⟩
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
    exact h1.symm.trans (re_inner_swap _ _)

theorem radical_iff_pairing {a : ℝ}
    (T : V08I.logCarrier a →L[ℂ] V07C.Coeff V10A.Index) (x : V08I.logCarrier a) :
    V10B6c.signedGram T x = 0 ↔
      ∀ y : V08I.logCarrier a,
        inner ℂ (V10B6c.analysisChannel true T x) (V10B6c.analysisChannel true T y) -
          inner ℂ (V10B6c.analysisChannel false T x)
            (V10B6c.analysisChannel false T y) = 0 := by
  constructor
  · intro h y
    rw [← V10B6c.signedGram_pairing, h, inner_zero_left]
  · intro h
    have h1 := h (V10B6c.signedGram T x)
    rw [← V10B6c.signedGram_pairing] at h1
    exact inner_self_eq_zero.mp h1

theorem radical_not_sample_kernel (a : ℝ) (ha : 0 < a)
    (T : V08I.logCarrier a →L[ℂ] V07C.Coeff V10A.Index)
    (hT : V10B6d.LiteralCoordinates a T) (x : V08I.logCarrier a) (hx : x ≠ 0) :
    T x ≠ 0 :=
  fun h => hx (literal_kernel_zero a ha T hT x h)

theorem actual_signed_obstruction (a : ℝ) (ha : 0 < a) (hnn : ArithmeticNonneg a) :
    ∃ T : V08I.logCarrier a →L[ℂ] V07C.Coeff V10A.Index,
      V10B6d.LiteralCoordinates a T ∧
      FiniteDimensional ℂ (V10B6c.signedGram T).toLinearMap.ker ∧
      IsClosed (Set.range (V10B6c.analysisChannel true T)) ∧
      (∃ C : LinearMap.range ((V10B6c.analysisChannel true T) :
            V08I.logCarrier a →ₗ[ℂ] V09E.PositiveCoeff V10A.Index) →L[ℂ]
            V09E.PositiveCoeff V10A.Index, ‖C‖ ≤ 1 ∧
          ∀ x : V08I.logCarrier a,
            C ⟨V10B6c.analysisChannel true T x, LinearMap.mem_range_self
              ((V10B6c.analysisChannel true T) :
                V08I.logCarrier a →ₗ[ℂ] V09E.PositiveCoeff V10A.Index) x⟩ =
              V10B6c.analysisChannel false T x) ∧
      (∀ x : V08I.logCarrier a, V10B6c.signedGram T x = 0 ↔
        ‖V10B6c.analysisChannel false T x‖ = ‖V10B6c.analysisChannel true T x‖) ∧
      (∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
        ∀ x ∈ ((V10B6c.signedGram T).toLinearMap.ker)ᗮ,
          ‖V10B6c.analysisChannel false T x‖ ^ 2 ≤
            q * ‖V10B6c.analysisChannel true T x‖ ^ 2) ∧
      ((∀ x : V08I.logCarrier a, V10B6c.signedGram T x = 0 → x = 0) ↔
        ∃ q : ℝ, q < 1 ∧ ∀ x : V08I.logCarrier a,
          ‖V10B6c.analysisChannel false T x‖ ^ 2 ≤
            q * ‖V10B6c.analysisChannel true T x‖ ^ 2) ∧
      ((∀ x : V08I.logCarrier a, V10B6c.signedGram T x = 0 → x = 0) ↔
        ∃ δ : ℝ, 0 < δ ∧ ∀ g : NeutralLogHilbertCarrier a,
          δ * ‖carrierContinuousEquiv a g‖ ^ 2 ≤ arithmeticForm a g) := by
  obtain ⟨T, hT, _, hgram⟩ := actual_signed_gram a ha
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (2 * a))
  have hG := hgram N hN
  have hK := compactPart_compact a ha.le N
  have hsym := compactPart_symmetric a N
  have hform : ∀ x : V08I.logCarrier a,
      (inner ℂ x ((1 + compactPart a N : V08I.logCarrier a →L[ℂ] V08I.logCarrier a) x)).re =
        ‖V10B6c.analysisChannel true T x‖ ^ 2 -
          ‖V10B6c.analysisChannel false T x‖ ^ 2 := by
    intro x
    rw [← V10B6c.signedGram_diagonal, hG]
    exact re_inner_swap _ _
  have hpos : ∀ x : V08I.logCarrier a,
      0 ≤ (inner ℂ x
        ((1 + compactPart a N : V08I.logCarrier a →L[ℂ] V08I.logCarrier a) x)).re := by
    intro x
    obtain ⟨g, rfl⟩ := (carrierContinuousEquiv a).surjective x
    rw [← arithmeticForm_compact a N hN g]
    exact hnn g
  obtain ⟨c, hc, hlowT⟩ := bounded_below_of_compact_factor T
    (literal_injective a ha T hT) (receiver T) (compactPart a N) hK
    (by rw [receiver_comp, hG, ContinuousLinearMap.one_def])
  have hlow : ∀ x : V08I.logCarrier a, c ^ 2 * ‖x‖ ^ 2 ≤
      ‖V10B6c.analysisChannel true T x‖ ^ 2 +
        ‖V10B6c.analysisChannel false T x‖ ^ 2 := by
    intro x
    have h := pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg _)) (hlowT x) 2
    rw [mul_pow] at h
    exact h.trans (le_of_eq (V10B6c.channel_energy_split (T x)).symm)
  have hle := negative_le_positive _ _ _ hform hpos
  have hP := positive_lower (V10B6c.analysisChannel true T)
    (V10B6c.analysisChannel false T) c hc hlow hle
  have hc2 : 0 < c / 2 := by linarith
  refine ⟨T, hT, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hG]
    exact radical_finite _ hK
  · exact closed_range_of_bounded_below _ (c / 2) hc2 hP
  · exact range_contraction _ _ (c / 2) hc2 hP hle
  · intro x
    rw [hG]
    exact radical_iff_unit_singular _ _ _ hsym hform hpos x
  · rw [hG]
    exact strict_off_radical _ _ _ hK hsym hform hpos
  · rw [hG]
    exact trivial_radical_iff_strict _ _ _ hK hsym hform hpos (c / 2) hc2 hP
  · rw [hG]
    refine (trivial_radical_iff_gap _ hK hsym hpos).trans ?_
    constructor
    · rintro ⟨δ, hδ, h⟩
      refine ⟨δ, hδ, fun g => ?_⟩
      rw [arithmeticForm_compact a N hN g]
      exact h _
    · rintro ⟨δ, hδ, h⟩
      refine ⟨δ, hδ, fun x => ?_⟩
      obtain ⟨g, rfl⟩ := (carrierContinuousEquiv a).surjective x
      rw [← arithmeticForm_compact a N hN g]
      exact h g

theorem first_crossing_obstruction (hbad : ∃ a : ℝ, ¬ ArithmeticNonneg a) :
    ∃ c : ℝ, 0 < c ∧ ArithmeticNonneg c ∧
      (∀ a, c < a → ¬ ArithmeticNonneg a) ∧
      ∃ T : V08I.logCarrier c →L[ℂ] V07C.Coeff V10A.Index,
        V10B6d.LiteralCoordinates c T ∧
        FiniteDimensional ℂ (V10B6c.signedGram T).toLinearMap.ker ∧
        (∃ x : V08I.logCarrier c, x ≠ 0 ∧ V10B6c.signedGram T x = 0 ∧
          T x ≠ 0 ∧
          ‖V10B6c.analysisChannel false T x‖ = ‖V10B6c.analysisChannel true T x‖) ∧
        ¬ ∃ q : ℝ, q < 1 ∧ ∀ x : V08I.logCarrier c,
          ‖V10B6c.analysisChannel false T x‖ ^ 2 ≤
            q * ‖V10B6c.analysisChannel true T x‖ ^ 2 := by
  obtain ⟨c, hc, hnn, habove, N, hN, x, hx, hz⟩ := first_crossing_neutral_mode hbad
  obtain ⟨T, hT, hfin, _, _, hunit, _, hiff, _⟩ := actual_signed_obstruction c hc hnn
  obtain ⟨T', hT', _, hgram⟩ := actual_signed_gram c hc
  have hTT : T' = T := by
    refine ContinuousLinearMap.ext (fun g => ?_)
    apply lp.ext
    funext i
    rw [hT' g i, hT g i]
  have hG : V10B6c.signedGram T = 1 + compactPart c N := hTT ▸ hgram N hN
  have hx0 : V10B6c.signedGram T x = 0 := by
    rw [hG]
    exact hz
  refine ⟨c, hc, hnn, habove, T, hT, hfin,
    ⟨x, hx, hx0, radical_not_sample_kernel c hc T hT x hx, (hunit x).mp hx0⟩, ?_⟩
  intro h
  exact hx (hiff.mpr h x hx0)

end
end WeilDefect.MasterReturn.LogCarrierSignedRadical

#print axioms WeilDefect.MasterReturn.LogCarrierSignedRadical.radical_finite
#print axioms WeilDefect.MasterReturn.LogCarrierSignedRadical.norm_sq_le_form
#print axioms WeilDefect.MasterReturn.LogCarrierSignedRadical.real_smul_form
#print axioms WeilDefect.MasterReturn.LogCarrierSignedRadical.re_inner_swap
#print axioms WeilDefect.MasterReturn.LogCarrierSignedRadical.essential_gap
#print axioms WeilDefect.MasterReturn.LogCarrierSignedRadical.negative_le_positive
#print axioms WeilDefect.MasterReturn.LogCarrierSignedRadical.positive_lower
#print axioms WeilDefect.MasterReturn.LogCarrierSignedRadical.range_contraction
#print axioms WeilDefect.MasterReturn.LogCarrierSignedRadical.radical_iff_unit_singular
#print axioms WeilDefect.MasterReturn.LogCarrierSignedRadical.strict_off_radical
#print axioms WeilDefect.MasterReturn.LogCarrierSignedRadical.trivial_radical_iff_strict
#print axioms WeilDefect.MasterReturn.LogCarrierSignedRadical.trivial_radical_iff_gap
#print axioms WeilDefect.MasterReturn.LogCarrierSignedRadical.actual_signed_gram
#print axioms WeilDefect.MasterReturn.LogCarrierSignedRadical.radical_iff_pairing
#print axioms WeilDefect.MasterReturn.LogCarrierSignedRadical.radical_not_sample_kernel
#print axioms WeilDefect.MasterReturn.LogCarrierSignedRadical.actual_signed_obstruction
#print axioms WeilDefect.MasterReturn.LogCarrierSignedRadical.first_crossing_obstruction
