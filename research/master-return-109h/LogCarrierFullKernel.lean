import WeilDefect.MasterReturn.LogCarrierCompactFactor
import WeilDefect.MasterReturn.MellinKernelCore
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! RETURN109-H: the literal coordinates on the exact logarithmic carrier are
injective, bounded below and have closed range.
Injectivity is full-divisor injectivity (every normalized pair vanishing);
it does not exclude a nonzero vector on which the signed form vanishes.
No positivity or neutral exclusion is claimed. -/
namespace WeilDefect.MasterReturn.LogCarrierFullKernel

open Filter Set
open scoped Topology InnerProduct NNReal
open WeilDefect.MasterRecon
noncomputable section

/-- The signed receiver: its composition with the coordinates is the signed Gram. -/
def receiver {a : ℝ} (T : V08I.logCarrier a →L[ℂ] V07C.Coeff V10A.Index) :
    V07C.Coeff V10A.Index →L[ℂ] V08I.logCarrier a :=
  (V10B6c.analysisChannel true T).adjoint.comp (V10B6c.projection true) -
    (V10B6c.analysisChannel false T).adjoint.comp (V10B6c.projection false)

theorem receiver_comp {a : ℝ} (T : V08I.logCarrier a →L[ℂ] V07C.Coeff V10A.Index) :
    (receiver T).comp T = V10B6c.signedGram T := by
  unfold receiver V10B6c.signedGram
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.comp_assoc]
  rfl

/-- Vanishing of every literal coordinate at aperture a forces the vector to vanish. -/
theorem literal_kernel_zero (a : ℝ) (ha : 0 < a)
    (A : V08I.logCarrier a →L[ℂ] V07C.Coeff V10A.Index)
    (hA : V10B6d.LiteralCoordinates a A)
    (g : V08I.logCarrier a) (hg : A g = 0) : g = 0 := by
  have hab : a < a+1 := by linarith
  obtain ⟨T, K, hT, hK, _, hf⟩ :=
    LogCarrierCompactFactor.actual_compact_signed_factor (a+1) (ha.trans hab)
  refine MellinKernelCore.actual_fullKernel_zero_of_factor a (a+1) ha.le hab A T hA hT
    (receiver T) K hK ?_ g hg
  rw [receiver_comp, hf, ContinuousLinearMap.one_def]

theorem literal_injective (a : ℝ) (ha : 0 < a)
    (A : V08I.logCarrier a →L[ℂ] V07C.Coeff V10A.Index)
    (hA : V10B6d.LiteralCoordinates a A) : Function.Injective A :=
  (injective_iff_map_eq_zero A).mpr (literal_kernel_zero a ha A hA)

/-- An injective operator with a bounded receiver giving identity plus compact is
bounded below. -/
theorem bounded_below_of_compact_factor {H E : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : H →L[ℂ] E) (hT : Function.Injective T) (R : E →L[ℂ] H)
    (K : H →L[ℂ] H) (hK : IsCompactOperator K)
    (hfactor : R.comp T = ContinuousLinearMap.id ℂ H + K) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ ‖T x‖ := by
  by_contra h
  push Not at h
  have hx : ∀ n : ℕ, ∃ x : H, ‖x‖ = 1 ∧ ‖T x‖ ≤ 1/((n:ℝ)+1) := by
    intro n
    obtain ⟨x, hx⟩ := h (1/((n:ℝ)+1)) (by positivity)
    have hx0 : 0 < ‖x‖ := by
      rcases eq_or_ne x 0 with hz | hne
      · rw [hz, map_zero, norm_zero, norm_zero, mul_zero] at hx
        exact absurd hx (lt_irrefl 0)
      · exact norm_pos_iff.mpr hne
    refine ⟨((‖x‖:ℂ)⁻¹) • x, ?_, ?_⟩
    · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hx0.ne']
    · rw [map_smul, norm_smul, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_eq_div, div_le_iff₀ hx0]
      exact hx.le
  choose u hu1 hu2 using hx
  obtain ⟨C, hC, hsub⟩ :=
    (show IsCompactOperator (K : H →ₗ[ℂ] H) from hK).image_closedBall_subset_compact 1
  have hm : ∀ n, K (u n) ∈ C := fun n => hsub ⟨u n, by simp [hu1 n], rfl⟩
  obtain ⟨y, _, φ, hφ, hy⟩ := hC.tendsto_subseq hm
  have hTz : Tendsto (fun n => T (u n)) atTop (𝓝 0) :=
    squeeze_zero_norm hu2 tendsto_one_div_add_atTop_nhds_zero_nat
  have hTφ : Tendsto (fun n => T (u (φ n))) atTop (𝓝 0) := hTz.comp hφ.tendsto_atTop
  have hux : Tendsto (fun n => u (φ n)) atTop (𝓝 (-y)) := by
    have h1 := ((R.continuous.tendsto 0).comp hTφ).sub hy
    rw [map_zero, zero_sub] at h1
    refine h1.congr (fun n => ?_)
    have he := congrArg (fun A : H →L[ℂ] H => A (u (φ n))) hfactor
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.id_apply] at he
    change R (T (u (φ n))) - K (u (φ n)) = u (φ n)
    rw [he, add_sub_cancel_right]
  have hn : ‖-y‖ = 1 := by
    have h1 : (fun n => ‖u (φ n)‖) = fun _ => (1:ℝ) := funext fun n => hu1 _
    have h2 := hux.norm
    rw [h1] at h2
    exact tendsto_nhds_unique h2 tendsto_const_nhds
  have h0 : T (-y) = 0 := tendsto_nhds_unique ((T.continuous.tendsto _).comp hux) hTφ
  have hz : -y = 0 := hT (by rw [h0, map_zero])
  rw [hz, norm_zero] at hn
  exact zero_ne_one hn

theorem closed_range_of_bounded_below {H E : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : H →L[ℂ] E) (c : ℝ) (hc : 0 < c) (h : ∀ x, c * ‖x‖ ≤ ‖T x‖) :
    IsClosed (Set.range T) := by
  have ha : AntilipschitzWith (Real.toNNReal c⁻¹) T := by
    refine AddMonoidHomClass.antilipschitz_of_bound T (fun x => ?_)
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hc.le), inv_mul_eq_div, le_div_iff₀ hc,
      mul_comm]
    exact h x
  exact ha.isClosed_range T.uniformContinuous

/-- Terminal receiver for the literal coordinates at every positive aperture. -/
theorem actual_closed_range (a : ℝ) (ha : 0 < a) :
    ∃ T : V08I.logCarrier a →L[ℂ] V07C.Coeff V10A.Index,
      V10B6d.LiteralCoordinates a T ∧
      Function.Injective T ∧
      (∃ c : ℝ, 0 < c ∧ ∀ g, c * ‖g‖ ≤ ‖T g‖) ∧
      IsClosed (Set.range T) ∧
      ∃ K : V08I.logCarrier a →L[ℂ] V08I.logCarrier a,
        IsCompactOperator K ∧ K.adjoint = K ∧ V10B6c.signedGram T = 1 + K := by
  obtain ⟨T, K, hT, hK, hs, hf⟩ :=
    LogCarrierCompactFactor.actual_compact_signed_factor a ha
  have hinj := literal_injective a ha T hT
  have hfactor : (receiver T).comp T =
      ContinuousLinearMap.id ℂ (V08I.logCarrier a) + K := by
    rw [receiver_comp, hf, ContinuousLinearMap.one_def]
  obtain ⟨c, hc, hb⟩ := bounded_below_of_compact_factor T hinj (receiver T) K hK hfactor
  exact ⟨T, hT, hinj, ⟨c, hc, hb⟩, closed_range_of_bounded_below T c hc hb,
    K, hK, hs, hf⟩

end
end WeilDefect.MasterReturn.LogCarrierFullKernel

#print axioms WeilDefect.MasterReturn.LogCarrierFullKernel.receiver_comp
#print axioms WeilDefect.MasterReturn.LogCarrierFullKernel.literal_kernel_zero
#print axioms WeilDefect.MasterReturn.LogCarrierFullKernel.literal_injective
#print axioms WeilDefect.MasterReturn.LogCarrierFullKernel.bounded_below_of_compact_factor
#print axioms WeilDefect.MasterReturn.LogCarrierFullKernel.closed_range_of_bounded_below
#print axioms WeilDefect.MasterReturn.LogCarrierFullKernel.actual_closed_range
