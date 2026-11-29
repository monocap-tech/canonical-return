import WeilDefect.MasterReturn.LogCarrierSignedRadical
import WeilDefect.MasterRecon.V10B6h
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic

/-! RETURN109-L: conditional terminal implication.
If the signed operator has no neutral vector at any positive aperture, then the
original arithmetic form is nonnegative at every aperture and the Riemann
hypothesis holds. The three statements are also shown equivalent, so the
hypothesis is exactly as strong as the Riemann hypothesis. Nothing here proves
neutral exclusion, global positivity or the Riemann hypothesis. -/
namespace WeilDefect.MasterReturn.LogCarrierTerminalImplication

open MeasureTheory Filter Set
open scoped Topology InnerProduct ComplexConjugate FourierTransform SchwartzMap
  ContDiff ENNReal BigOperators
open WeilDefect.MasterRecon
open LogCarrierContinuous LogCarrierPrimePole LogCarrierClosedDomainIdentity
open LogCarrierCompactFactor LogCarrierFirstCrossing LogCarrierStrictContinuation
open LogCarrierSignedRadical CarrierTranslation
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

/- A bounded exponential series has no coefficient in the open right half plane. -/

theorem exponential_series_coefficient {ι : Type*} (z c : ι → ℂ)
    (hc : Summable fun k => ‖c k‖) (hre : ∀ k, |(z k).re| ≤ 1/2)
    (hfin : ∀ R : ℝ, {k | |(z k).im| ≤ R}.Finite) (M : ℝ)
    (hM : ∀ s : ℝ, 0 ≤ s → ‖∑' k, c k * Complex.exp (z k * (s:ℂ))‖ ≤ M)
    (k0 : ι) (huniq : ∀ k, z k = z k0 → k = k0) (hpos : 0 < (z k0).re) :
    c k0 = 0 := by
  have hcount : Countable ι := by
    rw [← Set.countable_univ_iff]
    have h : (Set.univ : Set ι) = ⋃ n : ℕ, {k | |(z k).im| ≤ n} := by
      ext k
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_setOf_eq, true_iff]
      exact exists_nat_ge _
    rw [h]
    exact Set.countable_iUnion fun n => (hfin n).countable
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 le_rfl)
  set φ : ℝ → ℂ := fun s => ∑' k, c k * Complex.exp (z k * (s:ℂ)) with hφ
  have hnexp : ∀ (w : ℂ) (s : ℝ), ‖Complex.exp (w * (s:ℂ))‖ = Real.exp (w.re * s) := by
    intro w s
    rw [Complex.norm_exp, Complex.re_mul_ofReal]
  have hbound : ∀ (k : ι) (s : ℝ), 0 ≤ s →
      ‖c k * Complex.exp ((z k - 1/2) * (s:ℂ))‖ ≤ ‖c k‖ := by
    intro k s hs
    rw [norm_mul, hnexp]
    refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)
    have h1 : (z k - 1/2).re ≤ 0 := by
      have h2 := (le_abs_self _).trans (hre k)
      have e : (z k - 1/2).re = (z k).re - 1/2 := by
        rw [Complex.sub_re]
        norm_num
      rw [e]
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg h1 hs
  have hφc : ContinuousOn φ (Set.Ici 0) := by
    have hψ : ContinuousOn
        (fun s : ℝ => ∑' k, c k * Complex.exp ((z k - 1/2) * (s:ℂ))) (Set.Ici 0) :=
      continuousOn_tsum (fun k => (by fun_prop : Continuous fun s : ℝ =>
        c k * Complex.exp ((z k - 1/2) * (s:ℂ))).continuousOn) hc
        (fun k s hs => hbound k s hs)
    have he : φ = fun s : ℝ => Complex.exp ((1/2) * (s:ℂ)) *
        ∑' k, c k * Complex.exp ((z k - 1/2) * (s:ℂ)) := by
      funext s
      change (∑' k, c k * Complex.exp (z k * (s:ℂ))) = _
      rw [← tsum_mul_left]
      refine tsum_congr fun k => ?_
      have h : Complex.exp (z k * (s:ℂ)) =
          Complex.exp ((1/2) * (s:ℂ)) * Complex.exp ((z k - 1/2) * (s:ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      rw [h]
      ring
    rw [he]
    exact (by fun_prop : Continuous fun s : ℝ =>
      Complex.exp ((1/2) * (s:ℂ))).continuousOn.mul hψ
  have hφm : AEStronglyMeasurable φ (volume.restrict (Set.Ioi 0)) :=
    (hφc.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  set F : ℂ → ℝ → ℂ := fun l s => Complex.exp ((-l) * (s:ℂ)) * φ s with hF
  have hFm : ∀ l : ℂ, AEStronglyMeasurable (F l) (volume.restrict (Set.Ioi 0)) := by
    intro l
    exact ((by fun_prop : Continuous fun s : ℝ =>
      Complex.exp ((-l) * (s:ℂ))).aestronglyMeasurable).mul hφm
  have hFb : ∀ (l : ℂ) (b s : ℝ), 0 < s → b ≤ l.re →
      ‖F l s‖ ≤ M * Real.exp (-b * s) := by
    intro l b s hs hb
    change ‖Complex.exp ((-l) * (s:ℂ)) * φ s‖ ≤ _
    rw [norm_mul, hnexp, mul_comm M]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hM s hs.le) (norm_nonneg _)
      (Real.exp_pos _).le
    rw [Complex.neg_re]
    exact mul_le_mul_of_nonneg_right (neg_le_neg hb) hs.le
  have hFi : ∀ l : ℂ, 0 < l.re → Integrable (F l) (volume.restrict (Set.Ioi 0)) := by
    intro l hl
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hl).const_mul M) (hFm l) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact hFb l _ s hs le_rfl
  set L : ℂ → ℂ := fun l => ∫ s in Set.Ioi (0:ℝ), F l s with hL
  have hLd : ∀ l0 : ℂ, 0 < l0.re → DifferentiableAt ℂ L l0 := by
    intro l0 hl0
    set σ : ℝ := l0.re with hσ
    have hσ0 : 0 < σ := hl0
    set F' : ℂ → ℝ → ℂ := fun l s => (-(s:ℂ)) * F l s with hF'
    have hball : ∀ l ∈ Metric.ball l0 (σ/2), σ/2 ≤ l.re := by
      intro l hl
      rw [Metric.mem_ball, dist_eq_norm] at hl
      have h := (Complex.abs_re_le_norm (l - l0)).trans hl.le
      rw [Complex.sub_re] at h
      have := (abs_le.mp h).1
      linarith
    have hdom : Integrable (fun s : ℝ => (4/σ) * M * Real.exp (-(σ/4) * s))
        (volume.restrict (Set.Ioi 0)) :=
      (exp_neg_integrableOn_Ioi 0 (by positivity)).const_mul _
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
      (μ := volume.restrict (Set.Ioi (0:ℝ))) (F := F) (F' := F') (x₀ := l0)
      (bound := fun s : ℝ => (4/σ) * M * Real.exp (-(σ/4) * s))
      (s := Metric.ball l0 (σ/2))
      (Metric.ball_mem_nhds _ (by positivity))
      (Eventually.of_forall hFm) (hFi l0 hl0)
      ((by fun_prop : Continuous fun s : ℝ => -(s:ℂ)).aestronglyMeasurable.mul (hFm l0))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        intro l hl
        have hs0 : (0:ℝ) < s := hs
        change ‖(-(s:ℂ)) * F l s‖ ≤ _
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs0.le]
        have h1 : s ≤ (4/σ) * Real.exp ((σ/4) * s) := by
          have h2 : (σ/4) * s ≤ Real.exp ((σ/4) * s) := by
            linarith [Real.add_one_le_exp ((σ/4) * s)]
          have h3 := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 4/σ by positivity)
          have e : (4/σ) * ((σ/4) * s) = s := by
            have hσ1 : σ ≠ 0 := hσ0.ne'
            field_simp
          rwa [e] at h3
        refine (mul_le_mul h1 (hFb l _ s hs0 (hball l hl)) (norm_nonneg _)
          (by positivity)).trans (le_of_eq ?_)
        have e : Real.exp ((σ/4) * s) * Real.exp (-(σ/2) * s) =
            Real.exp (-(σ/4) * s) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [← e]
        ring)
      hdom
      (by
        refine Eventually.of_forall fun s l _ => ?_
        have h1 : HasDerivAt (fun l : ℂ => Complex.exp ((-l) * (s:ℂ)))
            (Complex.exp ((-l) * (s:ℂ)) * (-1 * (s:ℂ))) l :=
          (((hasDerivAt_id l).neg).mul_const (s:ℂ)).cexp
        have h2 := h1.mul_const (φ s)
        have e : F' l s = Complex.exp ((-l) * (s:ℂ)) * (-1 * (s:ℂ)) * φ s := by
          change (-(s:ℂ)) * (Complex.exp ((-l) * (s:ℂ)) * φ s) = _
          ring
        rw [e]
        exact h2)
    exact h.2.differentiableAt
  have hLsum : ∀ l : ℂ, 1/2 < l.re → L l = ∑' k, c k / (l - z k) := by
    intro l hl
    have hneg : ∀ k, (z k - l).re < 0 := by
      intro k
      rw [Complex.sub_re]
      linarith [(le_abs_self _).trans (hre k)]
    set G : ι → ℝ → ℂ := fun k s => c k * Complex.exp ((z k - l) * (s:ℂ)) with hG
    have hGi : ∀ k, Integrable (G k) (volume.restrict (Set.Ioi 0)) := fun k =>
      (integrableOn_exp_mul_complex_Ioi (hneg k) 0).const_mul (c k)
    have hGs : Summable fun k => ∫ s in Set.Ioi (0:ℝ), ‖G k s‖ := by
      have hb : Integrable (fun s : ℝ => Real.exp ((1/2 - l.re) * s))
          (volume.restrict (Set.Ioi 0)) :=
        integrableOn_exp_mul_Ioi (by linarith) 0
      refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun s => norm_nonneg _)
        (fun k => ?_) (hc.mul_right (∫ s in Set.Ioi (0:ℝ), Real.exp ((1/2 - l.re) * s)))
      rw [← integral_const_mul]
      refine integral_mono_ae (hGi k).norm (hb.const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : (0:ℝ) < s := hs
      change ‖c k * Complex.exp ((z k - l) * (s:ℂ))‖ ≤ _
      rw [norm_mul, hnexp]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      refine mul_le_mul_of_nonneg_right ?_ hs0.le
      rw [Complex.sub_re]
      linarith [(le_abs_self _).trans (hre k)]
    have h := integral_tsum_of_summable_integral_norm hGi hGs
    have hint : ∀ k, (∫ s in Set.Ioi (0:ℝ), G k s) = c k / (l - z k) := by
      intro k
      change (∫ s in Set.Ioi (0:ℝ), c k * Complex.exp ((z k - l) * (s:ℂ))) = _
      rw [integral_const_mul, integral_exp_mul_complex_Ioi (hneg k) 0,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div, ← div_neg, neg_sub,
        mul_one_div]
    have hfun : (∫ s in Set.Ioi (0:ℝ), ∑' k, G k s) = L l := by
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      change (∑' k, c k * Complex.exp ((z k - l) * (s:ℂ))) =
        Complex.exp ((-l) * (s:ℂ)) * ∑' k, c k * Complex.exp (z k * (s:ℂ))
      rw [← tsum_mul_left]
      refine tsum_congr fun k => ?_
      have e : Complex.exp ((z k - l) * (s:ℂ)) =
          Complex.exp ((-l) * (s:ℂ)) * Complex.exp (z k * (s:ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      rw [e]
      ring
    rw [← hfun, ← h]
    exact tsum_congr hint
  /- Separate the finitely many nearby exponents and continue analytically. -/
  set w0 : ℂ := z k0 with hw0
  have hKf : {k | |(z k).im - w0.im| < 2}.Finite := by
    refine (hfin (|w0.im| + 2)).subset fun k hk => ?_
    have h1 : |(z k).im| - |w0.im| ≤ |(z k).im - w0.im| := abs_sub_abs_le_abs_sub _ _
    have h2 : |(z k).im - w0.im| < 2 := hk
    change |(z k).im| ≤ |w0.im| + 2
    linarith
  set K : Finset ι := hKf.toFinset with hK
  have hKmem : ∀ k, k ∈ K ↔ |(z k).im - w0.im| < 2 := fun k => hKf.mem_toFinset
  classical
  set far : ι → ℂ → ℂ := fun k l => if k ∈ K then 0 else c k / (l - z k) with hfar
  set U : Set ℂ := {l | 0 < l.re} ∩ ({l | w0.im - 1 < l.im} ∩ {l | l.im < w0.im + 1}) with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const))
  have hUc : IsPreconnected U :=
    ((convex_halfSpace_re_gt 0).inter ((convex_halfSpace_im_gt _).inter
      (convex_halfSpace_im_lt _))).isPreconnected
  have hsep : ∀ k, k ∉ K → ∀ l ∈ U, 1 ≤ ‖l - z k‖ := by
    intro k hk l hl
    have h1 : 2 ≤ |(z k).im - w0.im| := not_lt.mp fun h => hk ((hKmem k).2 h)
    have h2 : |l.im - w0.im| < 1 := by
      rw [abs_lt]
      have h3 : w0.im - 1 < l.im := hl.2.1
      have h4 : l.im < w0.im + 1 := hl.2.2
      constructor <;> linarith
    have h5 : |(z k).im - w0.im| ≤ |l.im - (z k).im| + |l.im - w0.im| := by
      have h := abs_sub_le (z k).im l.im w0.im
      rwa [abs_sub_comm (z k).im l.im] at h
    have h6 := Complex.abs_im_le_norm (l - z k)
    rw [Complex.sub_im] at h6
    linarith
  have hfard : DifferentiableOn ℂ (fun l => ∑' k, far k l) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm hc (fun k => ?_) hUo (fun k l hl => ?_)
    · by_cases hk : k ∈ K
      · have e : far k = fun _ => 0 := funext fun l => if_pos hk
        rw [e]
        exact differentiableOn_const _
      · have e : far k = fun l => c k / (l - z k) := funext fun l => if_neg hk
        rw [e]
        refine (differentiableOn_const _).div
          (differentiableOn_id.sub (differentiableOn_const _)) fun l hl => ?_
        refine norm_pos_iff.mp (lt_of_lt_of_le one_pos (hsep k hk l hl))
    · by_cases hk : k ∈ K
      · change ‖if k ∈ K then (0:ℂ) else c k / (l - z k)‖ ≤ ‖c k‖
        rw [if_pos hk, norm_zero]
        exact norm_nonneg _
      · change ‖if k ∈ K then (0:ℂ) else c k / (l - z k)‖ ≤ ‖c k‖
        rw [if_neg hk, norm_div]
        exact div_le_self (norm_nonneg _) (hsep k hk l hl)
  set W : Finset ℂ := K.image z with hW
  set P : ℂ → ℂ := fun l => ∏ w ∈ W, (l - w) with hP
  set Q : ℂ → ℂ := fun l => ∑ k ∈ K, c k * ∏ w ∈ W.erase (z k), (l - w) with hQ
  set G : ℂ → ℂ := fun l => P l * (L l - ∑' k, far k l) - Q l with hG
  have hlin : ∀ w : ℂ, Differentiable ℂ fun l : ℂ => l - w := fun w =>
    differentiable_id.sub (differentiable_const w)
  have hPd : Differentiable ℂ P :=
    Differentiable.fun_finsetProd fun w _ => hlin w
  have hQd : Differentiable ℂ Q :=
    Differentiable.fun_sum fun k _ =>
      (Differentiable.fun_finsetProd fun w _ => hlin w).const_mul (c k)
  have hGd : DifferentiableOn ℂ G U := by
    refine (hPd.differentiableOn.mul (DifferentiableOn.sub ?_ hfard)).sub
      hQd.differentiableOn
    exact fun l hl => (hLd l hl.1).differentiableWithinAt
  have hGz : ∀ l : ℂ, 1/2 < l.re → G l = 0 := by
    intro l hl
    have hne : ∀ k, l - z k ≠ 0 := by
      intro k h
      have h1 := congrArg Complex.re h
      rw [Complex.sub_re, Complex.zero_re] at h1
      linarith [(le_abs_self _).trans (hre k)]
    have hd : 0 < l.re - 1/2 := by linarith
    have hsum : Summable fun k => c k / (l - z k) := by
      refine Summable.of_norm_bounded (hc.div_const (l.re - 1/2)) fun k => ?_
      rw [norm_div]
      refine div_le_div_of_nonneg_left (norm_nonneg _) hd ?_
      have h1 := Complex.re_le_norm (l - z k)
      rw [Complex.sub_re] at h1
      linarith [(le_abs_self _).trans (hre k)]
    set near : ι → ℂ := fun k => if k ∈ K then c k / (l - z k) else 0 with hnear
    have hns : Summable near :=
      summable_of_ne_finset_zero (s := K) fun k hk => if_neg hk
    have hsplit : ∀ k, c k / (l - z k) = near k + far k l := by
      intro k
      change _ = (if k ∈ K then c k / (l - z k) else 0) +
        (if k ∈ K then 0 else c k / (l - z k))
      split_ifs <;> simp
    have hfs : Summable fun k => far k l := by
      refine (hsum.sub hns).congr fun k => ?_
      rw [hsplit k, add_sub_cancel_left]
    have h1 : L l - ∑' k, far k l = ∑ k ∈ K, c k / (l - z k) := by
      rw [hLsum l hl, tsum_congr hsplit, hns.tsum_add hfs, add_sub_cancel_right,
        tsum_eq_sum (s := K) (fun k hk => if_neg hk)]
      exact Finset.sum_congr rfl fun k hk => if_pos hk
    have h2 : P l * (∑ k ∈ K, c k / (l - z k)) = Q l := by
      change P l * (∑ k ∈ K, c k / (l - z k)) =
        ∑ k ∈ K, c k * ∏ w ∈ W.erase (z k), (l - w)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hmem : z k ∈ W := Finset.mem_image_of_mem z hk
      have hp : P l = (l - z k) * ∏ w ∈ W.erase (z k), (l - w) :=
        (Finset.mul_prod_erase W (fun w => l - w) hmem).symm
      rw [hp, mul_comm (l - z k), mul_assoc, mul_div_cancel₀ (c k) (hne k), mul_comm]
    change P l * (L l - ∑' k, far k l) - Q l = 0
    rw [h1, h2, sub_self]
  have hbase : (1:ℂ) + (w0.im : ℂ) * Complex.I ∈ U := by
    have h1 : ((1:ℂ) + (w0.im : ℂ) * Complex.I).re = 1 := by simp
    have h2 : ((1:ℂ) + (w0.im : ℂ) * Complex.I).im = w0.im := by simp
    refine ⟨?_, ?_, ?_⟩
    · change 0 < ((1:ℂ) + (w0.im : ℂ) * Complex.I).re
      rw [h1]
      exact one_pos
    · change w0.im - 1 < ((1:ℂ) + (w0.im : ℂ) * Complex.I).im
      rw [h2]
      linarith
    · change ((1:ℂ) + (w0.im : ℂ) * Complex.I).im < w0.im + 1
      rw [h2]
      linarith
  have hev : G =ᶠ[𝓝 ((1:ℂ) + (w0.im : ℂ) * Complex.I)] 0 := by
    have h1 : ((1:ℂ) + (w0.im : ℂ) * Complex.I) ∈ {l : ℂ | 1/2 < l.re} := by
      change 1/2 < ((1:ℂ) + (w0.im : ℂ) * Complex.I).re
      have e : ((1:ℂ) + (w0.im : ℂ) * Complex.I).re = 1 := by simp
      rw [e]
      norm_num
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds h1]
      with l hl
    exact hGz l hl
  have hzero := (hGd.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hUc hbase hev
  have hw0U : w0 ∈ U := by
    refine ⟨hpos, ?_, ?_⟩
    · change w0.im - 1 < w0.im
      linarith
    · change w0.im < w0.im + 1
      linarith
  have hk0K : k0 ∈ K := by
    rw [hKmem, ← hw0, sub_self, abs_zero]
    norm_num
  have hw0W : w0 ∈ W := Finset.mem_image_of_mem z hk0K
  have hP0 : P w0 = 0 := Finset.prod_eq_zero hw0W (sub_self _)
  have hQ0 : Q w0 = c k0 * ∏ w ∈ W.erase w0, (w0 - w) := by
    change (∑ k ∈ K, c k * ∏ w ∈ W.erase (z k), (w0 - w)) = _
    have hside : ∀ k ∈ K, k ≠ k0 →
        c k * ∏ w ∈ W.erase (z k), (w0 - w) = 0 := by
      intro k _ hk
      have hz : z k ≠ w0 := fun h => hk (huniq k h)
      have hm : w0 ∈ W.erase (z k) := Finset.mem_erase.mpr ⟨hz.symm, hw0W⟩
      rw [Finset.prod_eq_zero hm (sub_self _), mul_zero]
    rw [Finset.sum_eq_single_of_mem k0 hk0K hside] <;> rfl
  have h0 : G w0 = 0 := hzero hw0U
  change P w0 * (L w0 - ∑' k, far k w0) - Q w0 = 0 at h0
  rw [hP0, zero_mul, zero_sub, neg_eq_zero, hQ0] at h0
  refine (mul_eq_zero.mp h0).resolve_right (Finset.prod_ne_zero_iff.mpr fun w hw => ?_)
  exact sub_ne_zero.mpr (Finset.mem_erase.mp hw).1.symm

/- Signed zero coordinates as exponential coefficients. -/

def rightExp (i : V10A.Index) : ℂ :=
  (V10A.displacement i : ℂ) + (V10A.ordinate i : ℂ) * Complex.I

def leftExp (i : V10A.Index) : ℂ :=
  -(V10A.displacement i : ℂ) + (V10A.ordinate i : ℂ) * Complex.I

def exponent (p : V10A.Index × Bool) : ℂ :=
  if p.2 then rightExp p.1 else leftExp p.1

def rightSample (f : ℝ → ℂ) (i : V10A.Index) : ℂ :=
  V07A.weightedMellin f (V10A.multiplicity i) (rightExp i)

def leftSample (f : ℝ → ℂ) (i : V10A.Index) : ℂ :=
  V07A.weightedMellin f (V10A.multiplicity i) (leftExp i)

def coefficient (f : ℝ → ℂ) (p : V10A.Index × Bool) : ℂ :=
  if p.2 then conj (leftSample f p.1) * rightSample f p.1
  else if V10A.displacement p.1 = 0 then 0
  else conj (rightSample f p.1) * leftSample f p.1

theorem rightExp_re (i : V10A.Index) : (rightExp i).re = V10A.displacement i := by
  simp [rightExp]

theorem leftExp_re (i : V10A.Index) : (leftExp i).re = -V10A.displacement i := by
  simp [leftExp]

theorem exponent_im (p : V10A.Index × Bool) : (exponent p).im = V10A.ordinate p.1 := by
  rcases p with ⟨i, b⟩
  cases b <;> simp [exponent, rightExp, leftExp]

theorem exponent_re_bound (p : V10A.Index × Bool) : |(exponent p).re| ≤ 1/2 := by
  rcases p with ⟨i, b⟩
  cases b
  · change |(leftExp i).re| ≤ 1/2
    rw [leftExp_re, abs_neg]
    exact V10A.displacement_bound i
  · change |(rightExp i).re| ≤ 1/2
    rw [rightExp_re]
    exact V10A.displacement_bound i

theorem index_window_finite (R : ℝ) :
    {i : V10A.Index | |V10A.ordinate i| ≤ R}.Finite := by
  have hS : {ρ : ℂ | V09D.stripZero ρ ∧ |ρ.im| ≤ R}.Finite := by
    apply (isCompact_closedBall (0:ℂ) (1+|R|)).inter_riemannZetaZeros_finite.subset
    rintro ρ ⟨⟨hzero, hr0, hr1⟩, him⟩
    refine ⟨?_, hzero⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (Complex.norm_le_abs_re_add_abs_im ρ).trans ?_
    rw [abs_of_pos hr0]
    linarith [le_abs_self R]
  have hP : (Subtype.val ⁻¹' {ρ : ℂ | V09D.stripZero ρ ∧ |ρ.im| ≤ R} :
      Set V10A.Index).Finite := hS.preimage Subtype.val_injective.injOn
  refine hP.subset fun i hi => ?_
  exact ⟨i.property.1, hi⟩

theorem exponent_window_finite (R : ℝ) :
    {p : V10A.Index × Bool | |(exponent p).im| ≤ R}.Finite := by
  refine ((index_window_finite R).prod (Set.finite_univ (α := Bool))).subset fun p hp => ?_
  have h : |(exponent p).im| ≤ R := hp
  rw [exponent_im] at h
  exact ⟨h, Set.mem_univ _⟩

theorem exponent_unique (i0 : V10A.Index) (h0 : 0 < V10A.displacement i0)
    (p : V10A.Index × Bool) (h : exponent p = exponent (i0, true)) : p = (i0, true) := by
  rcases p with ⟨i, b⟩
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  rw [exponent_im, exponent_im] at hi
  change (exponent (i, b)).re = (rightExp i0).re at hr
  rw [rightExp_re] at hr
  cases b
  · change (leftExp i).re = _ at hr
    rw [leftExp_re] at hr
    linarith [V10A.displacement_nonnegative i]
  · change (rightExp i).re = _ at hr
    rw [rightExp_re] at hr
    have he : i = i0 := by
      apply Subtype.ext
      apply Complex.ext
      · unfold V10A.displacement at hr
        linarith
      · exact hi
    rw [he]

theorem pair_cross (u v u' v' : ℂ) :
    conj (V07A.pairPlus u v) * V07A.pairPlus u' v' -
      conj (V07A.pairMinus u v) * V07A.pairMinus u' v' =
      conj u * v' + conj v * u' := by
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  unfold V07A.pairPlus V07A.pairMinus
  rw [map_div₀, map_div₀, Complex.conj_ofReal, map_add, map_sub,
    div_mul_div_comm, div_mul_div_comm, h2]
  ring

/-- The signed pairing of one zero coordinate with its translate. -/
theorem pair_term (f h : ℝ → ℂ) (s : ℂ)
    (hh : ∀ w : ℂ, V07A.mellin h w = Complex.exp (w * s) * V07A.mellin f w)
    (i : V10A.Index) :
    conj (V10B6c.channel true (V10A.normalizedPair f i)) *
        V10B6c.channel true (V10A.normalizedPair h i) -
      conj (V10B6c.channel false (V10A.normalizedPair f i)) *
        V10B6c.channel false (V10A.normalizedPair h i) =
      coefficient f (i, true) * Complex.exp (rightExp i * s) +
        coefficient f (i, false) * Complex.exp (leftExp i * s) := by
  have hw : ∀ w : ℂ, V07A.weightedMellin h (V10A.multiplicity i) w =
      Complex.exp (w * s) * V07A.weightedMellin f (V10A.multiplicity i) w := by
    intro w
    unfold V07A.weightedMellin
    rw [hh]
    ring
  have hct : coefficient f (i, true) = conj (leftSample f i) * rightSample f i := rfl
  by_cases hd : V10A.displacement i = 0
  · have hcf : coefficient f (i, false) = 0 := by
      change (if V10A.displacement i = 0 then (0:ℂ)
        else conj (rightSample f i) * leftSample f i) = 0
      rw [if_pos hd]
    have hr : rightExp i = (V10A.ordinate i : ℂ) * Complex.I := by
      unfold rightExp
      rw [hd, Complex.ofReal_zero, zero_add]
    have hl : leftExp i = (V10A.ordinate i : ℂ) * Complex.I := by
      unfold leftExp
      rw [hd, Complex.ofReal_zero, neg_zero, zero_add]
    have e1 := V10A.normalizedPair_fixed f i hd
    have e2 := V10A.normalizedPair_fixed h i hd
    simp only [V10B6c.channel, Bool.false_eq_true, if_false, if_true]
    rw [e1, e2, hct, hcf]
    unfold leftSample rightSample
    rw [hr, hl]
    dsimp only
    rw [hw, map_zero, zero_mul, zero_mul, sub_zero, add_zero]
    ring
  · have hcf : coefficient f (i, false) =
        conj (rightSample f i) * leftSample f i := by
      change (if V10A.displacement i = 0 then (0:ℂ)
        else conj (rightSample f i) * leftSample f i) = _
      rw [if_neg hd]
    have e : ∀ q : ℝ → ℂ, WithLp.ofLp (V10A.normalizedPair q i) =
        (V07A.pairPlus (rightSample q i) (leftSample q i),
          V07A.pairMinus (rightSample q i) (leftSample q i)) := by
      intro q
      rw [V10A.normalizedPair_nonfixed q i hd]
      rfl
    simp only [V10B6c.channel, Bool.false_eq_true, if_false, if_true]
    rw [e f, e h]
    dsimp only
    rw [pair_cross, hct, hcf]
    have hr : rightSample h i = Complex.exp (rightExp i * s) * rightSample f i := hw _
    have hl : leftSample h i = Complex.exp (leftExp i * s) * leftSample f i := hw _
    rw [hr, hl]
    ring

theorem coefficient_bound (f : ℝ → ℂ) (p : V10A.Index × Bool) :
    ‖coefficient f p‖ ≤ ‖V10A.normalizedPair f p.1‖ ^ 2 := by
  rcases p with ⟨i, b⟩
  change ‖coefficient f (i, b)‖ ≤ ‖V10A.normalizedPair f i‖ ^ 2
  rw [V10B6a.pair_norm_sq]
  by_cases hd : V10A.displacement i = 0
  · have e := V10A.normalizedPair_fixed f i hd
    have hr : rightExp i = (V10A.ordinate i : ℂ) * Complex.I := by
      unfold rightExp
      rw [hd, Complex.ofReal_zero, zero_add]
    have hl : leftExp i = (V10A.ordinate i : ℂ) * Complex.I := by
      unfold leftExp
      rw [hd, Complex.ofReal_zero, neg_zero, zero_add]
    have hlr : leftSample f i = rightSample f i := by
      unfold leftSample rightSample
      rw [hl, hr]
    have e1 : (WithLp.ofLp (V10A.normalizedPair f i)).1 = rightSample f i := by
      rw [e]
      unfold rightSample
      rw [hr]
    have e2 : (WithLp.ofLp (V10A.normalizedPair f i)).2 = 0 := by rw [e]
    rw [e1, e2, norm_zero]
    cases b
    · have hc : coefficient f (i, false) = 0 := by
        change (if V10A.displacement i = 0 then (0:ℂ)
          else conj (rightSample f i) * leftSample f i) = 0
        rw [if_pos hd]
      rw [hc, norm_zero]
      positivity
    · change ‖conj (leftSample f i) * rightSample f i‖ ≤ _
      rw [hlr, norm_mul, RCLike.norm_conj]
      exact le_of_eq (by ring)
  · have e : WithLp.ofLp (V10A.normalizedPair f i) =
        (V07A.pairPlus (rightSample f i) (leftSample f i),
          V07A.pairMinus (rightSample f i) (leftSample f i)) := by
      rw [V10A.normalizedPair_nonfixed f i hd]
      rfl
    rw [e]
    dsimp only
    rw [V10A2.pair_energy_sum]
    have key : ‖rightSample f i‖ * ‖leftSample f i‖ ≤
        ‖rightSample f i‖ ^ 2 + ‖leftSample f i‖ ^ 2 := by
      nlinarith [sq_nonneg (‖rightSample f i‖ - ‖leftSample f i‖),
        mul_nonneg (norm_nonneg (rightSample f i)) (norm_nonneg (leftSample f i))]
    cases b
    · have hc : coefficient f (i, false) =
          conj (rightSample f i) * leftSample f i := by
        change (if V10A.displacement i = 0 then (0:ℂ)
          else conj (rightSample f i) * leftSample f i) = _
        rw [if_neg hd]
      rw [hc, norm_mul, RCLike.norm_conj]
      exact key
    · change ‖conj (leftSample f i) * rightSample f i‖ ≤ _
      rw [norm_mul, RCLike.norm_conj, mul_comm]
      exact key

/- Cauchy-Schwarz type bound for a nonnegative symmetric form. -/

theorem pairing_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (G : H →L[ℂ] H) (hsym : ∀ u w : H, inner ℂ (G u) w = inner ℂ u (G w))
    (hpos : ∀ u : H, 0 ≤ (inner ℂ u (G u)).re) (x y : H) :
    ‖inner ℂ (G x) y‖ ≤ ((inner ℂ x (G x)).re + (inner ℂ y (G y)).re) / 2 := by
  rw [hsym]
  set B : ℂ := inner ℂ x (G y) with hB
  by_cases h0 : B = 0
  · rw [h0, norm_zero]
    linarith [hpos x, hpos y]
  have hn : 0 < ‖B‖ := norm_pos_iff.mpr h0
  have hnC : (‖B‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
  set c : ℂ := conj B / (‖B‖ : ℂ) with hc
  have hcB : c * B = (‖B‖ : ℂ) := by
    rw [hc, div_mul_eq_mul_div, Complex.conj_mul', pow_two, mul_div_assoc,
      div_self hnC, mul_one]
  have hcc : conj c * c = 1 := by
    rw [Complex.conj_mul']
    have h : ‖c‖ = 1 := by
      rw [hc, norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm,
        div_self hn.ne']
    rw [h, Complex.ofReal_one, one_pow]
  have hyx : inner ℂ y (G x) = conj B := by
    rw [hB, inner_conj_symm]
    exact (hsym y x).symm
  have e : inner ℂ (x - c • y) (G (x - c • y)) =
      inner ℂ x (G x) - c * B - conj (c * B) +
        (conj c * c) * inner ℂ y (G y) := by
    rw [map_sub, map_smul]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right]
    rw [hyx, ← hB, map_mul]
    ring
  have h := hpos (x - c • y)
  rw [e, hcc, one_mul, hcB, Complex.conj_ofReal] at h
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at h
  linarith

/- Every complex frequency is observed by some carrier vector. -/

theorem mellin_witness (w : ℂ) :
    ∃ g : V08I.logCarrier 1,
      V07A.mellin (V08I.physicalInclusion 1 g : ℝ → ℂ) w ≠ 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
  set f : ℝ → ℂ := fun x => (b x : ℂ) * Complex.exp (-w * (x:ℂ)) with hf
  have hb : ContDiff ℝ ∞ fun x : ℝ => (b x : ℂ) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  have he : ContDiff ℝ ∞ fun x : ℝ => Complex.exp (-w * (x:ℂ)) :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have hs : ContDiff ℝ ∞ f := hb.mul he
  have hbc : HasCompactSupport fun x : ℝ => (b x : ℂ) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hc : HasCompactSupport f :=
    hbc.mul_right (f' := fun x : ℝ => Complex.exp (-w * (x:ℂ)))
  set S : 𝓢(ℝ, ℂ) := hc.toSchwartzMap hs with hS
  set F : V08I.FullL2 := S.toLp 2 volume with hF
  have hFS : (F : ℝ → ℂ) =ᵐ[volume] S := S.coeFn_toLp 2 volume
  have hsupp : ∀ᵐ x ∂volume, x ∉ Set.Icc (-1 : ℝ) 1 → F x = 0 := by
    filter_upwards [hFS] with x hx hout
    rw [hx]
    change (b x : ℂ) * Complex.exp (-w * (x:ℂ)) = 0
    have h0 : b x = 0 := by
      apply b.zero_of_le_dist
      change (1:ℝ) ≤ dist x 0
      rw [Real.dist_eq, sub_zero]
      by_contra hlt
      have h := abs_lt.mp (not_le.mp hlt)
      exact hout ⟨h.1.le, h.2.le⟩
    rw [h0, Complex.ofReal_zero, zero_mul]
  have hint : Integrable (fun u => V08I.logWeight u * ‖(𝓕 F : V08I.FullL2) u‖ ^ 2) := by
    set Ψ : 𝓢(ℝ, ℂ) := 𝓕 S with hΨ
    have hFT : (𝓕 F : V08I.FullL2) = Ψ.toLp 2 volume := SchwartzMap.toLp_fourier_eq S
    have hae : ((𝓕 F : V08I.FullL2) : ℝ → ℂ) =ᵐ[volume] Ψ := by
      rw [hFT]
      exact Ψ.coeFn_toLp 2 volume
    set C : ℝ := SchwartzMap.seminorm ℝ 0 0 Ψ with hC
    have hdom : Integrable (fun u : ℝ =>
        C * (2 * (‖u‖ ^ 0 * ‖Ψ u‖) + 2 * Real.pi * (‖u‖ ^ 1 * ‖Ψ u‖))) :=
      (((Ψ.integrable_pow_mul volume 0).const_mul 2).add
        ((Ψ.integrable_pow_mul volume 1).const_mul (2 * Real.pi))).const_mul C
    have h1 : Integrable (fun u => V08I.logWeight u * ‖Ψ u‖ ^ 2) := by
      refine hdom.mono' (V08I.logWeight_continuous.aestronglyMeasurable.mul
        ((Ψ.continuous.norm.pow 2).aestronglyMeasurable))
        (Eventually.of_forall fun u => ?_)
      have hw0 := (V08I.logWeight_pos u).le
      rw [Real.norm_of_nonneg (mul_nonneg hw0 (sq_nonneg _))]
      have hlog : V08I.logWeight u ≤ 2 + 2 * Real.pi * ‖u‖ := by
        unfold V08I.logWeight
        refine (Real.log_le_self (by positivity)).trans (le_of_eq ?_)
        rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi), Real.norm_eq_abs]
      have hsn : ‖Ψ u‖ ≤ C := SchwartzMap.norm_le_seminorm ℝ Ψ u
      have h2 : ‖Ψ u‖ ^ 2 ≤ C * ‖Ψ u‖ := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right hsn (norm_nonneg _)
      refine (mul_le_mul hlog h2 (sq_nonneg _) (by positivity)).trans (le_of_eq ?_)
      rw [pow_zero, pow_one]
      ring
    refine h1.congr ?_
    filter_upwards [hae] with u hu
    rw [hu]
  refine ⟨V08J.liftPhysical 1 F hsupp hint, ?_⟩
  rw [V08J.physicalInclusion_lift]
  have hm : V07A.mellin (F : ℝ → ℂ) w = ((∫ x : ℝ, b x : ℝ) : ℂ) := by
    unfold V07A.mellin
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hFS] with x hx
    rw [hx]
    change Complex.exp (w * (x:ℂ)) * ((b x : ℂ) * Complex.exp (-w * (x:ℂ))) = (b x : ℂ)
    have h : Complex.exp (w * (x:ℂ)) * Complex.exp (-w * (x:ℂ)) = 1 := by
      rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
    linear_combination (b x : ℂ) * h
  rw [hm]
  exact Complex.ofReal_ne_zero.mpr (b.integral_pos (μ := volume)).ne'

/- Global nonnegativity bounds the translation pairing. -/

theorem coefficient_zero_of_nonneg (hnn : ∀ a : ℝ, ArithmeticNonneg a)
    (i0 : V10A.Index) (h0 : 0 < V10A.displacement i0) (g : V08I.logCarrier 1) :
    coefficient (V08I.physicalInclusion 1 g : ℝ → ℂ) (i0, true) = 0 := by
  set f : ℝ → ℂ := (V08I.physicalInclusion 1 g : ℝ → ℂ) with hf
  obtain ⟨gg, hgg⟩ := (carrierContinuousEquiv 1).surjective g
  have hsq : ∀ (t : ℝ), 0 < t → ∀ T : V08I.logCarrier t →L[ℂ] V07C.Coeff V10A.Index,
      ∀ x : V08I.logCarrier t, Summable fun i => ‖T x i‖ ^ 2 := by
    intro t _ T x
    have h := (lp.memℓp (T x)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
  have hcs : Summable fun p : V10A.Index × Bool => ‖coefficient f p‖ := by
    obtain ⟨T, hT, _, _⟩ := actual_signed_gram 1 one_pos
    have h1 : Summable fun i => ‖V10A.normalizedPair f i‖ ^ 2 :=
      (hsq 1 one_pos T g).congr fun i => by rw [hT g i]
    have h2 : Summable fun p : V10A.Index × Bool => ‖V10A.normalizedPair f p.1‖ ^ 2 := by
      refine (summable_prod_of_nonneg (fun p => sq_nonneg _)).2
        ⟨fun i => Summable.of_finite, ?_⟩
      refine (h1.add h1).congr fun i => ?_
      rw [tsum_fintype, Fintype.sum_bool]
    exact Summable.of_nonneg_of_le (fun p => norm_nonneg _)
      (fun p => coefficient_bound f p) h2
  refine exponential_series_coefficient exponent (coefficient f) hcs exponent_re_bound
    exponent_window_finite (arithmeticForm 1 gg) ?_ (i0, true)
    (exponent_unique i0 h0) ?_
  swap
  · change 0 < (rightExp i0).re
    rw [rightExp_re]
    exact h0
  intro s _
  set b : ℝ := 1 + |s| with hbdef
  have h1b : (1:ℝ) ≤ b := le_add_of_nonneg_right (abs_nonneg s)
  have hb : 0 < b := lt_of_lt_of_le one_pos h1b
  have hab : (1:ℝ) + |s| ≤ b := le_rfl
  set gs : V08I.logCarrier b := shiftCarrier 1 b s hab g with hgs
  set g' : V08I.logCarrier b := ⟨(g : V08I.FullL2), carrier_mono h1b g.property⟩ with hg'
  obtain ⟨T, hT, _, hgram⟩ := actual_signed_gram b hb
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (2 * b))
  have hG := hgram N hN
  set G : V08I.logCarrier b →L[ℂ] V08I.logCarrier b :=
    (1 + compactPart b N : V08I.logCarrier b →L[ℂ] V08I.logCarrier b) with hGdef
  have hquad : ∀ u : V08I.logCarrier b,
      (inner ℂ u (G u)).re = phiForm b N (u : V08I.FullL2) := by
    intro u
    have h := level_quadratic b b le_rfl N hN 0 u
    have e : levelOp b N 0 u = G u := by
      rw [level_apply, Complex.ofReal_zero, zero_smul, sub_zero]
    rw [e, zero_mul, sub_zero] at h
    exact h
  have hnonneg : ∀ u : V08I.logCarrier b, 0 ≤ (inner ℂ u (G u)).re := by
    intro u
    rw [hquad]
    exact (nonneg_iff le_rfl N hN).1 (hnn b) _ u.property
  have hQ : phiForm b N (g : V08I.FullL2) = arithmeticForm 1 gg := by
    rw [arithmeticForm_eq_phi h1b N hN gg, hgg]
  have hQ1 : (inner ℂ g' (G g')).re = arithmeticForm 1 gg := by
    rw [hquad]
    exact hQ
  have hQ2 : (inner ℂ gs (G gs)).re = arithmeticForm 1 gg := by
    rw [hquad, hgs, phi_shift 1 b s b hab le_rfl N g]
    exact hQ
  have hbound : ‖inner ℂ (G g') gs‖ ≤ arithmeticForm 1 gg := by
    have h := pairing_bound G (compactPart_symmetric b N) hnonneg g' gs
    rw [hQ1, hQ2] at h
    linarith
  have hseries : (∑' p : V10A.Index × Bool,
      coefficient f p * Complex.exp (exponent p * (s:ℂ))) = inner ℂ (G g') gs := by
    have hFs : Summable fun p : V10A.Index × Bool =>
        coefficient f p * Complex.exp (exponent p * (s:ℂ)) := by
      refine Summable.of_norm_bounded (hcs.mul_right (Real.exp (1/2 * |s|))) fun p => ?_
      rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (exponent_re_bound p) (abs_nonneg _)
    have hsP : Summable fun i => inner ℂ (V10B6c.analysisChannel true T g' i)
        (V10B6c.analysisChannel true T gs i) :=
      lp.summable_inner (V10B6c.analysisChannel true T g')
        (V10B6c.analysisChannel true T gs)
    have hsN : Summable fun i => inner ℂ (V10B6c.analysisChannel false T g' i)
        (V10B6c.analysisChannel false T gs i) :=
      lp.summable_inner (V10B6c.analysisChannel false T g')
        (V10B6c.analysisChannel false T gs)
    have hP : inner ℂ (V10B6c.analysisChannel true T g')
        (V10B6c.analysisChannel true T gs) =
        ∑' i, inner ℂ (V10B6c.analysisChannel true T g' i)
          (V10B6c.analysisChannel true T gs i) :=
      lp.inner_eq_tsum _ _
    have hN' : inner ℂ (V10B6c.analysisChannel false T g')
        (V10B6c.analysisChannel false T gs) =
        ∑' i, inner ℂ (V10B6c.analysisChannel false T g' i)
          (V10B6c.analysisChannel false T gs i) :=
      lp.inner_eq_tsum _ _
    have hB : inner ℂ (G g') gs =
        ∑' i, (inner ℂ (V10B6c.analysisChannel true T g' i)
            (V10B6c.analysisChannel true T gs i) -
          inner ℂ (V10B6c.analysisChannel false T g' i)
            (V10B6c.analysisChannel false T gs i)) := by
      rw [← hG]
      refine (V10B6c.signedGram_pairing T g' gs).trans ?_
      rw [hP, hN']
      exact (hsP.tsum_sub hsN).symm
    rw [hFs.tsum_prod' (fun i => Summable.of_finite), hB]
    refine tsum_congr fun i => ?_
    rw [tsum_fintype, Fintype.sum_bool]
    have hshift : ∀ w : ℂ,
        V07A.mellin (V08I.physicalInclusion b gs : ℝ → ℂ) w =
          Complex.exp (w * (s:ℂ)) * V07A.mellin f w := fun w =>
      shiftCarrier_mellin 1 b s hab g w
    have hp : V08I.physicalInclusion b g' = V08I.physicalInclusion 1 g := rfl
    have e1 : T g' i = V10A.normalizedPair f i := by
      rw [hT g' i, hp]
    have e2 : T gs i =
        V10A.normalizedPair (V08I.physicalInclusion b gs : ℝ → ℂ) i := hT gs i
    have h := pair_term f (V08I.physicalInclusion b gs : ℝ → ℂ) (s:ℂ) hshift i
    rw [← e1, ← e2] at h
    have hxr : exponent (i, true) = rightExp i := rfl
    have hxl : exponent (i, false) = leftExp i := rfl
    rw [hxr, hxl]
    rw [RCLike.inner_apply', RCLike.inner_apply', V10B6c.analysisChannel_apply,
      V10B6c.analysisChannel_apply, V10B6c.analysisChannel_apply,
      V10B6c.analysisChannel_apply]
    exact h.symm
  rw [hseries]
  exact hbound

theorem displacement_zero_of_nonneg (hnn : ∀ a : ℝ, ArithmeticNonneg a)
    (i0 : V10A.Index) : V10A.displacement i0 = 0 := by
  by_contra hne
  have h0 : 0 < V10A.displacement i0 :=
    lt_of_le_of_ne (V10A.displacement_nonnegative i0) (Ne.symm hne)
  have hm : (Real.sqrt (V10A.multiplicity i0 : ℝ) : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 ?_).ne'
    exact_mod_cast V10B6g.strip_mult_positive _ i0.property.1
  have key : ∀ g : V08I.logCarrier 1,
      V07A.mellin (V08I.physicalInclusion 1 g : ℝ → ℂ) (rightExp i0) = 0 ∨
      V07A.mellin (V08I.physicalInclusion 1 g : ℝ → ℂ) (leftExp i0) = 0 := by
    intro g
    have h := coefficient_zero_of_nonneg hnn i0 h0 g
    change conj (V07A.weightedMellin (V08I.physicalInclusion 1 g : ℝ → ℂ)
        (V10A.multiplicity i0) (leftExp i0)) *
      V07A.weightedMellin (V08I.physicalInclusion 1 g : ℝ → ℂ)
        (V10A.multiplicity i0) (rightExp i0) = 0 at h
    unfold V07A.weightedMellin at h
    rcases mul_eq_zero.mp h with h1 | h1
    · rw [map_eq_zero] at h1
      exact Or.inr ((mul_eq_zero.mp h1).resolve_left hm)
    · exact Or.inl ((mul_eq_zero.mp h1).resolve_left hm)
  obtain ⟨g1, hg1⟩ := mellin_witness (rightExp i0)
  obtain ⟨g2, hg2⟩ := mellin_witness (leftExp i0)
  have h1 := (key g1).resolve_left hg1
  have h2 := (key g2).resolve_right hg2
  have hadd : ∀ w : ℂ,
      V07A.mellin (V08I.physicalInclusion 1 (g1 + g2) : ℝ → ℂ) w =
        V07A.mellin (V08I.physicalInclusion 1 g1 : ℝ → ℂ) w +
          V07A.mellin (V08I.physicalInclusion 1 g2 : ℝ → ℂ) w := fun w =>
    MellinKernelCore.carrierMellin_add 1 zero_le_one g1 g2 w
  rcases key (g1 + g2) with h | h
  · rw [hadd, h2, add_zero] at h
    exact hg1 h
  · rw [hadd, h1, zero_add] at h
    exact hg2 h

theorem strip_zero_on_line (hnn : ∀ a : ℝ, ArithmeticNonneg a)
    (ρ : ℂ) (hρ : V09D.stripZero ρ) : ρ.re = 1/2 := by
  have key : ∀ σ : ℂ, V09D.stripZero σ → 1/2 ≤ σ.re → σ.re = 1/2 := by
    intro σ hσ hle
    have h := displacement_zero_of_nonneg hnn ⟨σ, hσ, hle⟩
    unfold V10A.displacement at h
    exact sub_eq_zero.mp h
  rcases le_total (1/2 : ℝ) ρ.re with h | h
  · exact key ρ hρ h
  · have hr := V10B6h.strip_reflection_closed ρ hρ
    have h' : (1/2 : ℝ) ≤ (V10A.reflect ρ).re := by
      rw [V10A.reflect_re]
      linarith
    have h2 := key _ hr h'
    rw [V10A.reflect_re] at h2
    linarith

theorem nontrivial_zero_in_strip (s : ℂ) (hz : riemannZeta s = 0)
    (htriv : ¬∃ n : ℕ, s = -2 * (n + 1)) : V09D.stripZero s := by
  refine ⟨hz, ?_, ?_⟩
  swap
  · by_contra h
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hz
  by_contra h
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, riemannZeta_zero] at hz
    norm_num at hz
  set w : ℂ := 1 - s with hw
  have hwre : 1 ≤ w.re := by
    rw [hw, Complex.sub_re, Complex.one_re]
    linarith [not_lt.mp h]
  have hwn : ∀ n : ℕ, w ≠ -n := by
    intro n hn
    have h1 := congrArg Complex.re hn
    rw [Complex.neg_re, Complex.natCast_re] at h1
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hw1 : w ≠ 1 := by
    intro h1
    apply hs0
    linear_combination hw - h1
  have hfe := riemannZeta_one_sub hwn hw1
  have e : 1 - w = s := by rw [hw]; ring
  rw [e, hz] at hfe
  have hzw : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re hwre
  have h2 : (2:ℂ) * (2 * Real.pi) ^ (-w) * Complex.Gamma w ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Complex.Gamma_ne_zero hwn)
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
    left
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hcos : Complex.cos (Real.pi * w / 2) = 0 := by
    rcases mul_eq_zero.mp hfe.symm with h3 | h3
    · exact (mul_eq_zero.mp h3).resolve_left h2
    · exact absurd h3 hzw
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hwk : w = 2 * (k:ℂ) + 1 := by
    apply mul_left_cancel₀ hpi
    linear_combination 2 * hk
  have hk0 : 0 ≤ k := by
    have h1 := congrArg Complex.re hwk
    have e1 : (2 * (k:ℂ) + 1).re = 2 * (k:ℝ) + 1 := by simp
    rw [e1] at h1
    have h3 : (0:ℝ) ≤ k := by linarith
    exact_mod_cast h3
  have hk1 : k ≠ 0 := by
    intro h1
    apply hw1
    rw [hwk, h1]
    simp
  obtain ⟨n, hn⟩ : ∃ n : ℕ, k = (n:ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
  apply htriv
  refine ⟨n, ?_⟩
  have h4 : s = -2 * (k:ℂ) := by
    rw [← e, hwk]
    ring
  rw [h4, hn]
  push_cast
  ring

theorem rh_of_nonneg (hnn : ∀ a : ℝ, ArithmeticNonneg a) : RiemannHypothesis := by
  intro s hz htriv _
  exact strip_zero_on_line hnn s (nontrivial_zero_in_strip s hz htriv)

/- The terminal conditional implication. -/

def NeutralExclusion : Prop :=
  ∀ c : ℝ, 0 < c → ∀ N : ℕ, Real.exp (2 * c) < (N : ℝ) →
    ∀ x : V08I.logCarrier c,
      (1 + compactPart c N : V08I.logCarrier c →L[ℂ] V08I.logCarrier c) x = 0 → x = 0

theorem terminal_of_neutral_exclusion (hex : NeutralExclusion) :
    (∀ (a : ℝ) (g : NeutralLogHilbertCarrier a), 0 ≤ arithmeticForm a g) ∧
      RiemannHypothesis :=
  ⟨nonneg_of_neutral_exclusion hex, rh_of_nonneg (nonneg_of_neutral_exclusion hex)⟩

/- Converse directions: the hypothesis is no stronger than the conclusion. -/

theorem nonneg_of_rh (hRH : RiemannHypothesis) : ∀ a : ℝ, ArithmeticNonneg a := by
  intro a
  refine arithmeticNonneg_mono (le_max_left a 1) ?_
  have hb : (0:ℝ) < max a 1 := lt_of_lt_of_le one_pos (le_max_right a 1)
  intro g
  obtain ⟨T, hT, he, _⟩ := actual_signed_gram (max a 1) hb
  rw [he g]
  unfold signedForm
  rw [V10B6c.signedGram_diagonal]
  have hN : V10B6c.analysisChannel false T (carrierContinuousEquiv (max a 1) g) = 0 := by
    apply lp.ext
    funext i
    rw [V10B6c.analysisChannel_apply, hT (carrierContinuousEquiv (max a 1) g) i]
    have hline : (i : ℂ).re = 1/2 := by
      have hz := i.property.1
      refine hRH (i : ℂ) hz.1 ?_ ?_
      · rintro ⟨n, hn⟩
        have h1 := congrArg Complex.re hn
        have e : (-2 * ((n:ℂ) + 1)).re = -2 * ((n:ℝ) + 1) := by simp
        rw [e] at h1
        linarith [hz.2.1, Nat.cast_nonneg (α := ℝ) n]
      · intro h1
        have h2 := hz.2.2
        rw [h1, Complex.one_re] at h2
        exact lt_irrefl _ h2
    have hd : V10A.displacement i = 0 := by
      unfold V10A.displacement
      rw [hline, sub_self]
    simp only [V10B6c.channel, Bool.false_eq_true, if_false]
    rw [V10A.normalizedPair_fixed _ i hd]
    rfl
  rw [hN, norm_zero]
  simpa using sq_nonneg
    ‖V10B6c.analysisChannel true T (carrierContinuousEquiv (max a 1) g)‖

theorem neutral_exclusion_of_nonneg (hnn : ∀ a : ℝ, ArithmeticNonneg a) :
    NeutralExclusion := by
  intro c hc N hN x hx
  obtain ⟨gg, hgg⟩ := (carrierContinuousEquiv c).surjective x
  have h0 : arithmeticForm c gg = 0 := by
    rw [arithmeticForm_compact c N hN gg, hgg, hx, inner_zero_right, Complex.zero_re]
  have hcA : c < c + 1 := lt_add_one c
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.exp (2 * (c + 1)))
  have hphi : phiForm (c + 1) M (x : V08I.FullL2) = 0 := by
    rw [← hgg, ← arithmeticForm_eq_phi hcA.le M hM gg]
    exact h0
  refine strict_at_level c (c + 1) (c + 1) hc.le hcA le_rfl M hM 0 ?_ x ?_
  · intro v hv
    rw [zero_mul]
    exact (nonneg_iff le_rfl M hM).1 (hnn (c + 1)) v hv
  · rw [hphi, zero_mul]

theorem neutral_exclusion_iff_rh : NeutralExclusion ↔ RiemannHypothesis :=
  ⟨fun h => (terminal_of_neutral_exclusion h).2,
    fun h => neutral_exclusion_of_nonneg (nonneg_of_rh h)⟩

theorem global_nonneg_iff_rh :
    (∀ a : ℝ, ArithmeticNonneg a) ↔ RiemannHypothesis :=
  ⟨rh_of_nonneg, nonneg_of_rh⟩

end
end WeilDefect.MasterReturn.LogCarrierTerminalImplication

#print axioms WeilDefect.MasterReturn.LogCarrierTerminalImplication.exponential_series_coefficient
#print axioms WeilDefect.MasterReturn.LogCarrierTerminalImplication.rightExp_re
#print axioms WeilDefect.MasterReturn.LogCarrierTerminalImplication.leftExp_re
#print axioms WeilDefect.MasterReturn.LogCarrierTerminalImplication.exponent_im
#print axioms WeilDefect.MasterReturn.LogCarrierTerminalImplication.exponent_re_bound
#print axioms WeilDefect.MasterReturn.LogCarrierTerminalImplication.index_window_finite
#print axioms WeilDefect.MasterReturn.LogCarrierTerminalImplication.exponent_window_finite
#print axioms WeilDefect.MasterReturn.LogCarrierTerminalImplication.exponent_unique
#print axioms WeilDefect.MasterReturn.LogCarrierTerminalImplication.pair_cross
#print axioms WeilDefect.MasterReturn.LogCarrierTerminalImplication.pair_term
#print axioms WeilDefect.MasterReturn.LogCarrierTerminalImplication.coefficient_bound
#print axioms WeilDefect.MasterReturn.LogCarrierTerminalImplication.pairing_bound
#print axioms WeilDefect.MasterReturn.LogCarrierTerminalImplication.mellin_witness
#print axioms WeilDefect.MasterReturn.LogCarrierTerminalImplication.coefficient_zero_of_nonneg
#print axioms WeilDefect.MasterReturn.LogCarrierTerminalImplication.displacement_zero_of_nonneg
#print axioms WeilDefect.MasterReturn.LogCarrierTerminalImplication.strip_zero_on_line
#print axioms WeilDefect.MasterReturn.LogCarrierTerminalImplication.nontrivial_zero_in_strip
#print axioms WeilDefect.MasterReturn.LogCarrierTerminalImplication.rh_of_nonneg
#print axioms WeilDefect.MasterReturn.LogCarrierTerminalImplication.terminal_of_neutral_exclusion
#print axioms WeilDefect.MasterReturn.LogCarrierTerminalImplication.nonneg_of_rh
#print axioms WeilDefect.MasterReturn.LogCarrierTerminalImplication.neutral_exclusion_of_nonneg
#print axioms WeilDefect.MasterReturn.LogCarrierTerminalImplication.neutral_exclusion_iff_rh
#print axioms WeilDefect.MasterReturn.LogCarrierTerminalImplication.global_nonneg_iff_rh
