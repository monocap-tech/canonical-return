import WeilDefect.MasterReturn.LogCarrierGammaMetric
import WeilDefect.External.Zeta23.Theorems.Thm_Zeta23_StirlingVert_digamma_stirling
import WeilDefect.External.Zeta23.Theorems.Thm_Zeta23_Stirling_differentiableAt_digamma
import Mathlib.Tactic

/-! RETURN109-G1: the bounded arithmetic remainder in the receiving metric.
The actual gamma bracket minus `log (2 + |r|)` is bounded: vertical Stirling
for `1 ≤ |r|` and continuity on `[-1, 1]`. The constant is not explicit, and
the coefficient-one gain inequality `LogGainBound` is neither proved nor
used. -/
namespace WeilDefect.MasterReturn.LogCarrierGammaRemainderBound

open WeilDefect.MasterRecon
open MeasureTheory Set
open LogCarrierGammaMetric
noncomputable section

def line (r : ℝ) : ℂ := 1 / 4 + Complex.I * (r : ℂ) / 2

theorem line_re (r : ℝ) : (line r).re = 1 / 4 := by simp [line]

theorem line_im (r : ℝ) : (line r).im = r / 2 := by simp [line]

theorem line_not_integer (r : ℝ) : line r ∈ Complex.integerComplement := by
  rw [Complex.mem_integerComplement_iff]
  rintro ⟨n, hn⟩
  have h := congrArg Complex.re hn
  rw [line_re] at h
  have hr : (n : ℝ) = 1 / 4 := by simpa using h
  have hi : 4 * n = (1 : ℤ) := by
    exact_mod_cast (show (4 : ℝ) * (n : ℝ) = 1 by linarith)
  omega

theorem gamma_eq (r : ℝ) :
    Zeta23.EF.gammaBracket r =
      (Complex.digamma (line r)).re - Real.log Real.pi := rfl

theorem gamma_continuous : Continuous Zeta23.EF.gammaBracket := by
  have hl : Continuous line := by
    unfold line
    fun_prop
  have hd : Continuous (fun r => Complex.digamma (line r)) := by
    apply continuous_iff_continuousAt.mpr
    intro r
    exact ContinuousAt.comp (g := Complex.digamma) (f := line)
      (Zeta23.Stirling.differentiableAt_digamma (line_not_integer r)).continuousAt
      hl.continuousAt
  have h : Zeta23.EF.gammaBracket = fun r =>
      (Complex.digamma (line r)).re - Real.log Real.pi := funext gamma_eq
  rw [h]
  exact (Complex.continuous_re.comp hd).sub continuous_const

def tailBudget : ℝ := 12 + 1 + Real.log 6 + |Real.log Real.pi|

theorem tail_bound (r : ℝ) (hr : 1 ≤ |r|) :
    |Zeta23.EF.gammaBracket r - Real.log (2 + |r|)| ≤ tailBudget := by
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = line r := ⟨_, rfl⟩
  have hre : w.re = 1 / 4 := by rw [hw]; exact line_re r
  have him : w.im = r / 2 := by rw [hw]; exact line_im r
  have habs : |w.im| = |r| / 2 := by rw [him, abs_div, abs_two]
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, abs_zero] at hr
    linarith
  have hst := Zeta23.StirlingVert.digamma_stirling (w := w)
    (by rw [hre]; norm_num) (by rw [habs]; linarith)
  have h12 : 3 / w.im ^ 2 ≤ 12 := by
    have hs : (1 : ℝ) ≤ r ^ 2 := by
      rw [← sq_abs]
      nlinarith
    have hp : 0 < (r / 2) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hr0 two_ne_zero)
    rw [him, div_le_iff₀ hp]
    nlinarith
  have hlow : |r| / 2 ≤ ‖w‖ := habs ▸ Complex.abs_im_le_norm w
  have hup : ‖w‖ ≤ (2 + |r|) / 2 := by
    have h := Complex.norm_le_abs_re_add_abs_im w
    rw [hre, habs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h
    linarith
  have hpos : 0 < ‖w‖ := lt_of_lt_of_le (by linarith) hlow
  have hhalf : ‖(1 / 2 : ℂ) / w‖ ≤ 1 := by
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [norm_div, div_le_one hpos, h2]
    linarith
  have hlog : |Real.log ‖w‖ - Real.log (2 + |r|)| ≤ Real.log 6 := by
    have hp : 0 < 2 + |r| := by positivity
    have hA : Real.log ‖w‖ ≤ Real.log (2 + |r|) :=
      Real.log_le_log hpos (by linarith)
    have hB : Real.log (2 + |r|) ≤ Real.log (6 * ‖w‖) :=
      Real.log_le_log hp (by linarith)
    rw [Real.log_mul (by norm_num : (6 : ℝ) ≠ 0) hpos.ne'] at hB
    have h6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
    rw [abs_le]
    constructor <;> linarith
  have herr : |(Complex.digamma w).re - Real.log ‖w‖ + ((1 / 2 : ℂ) / w).re| ≤ 12 := by
    have h := (Complex.abs_re_le_norm
      (Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w)).trans (hst.trans h12)
    rwa [Complex.add_re, Complex.sub_re, Complex.log_re] at h
  have hhr : |((1 / 2 : ℂ) / w).re| ≤ 1 := (Complex.abs_re_le_norm _).trans hhalf
  rw [gamma_eq, ← hw]
  unfold tailBudget
  obtain ⟨a1, a2⟩ := abs_le.mp herr
  obtain ⟨b1, b2⟩ := abs_le.mp hhr
  obtain ⟨c1, c2⟩ := abs_le.mp hlog
  have d1 := le_abs_self (Real.log Real.pi)
  have d2 := neg_abs_le (Real.log Real.pi)
  rw [abs_le]
  constructor <;> linarith

theorem gamma_log_bounded :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r : ℝ, |Zeta23.EF.gammaBracket r - Real.log (2 + |r|)| ≤ C := by
  have hc : Continuous
      (fun r : ℝ => Zeta23.EF.gammaBracket r - Real.log (2 + |r|)) := by
    apply gamma_continuous.sub
    apply Continuous.log (by fun_prop)
    intro r
    have h : 0 < 2 + |r| := by positivity
    exact h.ne'
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max M tailBudget, ?_, ?_⟩
  · have h : 0 ≤ tailBudget := by
      unfold tailBudget
      linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 6),
        abs_nonneg (Real.log Real.pi)]
    exact h.trans (le_max_right _ _)
  · intro r
    rcases le_or_gt |r| 1 with h | h
    · have hr := hM r (abs_le.mp h)
      rw [Real.norm_eq_abs] at hr
      exact hr.trans (le_max_left _ _)
    · exact (tail_bound r h.le).trans (le_max_right _ _)

theorem gammaRemainder_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, ‖gammaRemainder u‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := gamma_log_bounded
  refine ⟨C, hC, fun u => ?_⟩
  rw [gammaRemainder, Complex.norm_real, Real.norm_eq_abs]
  exact h (2 * Real.pi * u)

theorem gammaRemainder_measurable : Measurable gammaRemainder := by
  unfold gammaRemainder
  exact (Complex.continuous_ofReal.comp
    ((gamma_continuous.comp
      (by fun_prop : Continuous (fun u : ℝ => 2 * Real.pi * u))).sub
      V08I.logWeight_continuous)).measurable

end
end WeilDefect.MasterReturn.LogCarrierGammaRemainderBound

#print axioms WeilDefect.MasterReturn.LogCarrierGammaRemainderBound.line_re
#print axioms WeilDefect.MasterReturn.LogCarrierGammaRemainderBound.line_im
#print axioms WeilDefect.MasterReturn.LogCarrierGammaRemainderBound.line_not_integer
#print axioms WeilDefect.MasterReturn.LogCarrierGammaRemainderBound.gamma_eq
#print axioms WeilDefect.MasterReturn.LogCarrierGammaRemainderBound.gamma_continuous
#print axioms WeilDefect.MasterReturn.LogCarrierGammaRemainderBound.tail_bound
#print axioms WeilDefect.MasterReturn.LogCarrierGammaRemainderBound.gamma_log_bounded
#print axioms WeilDefect.MasterReturn.LogCarrierGammaRemainderBound.gammaRemainder_bounded
#print axioms WeilDefect.MasterReturn.LogCarrierGammaRemainderBound.gammaRemainder_measurable
