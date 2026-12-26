import ConstPi
import ResolventEnclosure

/-!
# Frequency boxes `v_j` and the resolvent series at the frequencies

`v_j = π j / (2a) = 5 π j / 11` (`GammaSine.v`). The π box is the accepted
`CRALP.ConstPi.actual` (Machin formula, custody
`cr-alp-lean-03b2b1-constant-traces/run-46099447047-attempt-1`, pinned by its
SHA256SUMS). For every `j`, `vBox j` encloses `v_j` and has a nonnegative lower
end, so `ResolventEnclosure.es_encl` / `e2s_encl` apply at every frequency.
No box is evaluated numerically here.
-/

namespace CRALP.FrequencyBoxes

open CRALP.GridTrace CRALP.DirectedEvaluation CRALP.DirectedInterval CRALP.ResolventEnclosure

def piBox : Grid := ⟨CRALP.ConstPi.L, CRALP.ConstPi.U⟩

theorem piBox_encl : Encl piBox Real.pi := CRALP.ConstPi.actual

theorem piBox_lo_pos : 0 < piBox.lo := by
  show 0 < CRALP.ConstPi.L
  unfold CRALP.ConstPi.L
  decide

def vBox (j : ℕ) : Grid := gdiv (gmul (point (5 * (j : ℤ))) piBox) (point 11)

theorem point11_pos : 0 < (point 11).lo ∧ 0 < (point 11).hi := by
  have h : (0 : ℤ) < 11 * logScale := mul_pos (by norm_num) scalePos
  exact ⟨h, h⟩

theorem vBox_encl (j : ℕ) : Encl (vBox j) (CRALP.GammaSine.v j) := by
  have h := gdivSound (gmulSound (pointSound (5 * (j : ℤ))) piBox_encl) (pointSound 11)
    point11_pos
  have e : ((5 * (j : ℤ) : ℤ) : ℝ) * Real.pi / ((11 : ℤ) : ℝ) = CRALP.GammaSine.v j := by
    unfold CRALP.GammaSine.v CRALP.Assembly.a
    push_cast
    ring
  rw [e] at h
  exact h

theorem vBox_lo_nonneg (j : ℕ) : 0 ≤ (vBox j).lo := by
  have hA := gmulSound (pointSound (5 * (j : ℤ))) piBox_encl
  have hp : (0 : ℤ) ≤ 5 * (j : ℤ) * logScale := mul_nonneg (by positivity) scalePos.le
  have hL : 0 ≤ piBox.lo := piBox_lo_pos.le
  have hU : 0 ≤ piBox.hi := hL.trans (encl_le piBox_encl)
  have hAlo : 0 ≤ (gmul (point (5 * (j : ℤ))) piBox).lo := by
    show 0 ≤ fl (lo4 ((5 * (j : ℤ) * logScale) * piBox.lo) ((5 * (j : ℤ) * logScale) * piBox.hi)
      ((5 * (j : ℤ) * logScale) * piBox.lo) ((5 * (j : ℤ) * logScale) * piBox.hi)) logScale
    unfold fl lo4
    exact Int.ediv_nonneg (le_min (le_min (mul_nonneg hp hL) (mul_nonneg hp hU))
      (le_min (mul_nonneg hp hL) (mul_nonneg hp hU))) scalePos.le
  have hAhi : 0 ≤ (gmul (point (5 * (j : ℤ))) piBox).hi := hAlo.trans (encl_le hA)
  have hb : 0 ≤ (point 11).lo := point11_pos.1.le
  have hb' : 0 ≤ (point 11).hi := point11_pos.2.le
  unfold vBox gdiv
  dsimp only
  unfold lo4 fl
  exact le_min
    (le_min (Int.ediv_nonneg (mul_nonneg hAlo scalePos.le) hb)
      (Int.ediv_nonneg (mul_nonneg hAlo scalePos.le) hb'))
    (le_min (Int.ediv_nonneg (mul_nonneg hAhi scalePos.le) hb)
      (Int.ediv_nonneg (mul_nonneg hAhi scalePos.le) hb'))

/-- `Es` at every frequency. -/
theorem es_at (j : ℕ) :
    Encl (esBox (vBox j)) (CRALP.GammaEntries.Es (CRALP.GammaSine.v j)) :=
  es_encl (vBox_encl j) (vBox_lo_nonneg j)

/-- `E2s` at every frequency. -/
theorem e2s_at (j : ℕ) :
    Encl (e2sBox (vBox j)) (CRALP.GammaEntries.E2s (CRALP.GammaSine.v j)) :=
  e2s_encl (vBox_encl j) (vBox_lo_nonneg j)

/-- Kernel smoke test: the first frequency box evaluates and is ordered. -/
theorem vBox_one_ordered : (vBox 1).lo ≤ (vBox 1).hi := by decide

#print axioms CRALP.FrequencyBoxes.piBox_encl
#print axioms CRALP.FrequencyBoxes.vBox_encl
#print axioms CRALP.FrequencyBoxes.vBox_lo_nonneg
#print axioms CRALP.FrequencyBoxes.es_at
#print axioms CRALP.FrequencyBoxes.e2s_at
#print axioms CRALP.FrequencyBoxes.vBox_one_ordered

end CRALP.FrequencyBoxes
