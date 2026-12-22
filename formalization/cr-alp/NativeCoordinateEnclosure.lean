import Mathlib

/-!
# AP3/AQ2: source-faithful finite-coordinate enclosure transport

The original CR-ALP-049 V is a rational *trial* matrix. It is not assumed
equal to physical pairings with Short.projEl. Instead, the producer's
permutation/LDL map transports independently justified entrywise errors.

No physical-source attachment, special-function bound, or PSD is proved here.
-/

namespace CRALP.NativeCoordinateEnclosure

open Finset

variable {n : ℕ}

/-- AQ2's exact algebraic low-coordinate transformation. -/
def transform (raw : Fin n → ℝ) (perm : Equiv.Perm (Fin n))
    (L : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : ℝ :=
  ∑ k : Fin n, raw (perm k) * L k j

/-- An entrywise raw-column enclosure transports through permutation and LDL
    with the exact columnwise absolute-value amplification. -/
theorem transform_error_le
    (physical rational radius : Fin n → ℝ)
    (perm : Equiv.Perm (Fin n))
    (L : Matrix (Fin n) (Fin n) ℝ)
    (hraw : ∀ p, |physical p - rational p| ≤ radius p)
    (j : Fin n) :
    |transform physical perm L j - transform rational perm L j|
      ≤ ∑ k : Fin n, radius (perm k) * |L k j| := by
  have hsub :
      transform physical perm L j - transform rational perm L j =
        ∑ k : Fin n, (physical (perm k) - rational (perm k)) * L k j := by
    unfold transform
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hsub]
  calc
    |∑ k : Fin n, (physical (perm k) - rational (perm k)) * L k j|
        ≤ ∑ k : Fin n, |(physical (perm k) - rational (perm k)) * L k j| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin n, |physical (perm k) - rational (perm k)| * |L k j| := by
      simp only [abs_mul]
    _ ≤ ∑ k : Fin n, radius (perm k) * |L k j| := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_right (hraw (perm k)) (abs_nonneg _)

/-- A symmetric error enclosure yields both directed inequalities. -/
theorem transform_interval
    (physical rational radius : Fin n → ℝ)
    (perm : Equiv.Perm (Fin n))
    (L : Matrix (Fin n) (Fin n) ℝ)
    (hraw : ∀ p, |physical p - rational p| ≤ radius p)
    (j : Fin n) :
    transform rational perm L j -
        (∑ k : Fin n, radius (perm k) * |L k j|) ≤
          transform physical perm L j ∧
    transform physical perm L j ≤
        transform rational perm L j +
          (∑ k : Fin n, radius (perm k) * |L k j|) := by
  have h := transform_error_le physical rational radius perm L hraw j
  constructor <;> dsimp at * <;> (first | exact (abs_le.mp h).1 |> (by linarith) | linarith [abs_le.mp h])

#print axioms CRALP.NativeCoordinateEnclosure.transform_error_le
#print axioms CRALP.NativeCoordinateEnclosure.transform_interval
