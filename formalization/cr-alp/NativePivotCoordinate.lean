import Mathlib

/-!
# CR-ALP AP3/AQ2 pivot-coordinate normalization

The AQ2 producer (cr_alp_123aq2_frozen_response_audit.py) constructs each
low-column from the rational Vt coefficients. For the parity pivot k it
sets d[k] -= ∑_{i ≠ k} d[i]*c[i]/c[k] and fb = -Vt[k]*c[k]/B.

This module checks the exact moment-null identity for that coordinate
recipe in its original order. It does NOT identify these formal scalars
with physical integrals, and does NOT prove a Short.Frame attachment.
-/

namespace CRALP.NativePivotCoordinate

open Finset

variable {n : ℕ}

def otherMoment (x c : Fin n → ℝ) (pivot : Fin n) : ℝ :=
  ∑ i ∈ Finset.univ.filter (· ≠ pivot), x i * c i

noncomputable def adjusted (x c : Fin n → ℝ) (pivot : Fin n) : Fin n → ℝ :=
  fun i => if i = pivot then x i - otherMoment x c pivot / c pivot else x i

noncomputable def sourcePole (x c : Fin n → ℝ) (pivot : Fin n) (B : ℝ) : ℝ :=
  -(x pivot * c pivot) / B

theorem weighted_adjusted
    (x c : Fin n → ℝ) (pivot : Fin n) (hc : c pivot ≠ 0) :
    (∑ i, adjusted x c pivot i * c i) = x pivot * c pivot := by
  let S := otherMoment x c pivot
  have hsplit :
      (∑ i : Fin n, adjusted x c pivot i * c i)
        = adjusted x c pivot pivot * c pivot
          + ∑ i ∈ Finset.univ.filter (· ≠ pivot), adjusted x c pivot i * c i := by
    have hset :
        (Finset.univ : Finset (Fin n)).erase pivot =
          Finset.univ.filter (· ≠ pivot) := by
      ext i
      simp
    have hs := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
      (fun i => adjusted x c pivot i * c i) (Finset.mem_univ pivot)
    rw [hset] at hs
    calc
      (∑ i : Fin n, adjusted x c pivot i * c i) =
          (∑ i ∈ Finset.univ.filter (· ≠ pivot), adjusted x c pivot i * c i)
            + adjusted x c pivot pivot * c pivot := hs.symm
      _ = _ := by ring
  have hrest :
      (∑ i ∈ Finset.univ.filter (· ≠ pivot), adjusted x c pivot i * c i)
        = S := by
    dsimp [S, otherMoment]
    apply Finset.sum_congr rfl
    intro i hi
    have hip : i ≠ pivot := (Finset.mem_filter.mp hi).2
    simp [adjusted, hip]
  rw [hsplit, hrest]
  simp only [adjusted, ite_true]
  dsimp [S]
  field_simp
  ring

theorem aq2_pivot_moment_null
    (x c : Fin n → ℝ) (pivot : Fin n) (B : ℝ)
    (hc : c pivot ≠ 0) (hB : B ≠ 0) :
    (∑ i, adjusted x c pivot i * c i)
       + sourcePole x c pivot B * B = 0 := by
  rw [weighted_adjusted x c pivot hc]
  unfold sourcePole
  field_simp
  ring


/-- Abstract, *typed* physical-column assembly. To instantiate this with
    Short.Frame, use E = paritySub D F.s, basis = Short.lowEl F,
    pole = Short.poleEl F, and moment = Short.m F. This module does not
    assert the missing upstream physical-mode/data identifications. -/
noncomputable def physicalColumn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (basis : Fin n → E) (pole : E) (x c : Fin n → ℝ)
    (pivot : Fin n) (B : ℝ) : E :=
  (∑ i, adjusted x c pivot i • basis i) + sourcePole x c pivot B • pole

/-- Linear physical moment vanishes for the exact AQ2 pivot/pole recipe,
    provided the physical moment of every basis column and pole equals
    the source c and B. This isolates the first actual attachment
    assumptions without treating 049 trial rationals as physical rows. -/
theorem physicalColumn_moment_null
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (basis : Fin n → E) (pole : E) (moment : E →ₗ[ℝ] ℝ)
    (x c : Fin n → ℝ) (pivot : Fin n) (B : ℝ)
    (hc : c pivot ≠ 0) (hB : B ≠ 0)
    (h_basis : ∀ i, moment (basis i) = c i)
    (h_pole : moment pole = B) :
    moment (physicalColumn basis pole x c pivot B) = 0 := by
  unfold physicalColumn
  rw [map_add, map_sum, map_smul, h_pole]
  simp only [map_smul, smul_eq_mul, h_basis]
  exact aq2_pivot_moment_null x c pivot B hc hB

#print axioms CRALP.NativePivotCoordinate.weighted_adjusted
#print axioms CRALP.NativePivotCoordinate.aq2_pivot_moment_null
#print axioms CRALP.NativePivotCoordinate.physicalColumn_moment_null
