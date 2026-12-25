import Mathlib
import NativePivotCoordinate

/-!
# CR-ALP-046/049 pivoted low basis (abstract form)

Source: `src/audits/cr_alp_046_full_finite.py`, function `build`, and
`src/audits/cr_alp_049_trial_inverse.py`.

046 first projects each low mode off the pole, `Πe_j = e_j - (c_j/B) b`, then
applies the congruence `convert`: for `j ≠ k`, `w_j = Πe_j - (c_j/c_k) Πe_k`, and
`u_k = Πe_k`. The saved block order is `ids = [k+2, k+4, ..., k]`, so the pivot
mode `k` is the LAST coordinate. The 049 matrix `V` gives trial coefficients in
this basis: column `p` is the vector `∑_q V[q,p] • (basis vector of ids[q])`.
The AQ2 producer applies the same recipe to `Vt = V·perm·LDL`.

This file proves, over any real module:
* `pivotVec_of_proj`: the pivot basis equals the 046 `convert` of projected modes;
* `physicalColumn_eq_sum`: the AQ2 coefficient recipe (`adjusted`, `sourcePole`)
  assembles exactly `∑ x_i • pivotVec_i`;
* `pivotVec_moment_null`: every basis vector is pole-null;
* `transformed_column`: the `Vt = V·perm·LDL` column is the LDL combination of
  permuted 049 columns;
* `source_order_column`, `source_index`: the 046 saved order is `finRotate`.
No numerical value, Gram matrix, PSD or `Checks` claim is made here.
-/

namespace CRALP.NativePivotBasis

open Finset CRALP.NativePivotCoordinate

variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- 046/049 pivoted, pole-null low basis vector. -/
noncomputable def pivotVec (basis : Fin n → E) (pole : E) (c : Fin n → ℝ) (p : Fin n)
    (B : ℝ) (i : Fin n) : E :=
  if i = p then basis p - (c p / B) • pole else basis i - (c i / c p) • basis p

/-- 046 projected mode `Πe_i = e_i - (c_i/B) b`. -/
noncomputable def projVec (basis : Fin n → E) (pole : E) (c : Fin n → ℝ) (B : ℝ)
    (i : Fin n) : E :=
  basis i - (c i / B) • pole

theorem pivotVec_of_proj (basis : Fin n → E) (pole : E) (c : Fin n → ℝ) (p : Fin n)
    (B : ℝ) (hc : c p ≠ 0) (i : Fin n) :
    pivotVec basis pole c p B i =
      if i = p then projVec basis pole c B p
      else projVec basis pole c B i - (c i / c p) • projVec basis pole c B p := by
  unfold pivotVec projVec
  split_ifs with h
  · rfl
  · have e : c i / c p * (c p / B) = c i / B := by
      rw [div_mul_div_comm, mul_comm (c p) B, ← div_mul_div_comm, div_self hc, mul_one]
    rw [smul_sub, smul_smul, e]
    abel

theorem pivotVec_moment_null (basis : Fin n → E) (pole : E) (moment : E →ₗ[ℝ] ℝ)
    (c : Fin n → ℝ) (p : Fin n) (B : ℝ) (hc : c p ≠ 0) (hB : B ≠ 0)
    (h_basis : ∀ i, moment (basis i) = c i) (h_pole : moment pole = B) (i : Fin n) :
    moment (pivotVec basis pole c p B i) = 0 := by
  unfold pivotVec
  split_ifs with h
  · rw [map_sub, map_smul, h_basis, h_pole, smul_eq_mul, div_mul_cancel₀ _ hB, sub_self]
  · rw [map_sub, map_smul, h_basis, h_basis, smul_eq_mul, div_mul_cancel₀ _ hc, sub_self]

theorem physicalColumn_eq_sum (basis : Fin n → E) (pole : E) (x c : Fin n → ℝ)
    (p : Fin n) (B : ℝ) :
    physicalColumn basis pole x c p B = ∑ i, x i • pivotVec basis pole c p B i := by
  have hset :
      (Finset.univ : Finset (Fin n)).filter (· ≠ p) = Finset.univ.erase p := by
    ext i
    simp
  have hL : (∑ i, adjusted x c p i • basis i)
      = (∑ i, x i • basis i) - (otherMoment x c p / c p) • basis p := by
    have h1 : ∀ i, adjusted x c p i • basis i
        = x i • basis i - (if i = p then (otherMoment x c p / c p) • basis i else 0) := by
      intro i
      unfold adjusted
      split_ifs with h
      · rw [sub_smul]
      · rw [sub_zero]
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp
  have hR : (∑ i, x i • pivotVec basis pole c p B i)
      = (∑ i, x i • basis i) - (∑ i ∈ Finset.univ.erase p, x i * (c i / c p)) • basis p
        - (x p * (c p / B)) • pole := by
    rw [← Finset.add_sum_erase Finset.univ (fun i => x i • pivotVec basis pole c p B i)
        (Finset.mem_univ p),
      ← Finset.add_sum_erase Finset.univ (fun i => x i • basis i) (Finset.mem_univ p)]
    have h2 : ∀ i ∈ (Finset.univ : Finset (Fin n)).erase p,
        x i • pivotVec basis pole c p B i = x i • basis i - (x i * (c i / c p)) • basis p := by
      intro i hi
      rw [pivotVec, if_neg (Finset.ne_of_mem_erase hi), smul_sub, smul_smul]
    rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib, ← Finset.sum_smul]
    have h3 : x p • pivotVec basis pole c p B p = x p • basis p - (x p * (c p / B)) • pole := by
      rw [pivotVec, if_pos rfl, smul_sub, smul_smul]
    rw [h3]
    abel
  have hS : otherMoment x c p / c p = ∑ i ∈ Finset.univ.erase p, x i * (c i / c p) := by
    unfold otherMoment
    rw [hset, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hP : sourcePole x c p B = -(x p * (c p / B)) := by
    unfold sourcePole
    ring
  unfold physicalColumn
  rw [hL, hR, hS, hP, neg_smul]
  abel

/-- The AQ2 transformed column `Vt[·,j] = ∑_l V[·,σ l] * L[l,j]` assembles the
    `L`-combination of the permuted 049 columns. -/
theorem transformed_column (basis : Fin n → E) (pole : E) (c : Fin n → ℝ) (p : Fin n)
    (B : ℝ) (V L : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    physicalColumn basis pole (fun i => ∑ l, V i (σ l) * L l j) c p B
      = ∑ l, L l j • physicalColumn basis pole (fun i => V i (σ l)) c p B := by
  simp only [physicalColumn_eq_sum, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]

/-- 046 saved order: source position `q` carries frame index `finRotate q`. -/
theorem source_index (m : ℕ) (q : Fin (m + 1)) :
    ((finRotate (m + 1) q : Fin (m + 1)) : ℕ) = if (q : ℕ) = m then 0 else (q : ℕ) + 1 := by
  by_cases h : q = Fin.last m
  · subst h
    simp [finRotate_last]
  · have hq : (q : ℕ) ≠ m := fun h' => h (Fin.ext (by simp [h']))
    rw [coe_finRotate_of_ne_last h, if_neg hq]

/-- A 049 column in saved source order is the AQ2 column of its frame-order
    coefficients, with the pivot at frame index `0`. -/
theorem source_order_column (m : ℕ) (basis : Fin (m + 1) → E) (pole : E)
    (c : Fin (m + 1) → ℝ) (B : ℝ) (x : Fin (m + 1) → ℝ) :
    physicalColumn basis pole (x ∘ (finRotate (m + 1)).symm) c 0 B
      = ∑ q, x q • pivotVec basis pole c 0 B (finRotate (m + 1) q) := by
  rw [physicalColumn_eq_sum, ← Equiv.sum_comp (finRotate (m + 1))]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

#print axioms CRALP.NativePivotBasis.pivotVec_of_proj
#print axioms CRALP.NativePivotBasis.pivotVec_moment_null
#print axioms CRALP.NativePivotBasis.physicalColumn_eq_sum
#print axioms CRALP.NativePivotBasis.transformed_column
#print axioms CRALP.NativePivotBasis.source_index
#print axioms CRALP.NativePivotBasis.source_order_column

end CRALP.NativePivotBasis
