import CrInt.Imports

/-!
# Basic notions for the CR-INT index bound

* `quadForm L z = ∑ i j, z i * L i j * z j` for a real `n × n` array `L`.
* `HasNegativeRank q k`: a rank-`k` negative witness for `q`, the real analogue
  of weil-lab's `WeilDefect.HasNegativeRank` (WD-T08): a linear map from `ℝᵏ`
  on whose nonzero vectors `q` is strictly negative.  The negative index of `q`
  is the supremum of such `k`; an upper bound on every such `k` is an upper
  bound on the negative index.
-/

namespace CrInt

open Module

/-- The quadratic form of a real `n × n` array. -/
def quadForm {n : ℕ} (L : Fin n → Fin n → ℝ) (z : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, z i * L i j * z j

/-- A rank-`k` negative witness for `q`. -/
def HasNegativeRank {V : Type*} [AddCommGroup V] [Module ℝ V] (q : V → ℝ) (k : ℕ) : Prop :=
  ∃ T : (Fin k → ℝ) →ₗ[ℝ] V, ∀ x, x ≠ 0 → q (T x) < 0

/-- Negative witnesses transport along a linear equivalence that intertwines the forms. -/
theorem HasNegativeRank.of_equiv {V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] {q : V → ℝ} {q' : V' → ℝ} (e : V ≃ₗ[ℝ] V')
    (hq : ∀ v, q v = q' (e v)) {k : ℕ} (hk : HasNegativeRank q k) :
    HasNegativeRank q' k := by
  obtain ⟨T, hT⟩ := hk
  refine ⟨e.toLinearMap ∘ₗ T, fun x hx => ?_⟩
  have h := hT x hx
  rw [hq] at h
  simpa using h

end CrInt
