import CrInt.Basic

/-!
# The R4.32 sec. 3 codimension argument

Abstract form of the step from the exceptional dimension `d` to the bound
`d - n`.  Let `F : V → D` collect the `d = finrank D` exceptional functionals
(`C = ker F` is the constrained space) and let `W : Z → V` be the terminal lift
with `n = finrank Z` columns.  If `F ∘ W` is injective (the lift has rank `n`)
and `q (W z + h) ≥ ℓ z ≥ 0` for every `z` and every `h ∈ C`, then `q` is
nonnegative on `C + range W`, a subspace of codimension `d - n`, so every
negative witness has rank at most `d - n`.

No finite dimensionality of `V` and no structure of `q` is needed: a
negative witness `T` injects into `D ⧸ range (F ∘ W)` via `F`.
-/

namespace CrInt

open Module

/-- **Codimension bound.** A negative witness of rank `k` satisfies
`k + finrank Z ≤ finrank D`. -/
theorem negativeRank_add_finrank_le
    {V D Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    (q : V → ℝ) (F : V →ₗ[ℝ] D) (W : Z →ₗ[ℝ] V) (ℓ : Z → ℝ)
    (hW : Function.Injective (F ∘ₗ W))
    (hlow : ∀ z h, F h = 0 → ℓ z ≤ q (W z + h))
    (hℓ : ∀ z, 0 ≤ ℓ z)
    {k : ℕ} (hk : HasNegativeRank q k) :
    k + finrank ℝ Z ≤ finrank ℝ D := by
  obtain ⟨T, hT⟩ := hk
  set N : Submodule ℝ D := LinearMap.range (F ∘ₗ W) with hNdef
  let Φ : (Fin k → ℝ) →ₗ[ℝ] D ⧸ N := N.mkQ ∘ₗ F ∘ₗ T
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hne
    have hx' : N.mkQ (F (T x)) = 0 := hx
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx'
    obtain ⟨z, hz⟩ := LinearMap.mem_range.mp hx'
    rw [LinearMap.comp_apply] at hz
    have hFh : F (T x - W z) = 0 := by rw [map_sub, hz, sub_self]
    have h1 := hlow z (T x - W z) hFh
    rw [add_sub_cancel] at h1
    have h2 := hT x hne
    linarith [hℓ z]
  have hdim := LinearMap.finrank_le_finrank_of_injective hΦ
  have hq := Submodule.finrank_quotient_add_finrank N
  have hN : finrank ℝ N = finrank ℝ Z := LinearMap.finrank_range_of_inj hW
  rw [Module.finrank_fin_fun] at hdim
  omega

/-- The same bound in subtraction form. -/
theorem negativeRank_le_sub
    {V D Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    (q : V → ℝ) (F : V →ₗ[ℝ] D) (W : Z →ₗ[ℝ] V) (ℓ : Z → ℝ)
    (hW : Function.Injective (F ∘ₗ W))
    (hlow : ∀ z h, F h = 0 → ℓ z ≤ q (W z + h))
    (hℓ : ∀ z, 0 ≤ ℓ z)
    {k : ℕ} (hk : HasNegativeRank q k) :
    k ≤ finrank ℝ D - finrank ℝ Z := by
  have := negativeRank_add_finrank_le q F W ℓ hW hlow hℓ hk
  omega

/-!
## R4.32 sec. 2: coercivity on the constrained space

With `t f = ‖T⋆ f‖²` and `dD f = ⟨Dfull f, f⟩`, the inherited lower comparison
`q f ≥ (dD f - t f) / 2` and the Cauchy–Schwarz form of BK's inverse
comparator, `t f ^ 2 ≤ dD f * β * t f` on `C`, give `q f ≥ μ dD f` whenever
`β ≤ 1 - 2μ`.  (The archived margins are `μ = 17/10000` even, `53/10000` odd.)
-/

theorem coercive_of_comparison {V : Type*} (C : Set V) (q dD t : V → ℝ) (β μ : ℝ)
    (hlower : ∀ f ∈ C, (dD f - t f) / 2 ≤ q f)
    (ht : ∀ f, 0 ≤ t f) (hD : ∀ f, 0 ≤ dD f)
    (hBK : ∀ f ∈ C, t f ^ 2 ≤ dD f * β * t f)
    (hβ : 0 ≤ β) (hμ : β ≤ 1 - 2 * μ) :
    ∀ f ∈ C, μ * dD f ≤ q f := by
  intro f hf
  have hl := hlower f hf
  have hDf := hD f
  have htf := ht f
  rcases eq_or_lt_of_le htf with h0 | hpos
  · rw [← h0] at hl
    nlinarith
  · have hb := hBK f hf
    have htle : t f ≤ dD f * β := by
      by_contra hcon
      push Not at hcon
      nlinarith
    nlinarith
end CrInt
