import CrInt.IndexBound
import CrInt.Cert.Sound
import CrInt.Terminal.EvenData
import CrInt.Terminal.OddData

/-!
# CR-INT: negative index at most 202 (conditional)

The R4.32 sec. 3 argument, assembled over the two reflection parities.

Everything analytic enters as a **named hypothesis**, a field of
`ParityInputs` or `ParitySplit`; nothing is an axiom.  The terminal matrices are
the exact rational matrices of the archived R4.29 (even) and R3.3b (odd)
terminal comparisons, positive definite by the kernel-checked certificates
`CrInt.Terminal.Even.cert_check` (5 pivots) and `CrInt.Terminal.Odd.cert_check`
(33 pivots).

Standing: conditional.  This proves `index ≤ 202` from the named hypotheses;
it does not prove those hypotheses (the signed Weil identity on the pole-null
core, the AP/AQ/AW/AY lower comparison, BK's β, the BO/BQ lift construction and
the FFT/shift transport enclosures), and it says nothing about positivity or RH.
-/

namespace CrInt

open Module

/-- Terminal matrices (exact rationals, cast to `ℝ`). -/
noncomputable def Leven : Fin 5 → Fin 5 → ℝ := Cert.Lmat Terminal.Even.cert 5
noncomputable def Lodd : Fin 33 → Fin 33 → ℝ := Cert.Lmat Terminal.Odd.cert 33

theorem Leven_posDef (z : Fin 5 → ℝ) (hz : z ≠ 0) : 0 < quadForm Leven z :=
  Cert.quadForm_Lmat_pos _ Terminal.Even.cert_check Terminal.Even.cert_n z hz

theorem Lodd_posDef (z : Fin 33 → ℝ) (hz : z ≠ 0) : 0 < quadForm Lodd z :=
  Cert.quadForm_Lmat_pos _ Terminal.Odd.cert_check Terminal.Odd.cert_n z hz

/-- Analytic inputs for one parity, as named hypotheses.

* `q` — the signed Weil form on the parity's pole-null form domain `V`.
* `F` — the `d` exceptional functionals `F⋆` (BK); `C = ker F`.
* `W` — the `n`-column terminal lift `W = W₀ Q + U_c X` (BO/BQ).
* `lift_rank` — `F⋆ W` has rank `n` (BO normalisation, Q Gram defect < 1, `F⋆ U_c = 0`).
* `terminal_transport` — the R4.32 sec. 3 completed square:
  `q (W z + h) ≥ zᵀ L z` for `h ∈ C`, with `L` the exact terminal matrix.  This
  carries the signed Weil identity, the AP/AQ/AW/AY lower comparison, BK's
  `β`, the continuous inverse, the action/tail budgets and the FFT/shift
  transport enclosures. -/
structure ParityInputs (V : Type*) [AddCommGroup V] [Module ℝ V] (d n : ℕ)
    (L : Fin n → Fin n → ℝ) where
  q : V → ℝ
  F : V →ₗ[ℝ] (Fin d → ℝ)
  W : (Fin n → ℝ) →ₗ[ℝ] V
  lift_rank : Function.Injective (F ∘ₗ W)
  terminal_transport : ∀ z h, F h = 0 → quadForm L z ≤ q (W z + h)

/-- One parity: negative index `≤ d - n`. -/
theorem ParityInputs.negativeRank_le {V : Type*} [AddCommGroup V] [Module ℝ V] {d n : ℕ}
    {L : Fin n → Fin n → ℝ} (P : ParityInputs V d n L) (hL : ∀ z, 0 ≤ quadForm L z)
    {k : ℕ} (hk : HasNegativeRank P.q k) : k + n ≤ d := by
  have := negativeRank_add_finrank_le P.q P.F P.W (quadForm L) P.lift_rank
    P.terminal_transport hL hk
  simpa [Module.finrank_fin_fun] using this

/-- Reflection parity, as a named hypothesis: the pole-null form domain splits
as even ⊕ odd and the Weil form is the sum of its parity restrictions
(`Γ`, `A` and the pole-null constraints preserve parity). -/
structure ParitySplit (V Ve Vo : Type*) [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Ve] [Module ℝ Ve] [AddCommGroup Vo] [Module ℝ Vo]
    (q : V → ℝ) (qe : Ve → ℝ) (qo : Vo → ℝ) where
  e : V ≃ₗ[ℝ] Ve × Vo
  q_split : ∀ v, q v = qe (e v).1 + qo (e v).2

/-- Even parity: `121 - 5 = 116`. -/
theorem even_negativeRank_le {Ve : Type*} [AddCommGroup Ve] [Module ℝ Ve]
    (P : ParityInputs Ve 121 5 Leven) {k : ℕ} (hk : HasNegativeRank P.q k) : k ≤ 116 := by
  have := P.negativeRank_le (fun z => Cert.quadForm_Lmat_nonneg _ Terminal.Even.cert_check
    Terminal.Even.cert_n z) hk
  omega

/-- Odd parity: `119 - 33 = 86`. -/
theorem odd_negativeRank_le {Vo : Type*} [AddCommGroup Vo] [Module ℝ Vo]
    (P : ParityInputs Vo 119 33 Lodd) {k : ℕ} (hk : HasNegativeRank P.q k) : k ≤ 86 := by
  have := P.negativeRank_le (fun z => Cert.quadForm_Lmat_nonneg _ Terminal.Odd.cert_check
    Terminal.Odd.cert_n z) hk
  omega

/-- **CR-INT, conditional.** Under the named analytic hypotheses, every negative
witness of the double-pole-null Weil form on `I = (-2, 2)` has rank at most
`(121 - 5) + (119 - 33) = 202`. -/
theorem crInt_negativeIndex_le_202
    {V Ve Vo : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Ve] [Module ℝ Ve] [AddCommGroup Vo] [Module ℝ Vo]
    (E : ParityInputs Ve 121 5 Leven) (O : ParityInputs Vo 119 33 Lodd)
    (q : V → ℝ) (split : ParitySplit V Ve Vo q E.q O.q)
    {k : ℕ} (hk : HasNegativeRank q k) : k ≤ 202 := by
  let Q : Ve × Vo → ℝ := fun p => E.q p.1 + O.q p.2
  have hkQ : HasNegativeRank Q k := HasNegativeRank.of_equiv split.e split.q_split hk
  let F : Ve × Vo →ₗ[ℝ] (Fin 121 → ℝ) × (Fin 119 → ℝ) := E.F.prodMap O.F
  let W : (Fin 5 → ℝ) × (Fin 33 → ℝ) →ₗ[ℝ] Ve × Vo := E.W.prodMap O.W
  let ℓ : (Fin 5 → ℝ) × (Fin 33 → ℝ) → ℝ := fun z => quadForm Leven z.1 + quadForm Lodd z.2
  have hW : Function.Injective (F ∘ₗ W) := by
    intro a b hab
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    simp only [F, W, LinearMap.comp_apply, LinearMap.prodMap_apply] at h1 h2
    exact Prod.ext (E.lift_rank h1) (O.lift_rank h2)
  have hlow : ∀ z h, F h = 0 → ℓ z ≤ Q (W z + h) := by
    intro z h hF
    have h1 : E.F h.1 = 0 := congrArg Prod.fst hF
    have h2 : O.F h.2 = 0 := congrArg Prod.snd hF
    simp only [Q, ℓ, W, LinearMap.prodMap_apply, Prod.fst_add, Prod.snd_add]
    exact add_le_add (E.terminal_transport z.1 h.1 h1) (O.terminal_transport z.2 h.2 h2)
  have hℓ : ∀ z, 0 ≤ ℓ z := fun z => add_nonneg
    (Cert.quadForm_Lmat_nonneg _ Terminal.Even.cert_check Terminal.Even.cert_n z.1)
    (Cert.quadForm_Lmat_nonneg _ Terminal.Odd.cert_check Terminal.Odd.cert_n z.2)
  have := negativeRank_add_finrank_le Q F W ℓ hW hlow hℓ hkQ
  simp only [Module.finrank_prod, Module.finrank_fin_fun] at this
  omega

end CrInt
