import Mathlib
import Receiver

/-! Conditional assembly of the CR-ALP fixed-collar statement (a = 11/10).

The final theorem here is CONDITIONAL. Everything not proved in Lean is a field of the
structure `Unproven`. It does not satisfy the final gate item, which forbids such
hypotheses. Its purpose is to check that the pieces of the classical argument fit together.

Part 1 proves the algebra of one parity sector over an abstract real vector space.
Part 2 states the literal signed form and the log domain for real functions and derives
coercivity from the hypotheses. -/

namespace CRALP.Assembly

/-! ## Part 1: one parity sector -/

theorem two_var_min {k x y s t : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    -((x^2 + y^2 + 2*k*x*y) / (1 - k^2)) ≤ s^2 + t^2 - 2*k*s*t - 2*x*s - 2*y*t := by
  have h : 0 < 1 - k^2 := by nlinarith
  rw [← neg_div, div_le_iff₀ h]
  nlinarith [mul_nonneg h.le (sq_nonneg (s - k*t - x)),
    sq_nonneg ((1 - k^2)*t - (y + k*x))]

/-- The objects of one parity sector. `B` is the signed form, `C` the comparator on the tail,
`N` the squared Hilbert norm, `m` the pole moment, `V` the finite frame, `M` the frozen
response, `T` the tail, `Hm` the certified lower matrix, `f0` and `qhat` the frozen pole
trial, `U` and `β` the two residual ceilings. -/
structure Sector (X : Type*) [AddCommGroup X] [Module ℝ X] where
  B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ
  C : X →ₗ[ℝ] X →ₗ[ℝ] ℝ
  N : X → ℝ
  m : X →ₗ[ℝ] ℝ
  n : ℕ
  V : (Fin n → ℝ) →ₗ[ℝ] X
  M : (Fin n → ℝ) →ₗ[ℝ] X
  T : Submodule ℝ X
  Hm : (Fin n → ℝ) → ℝ
  f0 : X
  qhat : X
  U : ℝ
  β : ℝ

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Value of the comparator-corrected pole trial. -/
def Sector.E (S : Sector X) : ℝ :=
  S.B S.f0 S.f0 + 2 * S.B S.f0 S.qhat + S.C S.qhat S.qhat

/-- Everything a sector must satisfy. -/
structure Facts (S : Sector X) (ρ : ℝ) : Prop where
  Bsymm : ∀ x y, S.B x y = S.B y x
  Csymm : ∀ x y, S.C x y = S.C y x
  Nsmul : ∀ (t : ℝ) x, S.N (t • x) = t^2 * S.N x
  Nadd : ∀ x y, S.N (x + y) ≤ 2 * S.N x + 2 * S.N y
  Nnonneg : ∀ x, 0 ≤ S.N x
  rho_nonneg : 0 ≤ ρ
  rho_lt_one : ρ < 1
  Vker : ∀ z, S.m (S.V z) = 0
  Tker : ∀ q ∈ S.T, S.m q = 0
  Mmem : ∀ z, S.M z ∈ S.T
  split : ∀ g, S.m g = 0 → ∃ z, ∃ q ∈ S.T, g = S.V z + q
  Cfloor : ∀ q ∈ S.T, (51/200 : ℝ) * S.N q ≤ S.C q q
  comparator : ∀ q ∈ S.T, S.C q q ≤ S.B q q
  Hfloor : ∃ h : ℝ, 0 < h ∧ ∀ z, h * ∑ i, z i ^ 2 ≤ S.Hm z
  frame : ∃ K : ℝ, ∀ z, S.N (S.V z - S.M z) ≤ K * ∑ i, z i ^ 2
  corrected : ∀ z, S.Hm z ≤
    S.B (S.V z) (S.V z) - 2 * S.B (S.V z) (S.M z) + S.C (S.M z) (S.M z)
  cross : ∀ z, ∀ r ∈ S.T,
    (S.B (S.V z) r - S.C (S.M z) r)^2 ≤ ρ * S.Hm z * S.C r r
  moment_f0 : S.m S.f0 = 1
  qhat_mem : S.qhat ∈ S.T
  U_nonneg : 0 ≤ S.U
  beta_nonneg : 0 ≤ S.β
  high_residual : ∀ r ∈ S.T,
    (S.B S.f0 r + S.C S.qhat r)^2 ≤ S.U * S.C r r
  low_residual : ∀ z,
    (S.B S.f0 (S.V z) - S.B S.f0 (S.M z) + S.B (S.V z) S.qhat - S.C S.qhat (S.M z))^2
      ≤ S.β * S.Hm z

namespace Facts

variable {S : Sector X} {ρ : ℝ}

theorem Hm_nonneg (F : Facts S ρ) (z) : 0 ≤ S.Hm z := by
  obtain ⟨h, h0, hh⟩ := F.Hfloor
  exact le_trans (mul_nonneg h0.le (Finset.sum_nonneg fun i _ => sq_nonneg _)) (hh z)

theorem C_nonneg (F : Facts S ρ) {q} (hq : q ∈ S.T) : 0 ≤ S.C q q :=
  le_trans (mul_nonneg (by norm_num) (F.Nnonneg q)) (F.Cfloor q hq)

theorem cross_abs (F : Facts S ρ) (z) {r} (hr : r ∈ S.T) :
    |S.B (S.V z) r - S.C (S.M z) r|
      ≤ Real.sqrt ρ * Real.sqrt (S.Hm z) * Real.sqrt (S.C r r) := by
  have h := Real.abs_le_sqrt (F.cross z r hr)
  rwa [Real.sqrt_mul (mul_nonneg F.rho_nonneg (F.Hm_nonneg z)),
    Real.sqrt_mul F.rho_nonneg] at h

theorem sqrt_rho_lt_one (F : Facts S ρ) : Real.sqrt ρ < 1 := by
  have h := Real.sqrt_lt_sqrt F.rho_nonneg F.rho_lt_one
  rwa [Real.sqrt_one] at h

/-- Coercivity of the pole-null part, in terms of the two energies. -/
theorem tail_lower (F : Facts S ρ) (z) {r} (hr : r ∈ S.T) :
    (1 - Real.sqrt ρ) * (S.Hm z + S.C r r)
      ≤ S.B (S.V z + (r - S.M z)) (S.V z + (r - S.M z)) := by
  have hq : r - S.M z ∈ S.T := S.T.sub_mem hr (F.Mmem z)
  have hc := F.comparator _ hq
  have hexp : S.B (S.V z + (r - S.M z)) (S.V z + (r - S.M z))
      = S.B (S.V z) (S.V z) + 2 * S.B (S.V z) (r - S.M z)
        + S.B (r - S.M z) (r - S.M z) := by
    simp only [map_add, LinearMap.add_apply]
    rw [F.Bsymm (r - S.M z) (S.V z)]
    ring
  have hid : S.B (S.V z) (S.V z) + 2 * S.B (S.V z) (r - S.M z)
        + S.C (r - S.M z) (r - S.M z)
      = (S.B (S.V z) (S.V z) - 2 * S.B (S.V z) (S.M z) + S.C (S.M z) (S.M z))
        + 2 * (S.B (S.V z) r - S.C (S.M z) r) + S.C r r := by
    simp only [map_sub, LinearMap.sub_apply]
    rw [F.Csymm r (S.M z)]
    ring
  have hH := F.corrected z
  have hl := (abs_le.mp (F.cross_abs z hr)).1
  have hs := Real.sq_sqrt (F.Hm_nonneg z)
  have ht := Real.sq_sqrt (F.C_nonneg hr)
  have hk := Real.sqrt_nonneg ρ
  have hsq := mul_nonneg hk (sq_nonneg (Real.sqrt (S.Hm z) - Real.sqrt (S.C r r)))
  nlinarith

/-- The inverse-response bound for the normalized pole trial. -/
theorem pole_lower (F : Facts S ρ) (z) {q} (hq : q ∈ S.T) :
    S.E - (S.U + S.β + 2 * Real.sqrt ρ * Real.sqrt S.β * Real.sqrt S.U) / (1 - ρ)
      ≤ S.B (S.f0 + (S.V z + q)) (S.f0 + (S.V z + q)) := by
  obtain ⟨r, hr, rfl⟩ : ∃ r ∈ S.T, q = S.qhat + r - S.M z := by
    refine ⟨q - S.qhat + S.M z, ?_, by abel⟩
    exact S.T.add_mem (S.T.sub_mem hq F.qhat_mem) (F.Mmem z)
  have hc := F.comparator _ hq
  have hexp : S.B (S.f0 + (S.V z + (S.qhat + r - S.M z)))
        (S.f0 + (S.V z + (S.qhat + r - S.M z)))
      = S.B S.f0 S.f0 + 2 * S.B S.f0 (S.V z) + 2 * S.B S.f0 (S.qhat + r - S.M z)
        + S.B (S.V z) (S.V z) + 2 * S.B (S.V z) (S.qhat + r - S.M z)
        + S.B (S.qhat + r - S.M z) (S.qhat + r - S.M z) := by
    generalize S.qhat + r - S.M z = p
    simp only [map_add, LinearMap.add_apply]
    rw [F.Bsymm (S.V z) S.f0, F.Bsymm p S.f0, F.Bsymm p (S.V z)]
    ring
  have hid : S.B S.f0 S.f0 + 2 * S.B S.f0 (S.V z) + 2 * S.B S.f0 (S.qhat + r - S.M z)
        + S.B (S.V z) (S.V z) + 2 * S.B (S.V z) (S.qhat + r - S.M z)
        + S.C (S.qhat + r - S.M z) (S.qhat + r - S.M z)
      = S.E + 2 * (S.B S.f0 r + S.C S.qhat r)
        + 2 * (S.B S.f0 (S.V z) - S.B S.f0 (S.M z) + S.B (S.V z) S.qhat
            - S.C S.qhat (S.M z))
        + (S.B (S.V z) (S.V z) - 2 * S.B (S.V z) (S.M z) + S.C (S.M z) (S.M z))
        + 2 * (S.B (S.V z) r - S.C (S.M z) r) + S.C r r := by
    unfold Sector.E
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    rw [F.Csymm r S.qhat, F.Csymm (S.M z) S.qhat, F.Csymm r (S.M z)]
    ring
  have he := (abs_le.mp (by
    have h := Real.abs_le_sqrt (F.high_residual r hr)
    rwa [Real.sqrt_mul F.U_nonneg] at h :
      |S.B S.f0 r + S.C S.qhat r| ≤ Real.sqrt S.U * Real.sqrt (S.C r r))).1
  have hb := (abs_le.mp (by
    have h := Real.abs_le_sqrt (F.low_residual z)
    rwa [Real.sqrt_mul F.beta_nonneg] at h :
      |S.B S.f0 (S.V z) - S.B S.f0 (S.M z) + S.B (S.V z) S.qhat - S.C S.qhat (S.M z)|
        ≤ Real.sqrt S.β * Real.sqrt (S.Hm z))).1
  have hl := (abs_le.mp (F.cross_abs z hr)).1
  have hH := F.corrected z
  have hs := Real.sq_sqrt (F.Hm_nonneg z)
  have ht := Real.sq_sqrt (F.C_nonneg hr)
  have hm := two_var_min (x := Real.sqrt S.β) (y := Real.sqrt S.U)
    (s := Real.sqrt (S.Hm z)) (t := Real.sqrt (S.C r r))
    (Real.sqrt_nonneg ρ) F.sqrt_rho_lt_one
  rw [Real.sq_sqrt F.beta_nonneg, Real.sq_sqrt F.U_nonneg,
    Real.sq_sqrt F.rho_nonneg] at hm
  have hcomm : S.β + S.U + 2 * Real.sqrt ρ * Real.sqrt S.β * Real.sqrt S.U
      = S.U + S.β + 2 * Real.sqrt ρ * Real.sqrt S.β * Real.sqrt S.U := by ring
  rw [hcomm] at hm
  nlinarith

/-- The bound just proved is the quantity the programs call the loss. This turns it into the
hypothesis `hphysical` of the scalar receiver `CRALP.poleBudget`. -/
theorem physical (F : Facts S ρ) (hE : 0 < S.E) :
    S.E * (1 - S.U / S.E
        - (Real.sqrt (S.β / ((1 - ρ) * S.E))
            + Real.sqrt (ρ * S.U / ((1 - ρ) * S.E)))^2)
      = S.E - (S.U + S.β + 2 * Real.sqrt ρ * Real.sqrt S.β * Real.sqrt S.U) / (1 - ρ) := by
  have h1 : 0 < 1 - ρ := by linarith [F.rho_lt_one]
  have hd : 0 < (1 - ρ) * S.E := mul_pos h1 hE
  have hx : 0 ≤ S.β / ((1 - ρ) * S.E) := div_nonneg F.beta_nonneg hd.le
  have hy : 0 ≤ ρ * S.U / ((1 - ρ) * S.E) :=
    div_nonneg (mul_nonneg F.rho_nonneg F.U_nonneg) hd.le
  have hxy : Real.sqrt (S.β / ((1 - ρ) * S.E)) * Real.sqrt (ρ * S.U / ((1 - ρ) * S.E))
      = Real.sqrt ρ * Real.sqrt S.β * Real.sqrt S.U / ((1 - ρ) * S.E) := by
    rw [Real.sqrt_div F.beta_nonneg, Real.sqrt_div (mul_nonneg F.rho_nonneg F.U_nonneg),
      Real.sqrt_mul F.rho_nonneg, div_mul_div_comm, Real.mul_self_sqrt hd.le]
    ring
  rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy,
    show 2 * Real.sqrt (S.β / ((1 - ρ) * S.E)) * Real.sqrt (ρ * S.U / ((1 - ρ) * S.E))
      = 2 * (Real.sqrt ρ * Real.sqrt S.β * Real.sqrt S.U / ((1 - ρ) * S.E)) by
        rw [mul_assoc, hxy]]
  have h2 : (1 - ρ) ≠ 0 := h1.ne'
  have h3 : S.E ≠ 0 := hE.ne'
  field_simp
  ring

/-- A positive pole bound gives coercivity of the whole sector. -/
theorem coercive (F : Facts S ρ) {σ : ℝ} (hσ : 0 < σ)
    (hpole : σ ≤ S.E
      - (S.U + S.β + 2 * Real.sqrt ρ * Real.sqrt S.β * Real.sqrt S.U) / (1 - ρ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ f, S.N f ≤ K * S.B f f := by
  have hk1 : 0 < 1 - Real.sqrt ρ := by linarith [F.sqrt_rho_lt_one]
  have hsmul : ∀ (c : ℝ) (x : X), S.B (c • x) (c • x) = c^2 * S.B x x := by
    intro c x
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hnull : ∀ g, S.m g = 0 → 0 ≤ S.B g g := by
    intro g hg
    obtain ⟨z, q, hq, rfl⟩ := F.split g hg
    have hr : q + S.M z ∈ S.T := S.T.add_mem hq (F.Mmem z)
    have h := F.tail_lower z hr
    rw [add_sub_cancel_right] at h
    exact le_trans (mul_nonneg hk1.le (add_nonneg (F.Hm_nonneg z) (F.C_nonneg hr))) h
  have hm0 : ∀ f, S.m (f - S.m f • S.f0) = 0 := by
    intro f
    rw [map_sub, map_smul, F.moment_f0, smul_eq_mul, mul_one, sub_self]
  have hlow : ∀ f, σ * (S.m f)^2 ≤ S.B f f := by
    intro f
    by_cases ht : S.m f = 0
    · rw [ht]
      simpa using hnull f ht
    · obtain ⟨z, q, hq, hg⟩ := F.split _ (hm0 f)
      have hf : f = S.m f • (S.f0 + (S.V ((S.m f)⁻¹ • z) + (S.m f)⁻¹ • q)) := by
        rw [map_smul, ← smul_add (S.m f)⁻¹, ← hg, smul_add, smul_smul,
          mul_inv_cancel₀ ht, one_smul]
        abel
      have h := F.pole_lower ((S.m f)⁻¹ • z) (S.T.smul_mem (S.m f)⁻¹ hq)
      have h' := le_trans hpole h
      have h'' := mul_le_mul_of_nonneg_left h' (sq_nonneg (S.m f))
      rw [← hsmul, ← hf] at h''
      linarith
  have hpsd : ∀ f, 0 ≤ S.B f f := fun f =>
    le_trans (mul_nonneg hσ.le (sq_nonneg _)) (hlow f)
  obtain ⟨h, h0, hh⟩ := F.Hfloor
  obtain ⟨Kf, hKf⟩ := F.frame
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 * |Kf| / h + 400/51 := ⟨_, rfl⟩
  have hA0 : 0 < A := by
    have : 0 ≤ 2 * |Kf| / h := div_nonneg (by positivity) h0.le
    linarith
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = A / (1 - Real.sqrt ρ) := ⟨_, rfl⟩
  have hG0 : 0 < G := by rw [hG]; exact div_pos hA0 hk1
  have hNnull : ∀ g, S.m g = 0 → S.N g ≤ G * S.B g g := by
    intro g hg
    obtain ⟨z, q, hq, rfl⟩ := F.split g hg
    have hr : q + S.M z ∈ S.T := S.T.add_mem hq (F.Mmem z)
    have ht := F.tail_lower z hr
    rw [add_sub_cancel_right] at ht
    have hsum : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have e : S.V z + q = (S.V z - S.M z) + (q + S.M z) := by abel
    have h1 := F.Nadd (S.V z - S.M z) (q + S.M z)
    rw [← e] at h1
    have h2 : S.N (S.V z - S.M z) ≤ |Kf| / h * S.Hm z := by
      refine le_trans (hKf z) (le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) hsum) ?_)
      rw [div_mul_eq_mul_div, le_div_iff₀ h0]
      have := mul_le_mul_of_nonneg_left (hh z) (abs_nonneg Kf)
      linarith
    have h3 : S.N (q + S.M z) ≤ 200/51 * S.C (q + S.M z) (q + S.M z) := by
      have := F.Cfloor _ hr
      linarith
    have hH := F.Hm_nonneg z
    have hC := F.C_nonneg hr
    have h4 : S.N (S.V z + q) ≤ A * (S.Hm z + S.C (q + S.M z) (q + S.M z)) := by
      have p1 : 0 ≤ 2 * |Kf| / h := div_nonneg (by positivity) h0.le
      have p2 := mul_nonneg p1 hC
      have p3 := mul_nonneg (show (0:ℝ) ≤ 400/51 by norm_num) hH
      have e2 : 2 * (|Kf| / h * S.Hm z) = 2 * |Kf| / h * S.Hm z := by ring
      rw [hA]
      linarith
    have h5 : S.Hm z + S.C (q + S.M z) (q + S.M z)
        ≤ S.B (S.V z + q) (S.V z + q) / (1 - Real.sqrt ρ) := by
      rw [le_div_iff₀ hk1, mul_comm]
      exact ht
    refine le_trans h4 (le_trans (mul_le_mul_of_nonneg_left h5 hA0.le) (le_of_eq ?_))
    rw [hG]
    ring
  obtain ⟨K, hK⟩ : ∃ K : ℝ,
      K = 2 * S.N S.f0 / σ + 4 * G + 4 * G * S.B S.f0 S.f0 / σ := ⟨_, rfl⟩
  have hn0 := F.Nnonneg S.f0
  have hb0 := hpsd S.f0
  have hK0 : 0 < K := by
    have p1 : 0 ≤ 2 * S.N S.f0 / σ := div_nonneg (by positivity) hσ.le
    have p2 : 0 ≤ 4 * G * S.B S.f0 S.f0 / σ := div_nonneg (by positivity) hσ.le
    linarith
  refine ⟨K, hK0, fun f => ?_⟩
  have hg := hm0 f
  have htm : (S.m f)^2 ≤ S.B f f / σ := by
    rw [le_div_iff₀ hσ, mul_comm]
    exact hlow f
  have hpar : S.B (f - S.m f • S.f0) (f - S.m f • S.f0)
      ≤ 2 * S.B f f + 2 * ((S.m f)^2 * S.B S.f0 S.f0) := by
    have hp := hpsd (f + S.m f • S.f0)
    have e1 : S.B (f + S.m f • S.f0) (f + S.m f • S.f0)
        = S.B f f + 2 * S.B f (S.m f • S.f0) + S.B (S.m f • S.f0) (S.m f • S.f0) := by
      generalize S.m f • S.f0 = p
      simp only [map_add, LinearMap.add_apply]
      rw [F.Bsymm p f]
      ring
    have e2 : S.B (f - S.m f • S.f0) (f - S.m f • S.f0)
        = S.B f f - 2 * S.B f (S.m f • S.f0) + S.B (S.m f • S.f0) (S.m f • S.f0) := by
      generalize S.m f • S.f0 = p
      simp only [map_sub, LinearMap.sub_apply]
      rw [F.Bsymm p f]
      ring
    have e3 := hsmul (S.m f) S.f0
    linarith
  have hsplit : S.N f ≤ 2 * ((S.m f)^2 * S.N S.f0) + 2 * S.N (f - S.m f • S.f0) := by
    have h1 := F.Nadd (S.m f • S.f0) (f - S.m f • S.f0)
    rw [add_sub_cancel, F.Nsmul] at h1
    exact h1
  have h1 := le_trans (hNnull _ hg) (mul_le_mul_of_nonneg_left hpar hG0.le)
  have h2 := mul_le_mul_of_nonneg_right htm hn0
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htm hb0)
    (show (0:ℝ) ≤ 4 * G by positivity)
  have e : K * S.B f f
      = 2 * (S.B f f / σ * S.N S.f0) + 4 * G * S.B f f
        + 4 * G * (S.B f f / σ * S.B S.f0 S.f0) := by
    rw [hK]
    ring
  rw [e]
  linarith

end Facts

/-! ### The two budgets -/

/-- Even (cosh) sector at rounded ceilings, with room to spare over the recorded values. -/
theorem even_coercive {S : Sector X} (F : Facts S (51/100))
    (hE : 0 < S.E)
    (hU : S.U ≤ 43/100 * S.E)
    (hβ : S.β ≤ (1 - 51/100) * (1 / 100000000000000000000) * S.E) :
    ∃ K : ℝ, 0 < K ∧ ∀ f, S.N f ≤ K * S.B f f := by
  have h1 : (0:ℝ) < 1 - 51/100 := by norm_num
  have hd : (0:ℝ) < (1 - 51/100) * S.E := mul_pos h1 hE
  have hx : 0 ≤ S.β / ((1 - 51/100) * S.E) := div_nonneg F.beta_nonneg hd.le
  have hy : 0 ≤ (51/100) * S.U / ((1 - 51/100) * S.E) :=
    div_nonneg (mul_nonneg F.rho_nonneg F.U_nonneg) hd.le
  have h := CRALP.poleBudget (E := S.E) (u := S.U / S.E)
    (x := Real.sqrt (S.β / ((1 - 51/100) * S.E)))
    (y := Real.sqrt ((51/100) * S.U / ((1 - 51/100) * S.E)))
    (sigma := S.E - (S.U + S.β
      + 2 * Real.sqrt (51/100) * Real.sqrt S.β * Real.sqrt S.U)
        / (1 - 51/100))
    (uMax := 43/100) (xMax := 1 / 10000000000) (yMax := 67/100) (loss := 88/100)
    hE (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by norm_num) (by norm_num)
    (by rw [div_le_iff₀ hE]; exact hU)
    (by
      rw [Real.sq_sqrt hx, div_le_iff₀ hd]
      exact le_trans hβ (le_of_eq (by ring)))
    (by
      rw [Real.sq_sqrt hy, div_le_iff₀ hd]
      have h2 : (51/100) * S.U ≤ (51/100) * (43/100 * S.E) :=
        mul_le_mul_of_nonneg_left hU F.rho_nonneg
      have h3 : (51/100 : ℝ) * (43/100) ≤ (67/100) ^ 2 * (1 - 51/100) := by norm_num
      have h4 := mul_le_mul_of_nonneg_right h3 hE.le
      linarith)
    (by norm_num)
    (le_of_eq (F.physical hE))
  exact F.coercive (mul_pos hE (by norm_num : (0:ℝ) < 1 - 88/100)) h

/-- Odd (sinh) sector at rounded ceilings, with room to spare over the recorded values. -/
theorem odd_coercive {S : Sector X} (F : Facts S (45/100))
    (hE : 0 < S.E)
    (hU : S.U ≤ 39/100 * S.E)
    (hβ : S.β ≤ (1 - 45/100) * (1 / 100000000000000000000) * S.E) :
    ∃ K : ℝ, 0 < K ∧ ∀ f, S.N f ≤ K * S.B f f := by
  have h1 : (0:ℝ) < 1 - 45/100 := by norm_num
  have hd : (0:ℝ) < (1 - 45/100) * S.E := mul_pos h1 hE
  have hx : 0 ≤ S.β / ((1 - 45/100) * S.E) := div_nonneg F.beta_nonneg hd.le
  have hy : 0 ≤ (45/100) * S.U / ((1 - 45/100) * S.E) :=
    div_nonneg (mul_nonneg F.rho_nonneg F.U_nonneg) hd.le
  have h := CRALP.poleBudget (E := S.E) (u := S.U / S.E)
    (x := Real.sqrt (S.β / ((1 - 45/100) * S.E)))
    (y := Real.sqrt ((45/100) * S.U / ((1 - 45/100) * S.E)))
    (sigma := S.E - (S.U + S.β
      + 2 * Real.sqrt (45/100) * Real.sqrt S.β * Real.sqrt S.U)
        / (1 - 45/100))
    (uMax := 39/100) (xMax := 1 / 10000000000) (yMax := 565/1000) (loss := 71/100)
    hE (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by norm_num) (by norm_num)
    (by rw [div_le_iff₀ hE]; exact hU)
    (by
      rw [Real.sq_sqrt hx, div_le_iff₀ hd]
      exact le_trans hβ (le_of_eq (by ring)))
    (by
      rw [Real.sq_sqrt hy, div_le_iff₀ hd]
      have h2 : (45/100) * S.U ≤ (45/100) * (39/100 * S.E) :=
        mul_le_mul_of_nonneg_left hU F.rho_nonneg
      have h3 : (45/100 : ℝ) * (39/100) ≤ (565/1000) ^ 2 * (1 - 45/100) := by norm_num
      have h4 := mul_le_mul_of_nonneg_right h3 hE.le
      linarith)
    (by norm_num)
    (le_of_eq (F.physical hE))
  exact F.coercive (mul_pos hE (by norm_num : (0:ℝ) < 1 - 71/100)) h

/-! ### The sector hypotheses are not contradictory

A three-dimensional model (pole, frame, tail) satisfies `Facts` at the even-sector
ratio. This only shows the abstract hypotheses can hold together. It says nothing about
whether the actual Weil objects satisfy them. -/

abbrev Toy := ℝ × ℝ × ℝ

noncomputable def dot : Toy →ₗ[ℝ] Toy →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2)
    (fun a b c => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun t a b => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun a b c => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun t a b => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

theorem dot_apply (x y : Toy) :
    dot x y = x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2 := rfl

def toyT : Submodule ℝ Toy where
  carrier := {q | q.1 = 0 ∧ q.2.1 = 0}
  add_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by simp [h1, h3], by simp [h2, h4]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := by
    rintro c a ⟨h1, h2⟩
    exact ⟨by simp [h1], by simp [h2]⟩

noncomputable def toy : Sector Toy where
  B := dot
  C := dot
  N x := x.1^2 + x.2.1^2 + x.2.2^2
  m := LinearMap.fst ℝ ℝ (ℝ × ℝ)
  n := 1
  V :=
    { toFun := fun z => (0, z (0 : Fin 1), 0)
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }
  M := 0
  T := toyT
  Hm z := (z (0 : Fin 1))^2
  f0 := (1, 0, 0)
  qhat := 0
  U := 0
  β := 0

theorem toy_facts : Facts toy (51/100) where
  Bsymm x y := by simp only [toy, dot_apply]; ring
  Csymm x y := by simp only [toy, dot_apply]; ring
  Nsmul t x := by simp only [toy, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  Nadd x y := by
    simp only [toy, Prod.fst_add, Prod.snd_add]
    nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2.1 - y.2.1), sq_nonneg (x.2.2 - y.2.2)]
  Nnonneg x := by simp only [toy]; positivity
  rho_nonneg := by norm_num
  rho_lt_one := by norm_num
  Vker z := rfl
  Tker q hq := hq.1
  Mmem z := toyT.zero_mem
  split g hg := by
    have hg1 : g.1 = 0 := hg
    refine ⟨fun _ => g.2.1, (0, 0, g.2.2), ⟨rfl, rfl⟩, ?_⟩
    show g = (0 + 0, g.2.1 + 0, 0 + g.2.2)
    rw [add_zero, add_zero, zero_add, ← hg1]
  Cfloor q _ := by
    simp only [toy, dot_apply]
    nlinarith [sq_nonneg q.1, sq_nonneg q.2.1, sq_nonneg q.2.2]
  comparator q _ := le_refl _
  Hfloor := ⟨1, one_pos, fun z => by
    show 1 * ∑ i : Fin 1, z i ^ 2 ≤ (z (0 : Fin 1))^2
    simp⟩
  frame := ⟨1, fun z => by
    show (0 - (0:ℝ))^2 + (z (0 : Fin 1) - 0)^2 + (0 - (0:ℝ))^2 ≤ 1 * ∑ i : Fin 1, z i ^ 2
    simp⟩
  corrected z := by
    show (z (0 : Fin 1))^2 ≤ (0 * 0 + z (0 : Fin 1) * z (0 : Fin 1) + 0 * 0)
      - 2 * (0 * 0 + z (0 : Fin 1) * 0 + 0 * 0) + (0 * 0 + 0 * 0 + (0:ℝ) * 0)
    exact le_of_eq (by ring)
  cross z r hr := by
    have h : toy.B (toy.V z) r - toy.C (toy.M z) r = 0 := by
      show (0 * r.1 + z (0 : Fin 1) * r.2.1 + 0 * r.2.2) - (0 * r.1 + 0 * r.2.1 + 0 * r.2.2) = 0
      rw [hr.2]
      ring
    have hC : 0 ≤ toy.C r r := by
      simp only [toy, dot_apply]
      nlinarith [sq_nonneg r.1, sq_nonneg r.2.1, sq_nonneg r.2.2]
    rw [h]
    have : 0 ≤ (51/100 : ℝ) * toy.Hm z :=
      mul_nonneg (by norm_num) (sq_nonneg (z (0 : Fin 1)))
    simpa using mul_nonneg this hC
  moment_f0 := rfl
  qhat_mem := toyT.zero_mem
  U_nonneg := le_refl _
  beta_nonneg := le_refl _
  high_residual r hr := by
    have h : toy.B toy.f0 r + toy.C toy.qhat r = 0 := by
      show (1 * r.1 + 0 * r.2.1 + 0 * r.2.2) + (0 * r.1 + 0 * r.2.1 + 0 * r.2.2) = 0
      rw [hr.1]
      ring
    rw [h]
    show (0:ℝ)^2 ≤ 0 * _
    simp
  low_residual z := by
    have h : toy.B toy.f0 (toy.V z) - toy.B toy.f0 (toy.M z) + toy.B (toy.V z) toy.qhat
        - toy.C toy.qhat (toy.M z) = 0 := by
      show (1 * 0 + 0 * z (0 : Fin 1) + 0 * 0) - (1 * 0 + 0 * 0 + 0 * 0)
        + (0 * 0 + z (0 : Fin 1) * 0 + 0 * 0) - (0 * 0 + 0 * 0 + (0:ℝ) * 0) = 0
      ring
    rw [h]
    show (0:ℝ)^2 ≤ 0 * _
    simp

theorem toy_value : toy.E = 1 := by
  show (1 * 1 + 0 * 0 + 0 * 0) + 2 * (1 * 0 + 0 * 0 + 0 * 0) + (0 * 0 + 0 * 0 + 0 * 0)
    = (1:ℝ)
  ring

/-! ## Part 2: the literal form on the log domain, real functions -/

open MeasureTheory
open scoped Real ComplexConjugate ArithmeticFunction

/-- Half-width of the collar. -/
noncomputable def a : ℝ := 11/10

/-- Paper Fourier transform, ∫ f(u) exp(i z u) du. -/
noncomputable def FT (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ u : ℝ, (f u : ℂ) * Complex.exp (Complex.I * z * (u : ℂ))

/-- Correlation k(u) = ∫ f(x) f(x - u) dx. -/
noncomputable def corr (f : ℝ → ℝ) (u : ℝ) : ℝ := ∫ x : ℝ, f x * f (x - u)

noncomputable def gammaBracket (r : ℝ) : ℝ :=
  (Complex.digamma (1/4 + Complex.I * (r : ℂ) / 2)).re - Real.log Real.pi

/-- The signed Weil form on a real diagonal pair: both pole evaluations, minus the paired
von Mangoldt samples, plus the Gamma integral. -/
noncomputable def Wlit (f : ℝ → ℝ) : ℝ :=
  2 * (FT f (Complex.I/2) * conj (FT f (-Complex.I/2))).re
  - ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n / Real.sqrt n)
      * (2 * corr f (Real.log n))
  + (1 / (2 * Real.pi)) * ∫ r : ℝ, ‖FT f r‖^2 * gammaBracket r

noncomputable def normSq (f : ℝ → ℝ) : ℝ := ∫ x : ℝ, f x ^ 2

noncomputable def elog (f : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ r : ℝ, Real.log (1 + |r|) * ‖FT f r‖^2

/-- The logarithmic form domain. -/
def Dom (f : ℝ → ℝ) : Prop :=
  MemLp f 2 volume ∧ (∀ x, x ∉ Set.Icc (-a) a → f x = 0) ∧
    Integrable (fun r : ℝ => Real.log (1 + |r|) * ‖FT f r‖^2)

noncomputable def mode (j : ℕ) : ℝ → ℝ :=
  Set.indicator (Set.Icc (-a) a)
    (fun x => Real.sin (Real.pi * j / (2*a) * (x + a)) / Real.sqrt a)

noncomputable def poleFn (even : Bool) : ℝ → ℝ :=
  Set.indicator (Set.Icc (-a) a)
    (fun x => if even then Real.cosh (x/2) else Real.sinh (x/2))

/-- Sine mode with its pole component removed. -/
noncomputable def proj (even : Bool) (j : ℕ) (x : ℝ) : ℝ :=
  mode j x - (∫ y, mode j y * poleFn even y) / (∫ y, poleFn even y ^ 2) * poleFn even x

/-- Functions in `D` of one reflection parity. -/
def paritySub (D : Submodule ℝ (ℝ → ℝ)) (s : ℝ) : Submodule ℝ D where
  carrier := {f | ∀ x, (f : ℝ → ℝ) (-x) = s * (f : ℝ → ℝ) x}
  add_mem' := by
    intro f g hf hg x
    show (f : ℝ → ℝ) (-x) + (g : ℝ → ℝ) (-x) = s * ((f : ℝ → ℝ) x + (g : ℝ → ℝ) x)
    rw [hf x, hg x]
    ring
  zero_mem' := by
    intro x
    show (0:ℝ) = s * 0
    ring
  smul_mem' := by
    intro c f hf x
    show c * (f : ℝ → ℝ) (-x) = s * (c * (f : ℝ → ℝ) x)
    rw [hf x]
    ring

/-- Unproven input for one parity sector. The frame, tail and pole moment are pinned to the
actual objects. The response, comparator, lower matrix and pole trial are witnesses. -/
structure SectorInput (D : Submodule ℝ (ℝ → ℝ)) (B : D →ₗ[ℝ] D →ₗ[ℝ] ℝ)
    (s : ℝ) (even : Bool) (n : ℕ) (idx : Fin n → ℕ) (ρ uMax xMax : ℝ) where
  m : paritySub D s →ₗ[ℝ] ℝ
  m_eq : ∀ f : paritySub D s, m f = ∫ x, ((f : D) : ℝ → ℝ) x * poleFn even x
  V : (Fin n → ℝ) →ₗ[ℝ] paritySub D s
  V_eq : ∀ z x, ((V z : D) : ℝ → ℝ) x = ∑ i, z i * proj even (idx i) x
  T : Submodule ℝ (paritySub D s)
  T_eq : ∀ q : paritySub D s, q ∈ T ↔
    m q = 0 ∧ ∀ i, ∫ x, ((q : D) : ℝ → ℝ) x * mode (idx i) x = 0
  M : (Fin n → ℝ) →ₗ[ℝ] paritySub D s
  C : paritySub D s →ₗ[ℝ] paritySub D s →ₗ[ℝ] ℝ
  Csymm : ∀ x y, C x y = C y x
  Hm : (Fin n → ℝ) → ℝ
  f0 : paritySub D s
  qhat : paritySub D s
  U : ℝ
  β : ℝ
  rho_nonneg : 0 ≤ ρ
  rho_lt_one : ρ < 1
  Vker : ∀ z, m (V z) = 0
  Mmem : ∀ z, M z ∈ T
  split : ∀ g, m g = 0 → ∃ z, ∃ q ∈ T, g = V z + q
  Cfloor : ∀ q ∈ T, (51/200 : ℝ) * normSq ((q : D) : ℝ → ℝ) ≤ C q q
  comparator : ∀ q ∈ T, C q q ≤ B (q : D) (q : D)
  Hfloor : ∃ h : ℝ, 0 < h ∧ ∀ z, h * ∑ i, z i ^ 2 ≤ Hm z
  frame : ∃ K : ℝ, ∀ z,
    normSq (((V z - M z : paritySub D s) : D) : ℝ → ℝ) ≤ K * ∑ i, z i ^ 2
  corrected : ∀ z, Hm z ≤
    B (V z : D) (V z : D) - 2 * B (V z : D) (M z : D) + C (M z) (M z)
  cross : ∀ z, ∀ r ∈ T, (B (V z : D) (r : D) - C (M z) r)^2 ≤ ρ * Hm z * C r r
  moment_f0 : m f0 = 1
  qhat_mem : qhat ∈ T
  U_nonneg : 0 ≤ U
  beta_nonneg : 0 ≤ β
  high_residual : ∀ r ∈ T, (B (f0 : D) (r : D) + C qhat r)^2 ≤ U * C r r
  low_residual : ∀ z,
    (B (f0 : D) (V z : D) - B (f0 : D) (M z : D) + B (V z : D) (qhat : D) - C qhat (M z))^2
      ≤ β * Hm z
  value_pos : 0 < B (f0 : D) (f0 : D) + 2 * B (f0 : D) (qhat : D) + C qhat qhat
  U_le : U ≤ uMax * (B (f0 : D) (f0 : D) + 2 * B (f0 : D) (qhat : D) + C qhat qhat)
  beta_le : β ≤ (1 - ρ) * xMax
    * (B (f0 : D) (f0 : D) + 2 * B (f0 : D) (qhat : D) + C qhat qhat)

/-- Everything the fixed-collar statement still needs. Nothing here is proved. -/
structure Unproven where
  D : Submodule ℝ (ℝ → ℝ)
  mem_D : ∀ f, f ∈ D ↔ Dom f
  B : D →ₗ[ℝ] D →ₗ[ℝ] ℝ
  Bsymm : ∀ x y, B x y = B y x
  B_diag : ∀ f : D, B f f = Wlit (f : ℝ → ℝ)
  garding : ∀ f, Dom f → elog f - 16 * normSq f ≤ Wlit f
  parity : ∀ f, Dom f → ∃ g h : ℝ → ℝ, Dom g ∧ Dom h
    ∧ (∀ x, g (-x) = 1 * g x) ∧ (∀ x, h (-x) = (-1) * h x)
    ∧ f = g + h ∧ Wlit f = Wlit g + Wlit h
  even : SectorInput D B 1 true 43 (fun i => 2 * (i : ℕ) + 1)
    (51/100) (43/100)
    (1 / 100000000000000000000)
  odd : SectorInput D B (-1) false 42 (fun i => 2 * (i : ℕ) + 2)
    (45/100) (39/100)
    (1 / 100000000000000000000)

theorem normSq_nonneg (f : ℝ → ℝ) : 0 ≤ normSq f :=
  integral_nonneg fun _ => sq_nonneg _

theorem normSq_smul (t : ℝ) (f : ℝ → ℝ) : normSq (t • f) = t^2 * normSq f := by
  unfold normSq
  rw [← integral_const_mul]
  congr 1
  funext x
  rw [Pi.smul_apply, smul_eq_mul]
  ring

theorem normSq_add {f g : ℝ → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    normSq (f + g) ≤ 2 * normSq f + 2 * normSq g := by
  unfold normSq
  have h1 := hf.integrable_sq
  have h2 := hg.integrable_sq
  have h3 := (hf.add hg).integrable_sq
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (h1.const_mul 2) (h2.const_mul 2)]
  refine integral_mono h3 ((h1.const_mul 2).add (h2.const_mul 2)) fun x => ?_
  show (f x + g x)^2 ≤ 2 * f x ^ 2 + 2 * g x ^ 2
  nlinarith [sq_nonneg (f x - g x)]

variable {D : Submodule ℝ (ℝ → ℝ)} {B : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}
variable {s ρ uMax xMax : ℝ} {even : Bool} {n : ℕ} {idx : Fin n → ℕ}

noncomputable def SectorInput.sector (I : SectorInput D B s even n idx ρ uMax xMax) :
    Sector (paritySub D s) where
  B := B.compl₁₂ (paritySub D s).subtype (paritySub D s).subtype
  C := I.C
  N f := normSq ((f : D) : ℝ → ℝ)
  m := I.m
  n := n
  V := I.V
  M := I.M
  T := I.T
  Hm := I.Hm
  f0 := I.f0
  qhat := I.qhat
  U := I.U
  β := I.β

theorem SectorInput.facts (I : SectorInput D B s even n idx ρ uMax xMax)
    (hD : ∀ f, f ∈ D ↔ Dom f) (hB : ∀ x y, B x y = B y x) : Facts I.sector ρ where
  Bsymm x y := hB _ _
  Csymm := I.Csymm
  Nsmul t x := normSq_smul t _
  Nadd x y := normSq_add ((hD _).1 (x : D).2).1 ((hD _).1 (y : D).2).1
  Nnonneg x := normSq_nonneg _
  rho_nonneg := I.rho_nonneg
  rho_lt_one := I.rho_lt_one
  Vker := I.Vker
  Tker q hq := ((I.T_eq q).1 hq).1
  Mmem := I.Mmem
  split := I.split
  Cfloor := I.Cfloor
  comparator := I.comparator
  Hfloor := I.Hfloor
  frame := I.frame
  corrected := I.corrected
  cross := I.cross
  moment_f0 := I.moment_f0
  qhat_mem := I.qhat_mem
  U_nonneg := I.U_nonneg
  beta_nonneg := I.beta_nonneg
  high_residual := I.high_residual
  low_residual := I.low_residual

/-- CONDITIONAL fixed-collar coercivity for real functions of the log domain. -/
theorem fixed_collar_conditional (H : Unproven) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f, Dom f → ε * (normSq f + elog f) ≤ Wlit f := by
  obtain ⟨Ke, hKe, he⟩ := even_coercive (S := H.even.sector)
    (H.even.facts H.mem_D H.Bsymm) H.even.value_pos H.even.U_le H.even.beta_le
  obtain ⟨Ko, hKo, ho⟩ := odd_coercive (S := H.odd.sector)
    (H.odd.facts H.mem_D H.Bsymm) H.odd.value_pos H.odd.U_le H.odd.beta_le
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * Ke + 2 * Ko := ⟨_, rfl⟩
  have hK0 : 0 < K := by linarith
  have hnorm : ∀ f, Dom f → normSq f ≤ K * Wlit f := by
    intro f hf
    obtain ⟨g, h, hg, hh, pg, ph, e, hW⟩ := H.parity f hf
    have h1 := he ⟨⟨g, (H.mem_D g).2 hg⟩, pg⟩
    have h2 := ho ⟨⟨h, (H.mem_D h).2 hh⟩, ph⟩
    have e1 : normSq g ≤ Ke * Wlit g :=
      le_trans h1 (le_of_eq (congrArg (Ke * ·) (H.B_diag ⟨g, (H.mem_D g).2 hg⟩)))
    have e2 : normSq h ≤ Ko * Wlit h :=
      le_trans h2 (le_of_eq (congrArg (Ko * ·) (H.B_diag ⟨h, (H.mem_D h).2 hh⟩)))
    have wg : 0 ≤ Wlit g :=
      nonneg_of_mul_nonneg_right (le_trans (normSq_nonneg g) e1) hKe
    have wh : 0 ≤ Wlit h :=
      nonneg_of_mul_nonneg_right (le_trans (normSq_nonneg h) e2) hKo
    have hs := normSq_add hg.1 hh.1
    rw [← e] at hs
    have p1 := mul_nonneg hKo.le wg
    have p2 := mul_nonneg hKe.le wh
    rw [hK, hW]
    linarith
  refine ⟨1 / (1 + 17 * K), by positivity, fun f hf => ?_⟩
  have hn := hnorm f hf
  have hg := H.garding f hf
  have hd : (0:ℝ) < 1 + 17 * K := by linarith
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hd]
  have e : Wlit f * (1 + 17 * K) = Wlit f + 17 * (K * Wlit f) := by ring
  rw [e]
  linarith

end CRALP.Assembly

#print axioms CRALP.Assembly.two_var_min
#print axioms CRALP.Assembly.Facts.tail_lower
#print axioms CRALP.Assembly.Facts.pole_lower
#print axioms CRALP.Assembly.Facts.physical
#print axioms CRALP.Assembly.Facts.coercive
#print axioms CRALP.Assembly.even_coercive
#print axioms CRALP.Assembly.odd_coercive
#print axioms CRALP.Assembly.toy_facts
#print axioms CRALP.Assembly.toy_value
#print axioms CRALP.Assembly.normSq_add
#print axioms CRALP.Assembly.fixed_collar_conditional
