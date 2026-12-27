import CrInt.Basic
import CrInt.Cert.Check

/-!
# Soundness of the terminal certificate checker

If `check c = true` then the exact rational terminal matrix `L` of `c`
satisfies `zᵀ L z ≥ (lS / S) ‖z‖²`, so it is positive definite.

Proof: `L S = A + n I + E` with `0 ≤ E i j < 1`, so
`zᵀ (L S) z ≥ zᵀ A z + n ‖z‖² - (∑ |z i|)² ≥ zᵀ A z` by Cauchy–Schwarz;
and `zᵀ A z = lS ‖z‖² + ∑ k, D k (∑ i, R k i z i)² ≥ lS ‖z‖²` by the exact
`LDLᵀ` identity and `D k > 0`.
-/

namespace CrInt.Cert

open Finset

theorem allBelow_spec {n : ℕ} {p : ℕ → Bool} (h : allBelow n p = true) :
    ∀ i < n, p i = true := by
  induction n with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    intro i hi
    simp only [allBelow, Bool.and_eq_true] at h
    by_cases hik : i < k
    · exact ih h.1 i hik
    · have : i = k := by omega
      subst this
      exact h.2

theorem sumTo_eq (m : ℕ) (f : ℕ → ℚ) : sumTo m f = ∑ k ∈ range m, f k := by
  induction m with
  | zero => simp [sumTo]
  | succ k ih => rw [sumTo, ih, Finset.sum_range_succ]

theorem diagShift_cast (i j : ℕ) (c : ℤ) :
    ((diagShift i j c : ℤ) : ℝ) = if i = j then (c : ℝ) else 0 := by
  unfold diagShift
  split_ifs <;> simp

/-- The real terminal matrix of a certificate (indexed by `ℕ`). -/
noncomputable def Lreal (c : Cert) (i j : ℕ) : ℝ :=
  ((getP c.L i j).1 : ℝ) / ((getP c.L i j).2 : ℝ)

theorem floor_real (c : Cert) {i j : ℕ} (h : floorOk c i j = true) :
    (getI c.A i j : ℝ) + (if i = j then (c.n : ℝ) else 0) ≤ Lreal c i j * c.S ∧
    Lreal c i j * c.S < (getI c.A i j : ℝ) + (if i = j then (c.n : ℝ) else 0) + 1 := by
  simp only [floorOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hq, h1⟩, h2⟩ := h
  have hq' : (0 : ℝ) < ((getP c.L i j).2 : ℝ) := by exact_mod_cast hq
  have e1 := (Int.cast_le (R := ℝ)).mpr h1
  have e2 := (Int.cast_lt (R := ℝ)).mpr h2
  push_cast [diagShift_cast] at e1 e2
  have hL : Lreal c i j * c.S = ((getP c.L i j).1 : ℝ) * c.S / ((getP c.L i j).2 : ℝ) := by
    unfold Lreal; ring
  rw [hL]
  constructor
  · rw [le_div_iff₀ hq']
    simpa using e1
  · rw [div_lt_iff₀ hq']
    simpa using e2

theorem quad_shift (n : ℕ) (A : ℕ → ℕ → ℝ) (c : ℝ) (z : ℕ → ℝ) :
    ∑ i ∈ range n, ∑ j ∈ range n, z i * (A i j + if i = j then c else 0) * z j =
      ∑ i ∈ range n, ∑ j ∈ range n, z i * A i j * z j + c * ∑ i ∈ range n, z i ^ 2 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : ∑ j ∈ range n, z i * (A i j + if i = j then c else 0) * z j =
      ∑ j ∈ range n, z i * A i j * z j + ∑ j ∈ range n, (if i = j then c * z i ^ 2 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · subst h; ring
    · ring
  rw [this, Finset.sum_ite_eq]
  simp [hi]

theorem quad_sos (n : ℕ) (B : ℕ → ℕ → ℝ) (Dr : ℕ → ℝ) (Rr : ℕ → ℕ → ℝ) (z : ℕ → ℝ)
    (hB : ∀ i < n, ∀ j < n, B i j = ∑ k ∈ range n, Dr k * Rr k i * Rr k j) :
    ∑ i ∈ range n, ∑ j ∈ range n, z i * B i j * z j =
      ∑ k ∈ range n, Dr k * (∑ i ∈ range n, Rr k i * z i) ^ 2 := by
  calc ∑ i ∈ range n, ∑ j ∈ range n, z i * B i j * z j
      = ∑ i ∈ range n, ∑ j ∈ range n, ∑ k ∈ range n,
          Dr k * (Rr k i * z i) * (Rr k j * z j) := by
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        rw [hB i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj), Finset.mul_sum,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ i ∈ range n, ∑ k ∈ range n, ∑ j ∈ range n,
          Dr k * (Rr k i * z i) * (Rr k j * z j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k ∈ range n, ∑ i ∈ range n, ∑ j ∈ range n,
          Dr k * (Rr k i * z i) * (Rr k j * z j) := Finset.sum_comm
    _ = ∑ k ∈ range n, Dr k * (∑ i ∈ range n, Rr k i * z i) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

theorem quad_err (n : ℕ) (E : ℕ → ℕ → ℝ) (z : ℕ → ℝ)
    (hE : ∀ i < n, ∀ j < n, 0 ≤ E i j ∧ E i j ≤ 1) :
    -((n : ℝ) * ∑ i ∈ range n, z i ^ 2) ≤ ∑ i ∈ range n, ∑ j ∈ range n, z i * E i j * z j := by
  have h1 : ∑ i ∈ range n, ∑ j ∈ range n, -(|z i| * |z j|) ≤
      ∑ i ∈ range n, ∑ j ∈ range n, z i * E i j * z j := by
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    obtain ⟨h0, h1⟩ := hE i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj)
    have ha : -|z i * z j| ≤ z i * z j := neg_abs_le _
    have hb : 0 ≤ |z i * z j| := abs_nonneg _
    rw [abs_mul] at ha hb
    nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ z i * z j + |z i| * |z j|),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - E i j) hb]
  have h2 : ∑ i ∈ range n, ∑ j ∈ range n, -(|z i| * |z j|) = -((∑ i ∈ range n, |z i|) ^ 2) := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_neg_distrib]
  have h3 : (∑ i ∈ range n, |z i|) ^ 2 ≤ (n : ℝ) * ∑ i ∈ range n, |z i| ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := range n) (f := fun i => |z i|)
    simpa using this
  have h4 : ∑ i ∈ range n, |z i| ^ 2 = ∑ i ∈ range n, z i ^ 2 := by
    simp [sq_abs]
  rw [h4] at h3
  linarith

/-- **Soundness.** A certificate that passes `check` gives the lower bound
`zᵀ L z ≥ (lS / S) ‖z‖²` (indices `< n`). -/
theorem check_lower (c : Cert) (h : check c = true) (z : ℕ → ℝ) :
    (c.lS : ℝ) / c.S * ∑ i ∈ range c.n, z i ^ 2 ≤
      ∑ i ∈ range c.n, ∑ j ∈ range c.n, z i * Lreal c i j * z j := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hS, hl⟩, hent⟩, hpiv⟩ := h
  have hent' := allBelow_spec hent
  have hpiv' := allBelow_spec hpiv
  have hfl : ∀ i < c.n, ∀ j < c.n, floorOk c i j = true := fun i hi j hj => by
    have := allBelow_spec (hent' i hi) j hj
    simp only [Bool.and_eq_true] at this
    exact this.1
  have hld : ∀ i < c.n, ∀ j < c.n, ldlOk c i j = true := fun i hi j hj => by
    have := allBelow_spec (hent' i hi) j hj
    simp only [Bool.and_eq_true] at this
    exact this.2
  have hSpos : (0 : ℝ) < c.S := by exact_mod_cast hS
  set n := c.n with hn
  let Ar : ℕ → ℕ → ℝ := fun i j => (getI c.A i j : ℝ)
  let Dr : ℕ → ℝ := fun k => ((getV c.D k : ℚ) : ℝ)
  let Rr : ℕ → ℕ → ℝ := fun k i => ((getQ c.R k i : ℚ) : ℝ)
  -- exact LDLᵀ identity for `A - lS • I`
  have hB : ∀ i < n, ∀ j < n,
      (Ar i j + if i = j then -(c.lS : ℝ) else 0) = ∑ k ∈ range n, Dr k * Rr k i * Rr k j := by
    intro i hi j hj
    have h0 := hld i hi j hj
    simp only [ldlOk, decide_eq_true_eq] at h0
    have h2 := congrArg (fun x : ℚ => (x : ℝ)) h0
    simp only [sumTo_eq, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Int.cast_sub,
      Rat.cast_sub, diagShift_cast] at h2
    rw [← h2]
    simp only [Ar]
    split_ifs <;> ring
  have hDnn : ∀ k ∈ range n, 0 ≤ Dr k := by
    intro k hk
    have h0 := hpiv' k (Finset.mem_range.1 hk)
    simp only [pivotOk, Bool.and_eq_true, decide_eq_true_eq] at h0
    have hpos : (0 : ℝ) < ((getV c.D k : ℚ) : ℝ) := Rat.cast_pos.mpr h0.1.1
    exact le_of_lt hpos
  have hAquad : (c.lS : ℝ) * ∑ i ∈ range n, z i ^ 2 ≤
      ∑ i ∈ range n, ∑ j ∈ range n, z i * Ar i j * z j := by
    have hs := quad_shift n Ar (-(c.lS : ℝ)) z
    rw [quad_sos n _ Dr Rr z hB] at hs
    have hnn : 0 ≤ ∑ k ∈ range n, Dr k * (∑ i ∈ range n, Rr k i * z i) ^ 2 :=
      Finset.sum_nonneg fun k hk => mul_nonneg (hDnn k hk) (sq_nonneg _)
    linarith
  -- floor relation `L S = A + n I + E`, `0 ≤ E ≤ 1`
  let E : ℕ → ℕ → ℝ := fun i j => Lreal c i j * c.S - (Ar i j + if i = j then (n : ℝ) else 0)
  have hE : ∀ i < n, ∀ j < n, 0 ≤ E i j ∧ E i j ≤ 1 := by
    intro i hi j hj
    obtain ⟨f1, f2⟩ := floor_real c (hfl i hi j hj)
    simp only [E, Ar]
    constructor <;> linarith
  have herr := quad_err n E z hE
  have hsplit : (∑ i ∈ range n, ∑ j ∈ range n, z i * Lreal c i j * z j) * c.S =
      ∑ i ∈ range n, ∑ j ∈ range n, z i * (Ar i j + if i = j then (n : ℝ) else 0) * z j +
        ∑ i ∈ range n, ∑ j ∈ range n, z i * E i j * z j := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [E]
    ring
  rw [quad_shift] at hsplit
  rw [div_mul_eq_mul_div, div_le_iff₀ hSpos]
  nlinarith

/-- Fin-indexed real terminal matrix of a certificate. -/
noncomputable def Lmat (c : Cert) (n : ℕ) : Fin n → Fin n → ℝ := fun i j => Lreal c i j

theorem quadForm_Lmat_lower (c : Cert) (h : check c = true) {n : ℕ} (hn : c.n = n)
    (z : Fin n → ℝ) :
    (c.lS : ℝ) / c.S * ∑ i, z i ^ 2 ≤ quadForm (Lmat c n) z := by
  subst hn
  let zN : ℕ → ℝ := fun i => if hi : i < c.n then z ⟨i, hi⟩ else 0
  have hz : ∀ i : Fin c.n, z i = zN i := fun i => by simp [zN, i.isLt]
  have hsq : ∑ i, z i ^ 2 = ∑ i ∈ range c.n, zN i ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => zN i ^ 2)]
    exact Finset.sum_congr rfl fun i _ => by rw [hz]
  have hq : quadForm (Lmat c c.n) z =
      ∑ i ∈ range c.n, ∑ j ∈ range c.n, zN i * Lreal c i j * zN j := by
    unfold quadForm Lmat
    rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range c.n, zN i * Lreal c i j * zN j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun j => zN i * Lreal c i j * zN j)]
    exact Finset.sum_congr rfl fun j _ => by rw [hz i, hz j]
  rw [hsq, hq]
  exact check_lower c h zN

theorem quadForm_Lmat_nonneg (c : Cert) (h : check c = true) {n : ℕ} (hn : c.n = n)
    (z : Fin n → ℝ) : 0 ≤ quadForm (Lmat c n) z := by
  have hl := quadForm_Lmat_lower c h hn z
  have hpos : (0 : ℝ) ≤ (c.lS : ℝ) / c.S := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 : (0 : ℝ) < c.lS := by exact_mod_cast h.1.1.2
    positivity
  have := mul_nonneg hpos (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (z i))
  linarith

theorem quadForm_Lmat_pos (c : Cert) (h : check c = true) {n : ℕ} (hn : c.n = n)
    (z : Fin n → ℝ) (hz : z ≠ 0) : 0 < quadForm (Lmat c n) z := by
  have hl := quadForm_Lmat_lower c h hn z
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : (0 : ℝ) < c.lS := by exact_mod_cast h.1.1.2
  have h2 : (0 : ℝ) < c.S := by exact_mod_cast h.1.1.1
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hz (funext hcon)
  have hsum : 0 < ∑ i, z i ^ 2 :=
    Finset.sum_pos' (fun j _ => sq_nonneg (z j)) ⟨i, Finset.mem_univ _, by positivity⟩
  have : 0 < (c.lS : ℝ) / c.S * ∑ i, z i ^ 2 := by positivity
  linarith

end CrInt.Cert
