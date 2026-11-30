import Checks
import CertCore

/-! Soundness of the integer certificate; two further steps toward the final statement:
the whitening matrix is invertible once `psd_basis` holds, and the two `Checks` give the
inequality on the complex carrier. -/

namespace CRALP.Cert

open Finset Matrix CRALP.Pilot CRALP.Freq CRALP.Checks
open scoped Real BigOperators

lemma force_eq' {α : Type} (a : ℤ) (k : ℤ → α) : force a k = k a := by
  unfold force
  split <;> rfl

abbrev ent (X : List (List ℤ)) (i k : ℕ) : ℤ := (X.getD i []).getD k 0

lemma absI_eq (s : ℤ) : absI s = |s| := by
  unfold absI
  split
  · rename_i h
    exact (abs_of_neg h).symm
  · rename_i h
    exact (abs_of_nonneg (by omega)).symm

lemma dot_eq : ∀ (m : ℕ) (x y : List ℤ) (a : ℤ), x.length = m → y.length = m →
    dot x y a = a + ∑ s ∈ range m, x.getD s 0 * y.getD s 0
  | 0, [], [], a, _, _ => by simp [dot]
  | m+1, x :: xs, y :: ys, a, hx, hy => by
    have hx' : xs.length = m := by simpa using hx
    have hy' : ys.length = m := by simpa using hy
    rw [dot, force_eq', dot_eq m xs ys _ hx' hy', sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring
  | 0, _ :: _, _, _, h, _ => by simp at h
  | 0, [], _ :: _, _, _, h => by simp at h
  | _+1, [], _, _, h, _ => by simp at h
  | _+1, _ :: _, [], _, _, h => by simp at h

lemma total_eq (K : ℤ) (Li : List ℤ) : ∀ (m : ℕ) (ps ts : List ℤ) (ls : List (List ℤ)) (a : ℤ),
    ps.length = m → ts.length = m → ls.length = m →
    total K Li ps ts ls a
      = a + ∑ k ∈ range m, (|K * ps.getD k 0 - dot Li (ls.getD k []) 0| + K * ts.getD k 0)
  | 0, [], [], [], a, _, _, _ => by simp [total]
  | m+1, p :: ps, t :: ts, l :: ls, a, hp, ht, hl => by
    have hp' : ps.length = m := by simpa using hp
    have ht' : ts.length = m := by simpa using ht
    have hl' : ls.length = m := by simpa using hl
    rw [total, force_eq', force_eq', total_eq K Li m ps ts ls _ hp' ht' hl', sum_range_succ',
      absI_eq]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring
  | 0, _ :: _, _, _, _, h, _, _ => by simp at h
  | 0, [], _ :: _, _, _, _, h, _ => by simp at h
  | 0, [], [], _ :: _, _, _, _, h => by simp at h
  | _+1, [], _, _, _, h, _, _ => by simp at h
  | _+1, _ :: _, [], _, _, _, h, _ => by simp at h
  | _+1, _ :: _, _ :: _, [], _, _, _, h => by simp at h

lemma shape_spec {n : ℕ} {X : List (List ℤ)} (h : shape n X = true) :
    X.length = n ∧ ∀ i, i < n → (X.getD i []).length = n := by
  unfold shape at h
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1, fun i hi => ?_⟩
  have hi' : i < X.length := by omega
  have e : X.getD i [] = X[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  rw [e]
  exact of_decide_eq_true (h.2 _ (List.getElem_mem hi'))

lemma sym_spec {n : ℕ} {X : List (List ℤ)} (h : symOk n X = true) (i k : Fin n) :
    ent X i k = ent X k i := by
  unfold symOk at h
  rw [List.all_eq_true] at h
  have h1 := h i (List.mem_range.mpr i.2)
  rw [List.all_eq_true] at h1
  exact of_decide_eq_true (h1 k (List.mem_range.mpr k.2))

lemma quad_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    quad Aᵀ z = quad A z := by
  rw [quad_sum, quad_sum, sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by
    rw [transpose_apply]
    ring

lemma quad_add' {n : ℕ} (A C : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    quad (A + C) z = quad A z + quad C z := by
  unfold quad
  rw [add_mulVec, dotProduct_add]

/-- A passing integer certificate proves positive semidefiniteness of every matrix whose
symmetrisation, times a positive constant, lies in the enclosure. -/
theorem certOk_sound (n : ℕ) (K : ℤ) (c : ℝ) (hc : 0 < c) (M : Matrix (Fin n) (Fin n) ℝ)
    (Pm Tm Lm : List (List ℤ))
    (hA : ∀ i k : Fin n, |c * (M i k + M k i) - (ent Pm i k : ℝ)| ≤ (ent Tm i k : ℝ))
    (h : certOk K n Pm Tm Lm = true) : Psd M := by
  unfold certOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨K0, sP⟩, sT⟩, sL⟩, symPm⟩, symTm⟩, rows⟩ := h
  have KR : (0:ℝ) < (K:ℝ) := by exact_mod_cast K0
  obtain ⟨lenL, rowL⟩ := shape_spec sL
  obtain ⟨_, rowP⟩ := shape_spec sP
  obtain ⟨_, rowT⟩ := shape_spec sT
  set L : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i s => (ent Lm i s : ℝ) with hL
  set A : Matrix (Fin n) (Fin n) ℝ := ((K:ℝ) * c) • (M + Mᵀ) with hAm
  set A0 : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k => (K:ℝ) * (ent Pm i k : ℝ) with hA0
  set R : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k => (K:ℝ) * (ent Tm i k : ℝ) with hR
  set N : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k => A0 i k - ∑ s, L i s * L k s with hNm
  have dotR : ∀ i k : Fin n, (dot (Lm.getD i []) (Lm.getD k []) 0 : ℝ) = ∑ s, L i s * L k s := by
    intro i k
    rw [dot_eq n _ _ 0 (rowL i i.2) (rowL k k.2), zero_add, Int.cast_sum,
      ← Fin.sum_univ_eq_sum_range (fun s => ((ent Lm i s * ent Lm k s : ℤ) : ℝ)) n]
    exact sum_congr rfl fun s _ => Int.cast_mul _ _
  have Nsym : ∀ i k : Fin n, N k i = N i k := by
    intro i k
    show (K:ℝ) * (ent Pm k i : ℝ) - ∑ s, L k s * L i s
      = (K:ℝ) * (ent Pm i k : ℝ) - ∑ s, L i s * L k s
    rw [sym_spec symPm i k]
    congr 1
    exact sum_congr rfl fun s _ => mul_comm _ _
  have Rsym : ∀ i k : Fin n, R k i = R i k := by
    intro i k
    show (K:ℝ) * (ent Tm k i : ℝ) = (K:ℝ) * (ent Tm i k : ℝ)
    rw [sym_spec symTm i k]
  have enc : ∀ i k : Fin n, |A i k - A0 i k| ≤ R i k := by
    intro i k
    have e : A i k - A0 i k = (K:ℝ) * (c * (M i k + M k i) - (ent Pm i k : ℝ)) := by
      simp only [hAm, hA0, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
        smul_eq_mul, Matrix.of_apply]
      ring
    rw [e, abs_mul, abs_of_pos KR]
    exact mul_le_mul_of_nonneg_left (hA i k) KR.le
  have dom : ∀ i, R i i + ∑ k, (if i = k then 0
      else |N i k + N k i| / 2 + (R i k + R k i) / 2) ≤ N i i := by
    intro i
    have hrow := (List.all_eq_true.mp rows) i (List.mem_range.mpr i.2)
    unfold rowOk at hrow
    rw [force_eq', Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hrow
    obtain ⟨d0, tle⟩ := hrow
    rw [total_eq K _ n _ _ _ 0 (rowP i i.2) (rowT i i.2) lenL, zero_add] at tle
    have dR : ((K * ent Pm i i - dot (Lm.getD i []) (Lm.getD i []) 0 : ℤ) : ℝ) = N i i := by
      rw [Int.cast_sub, Int.cast_mul, dotR i i]
      rfl
    have d0R : 0 ≤ N i i := by
      rw [← dR]
      exact_mod_cast d0
    have h1 := (Int.cast_le (R := ℝ)).mpr tle
    rw [Int.cast_sum, Int.cast_mul, dR, Int.cast_ofNat,
      ← Fin.sum_univ_eq_sum_range (fun k => ((|K * ent Pm i k
        - dot (Lm.getD i []) (Lm.getD k []) 0| + K * ent Tm i k : ℤ) : ℝ)) n] at h1
    have tleR : ∑ k : Fin n, (|N i k| + R i k) ≤ 2 * N i i := by
      refine le_trans (le_of_eq (sum_congr rfl fun k _ => ?_)) h1
      rw [Int.cast_add, Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_mul, dotR i k]
      rfl
    have split : ∑ k : Fin n, (|N i k| + R i k)
        = (|N i i| + R i i) + ∑ k, (if i = k then 0 else |N i k| + R i k) := by
      have e : ∀ k : Fin n, |N i k| + R i k
          = (if i = k then |N i i| + R i i else 0) + (if i = k then 0 else |N i k| + R i k) := by
        intro k
        by_cases hik : i = k
        · subst hik
          rw [if_pos rfl, if_pos rfl, add_zero]
        · rw [if_neg hik, if_neg hik, zero_add]
      rw [sum_congr rfl fun k (_ : k ∈ univ) => e k, sum_add_distrib, sum_ite_eq,
        if_pos (mem_univ i)]
    rw [split, abs_of_nonneg d0R] at tleR
    have off : ∑ k, (if i = k then 0 else |N i k + N k i| / 2 + (R i k + R k i) / 2)
        = ∑ k, (if i = k then 0 else |N i k| + R i k) := by
      refine sum_congr rfl fun k _ => ?_
      split_ifs with hik
      · rfl
      · rw [Nsym i k, Rsym i k]
        have two : |N i k + N i k| = 2 * |N i k| := by
          rw [← two_mul, abs_mul, abs_two]
        rw [two]
        ring
    rw [off]
    linarith
  have hpsd : Psd A := psd_of_cert A A0 R L N (fun _ _ => rfl) enc dom
  intro z
  have h2 := hpsd z
  rw [hAm, quad_smul, quad_add', quad_transpose] at h2
  have pos : (0:ℝ) < (K:ℝ) * c := mul_pos KR hc
  have : 0 ≤ quad M z + quad M z := (mul_nonneg_iff_of_pos_left pos).mp h2
  linarith

/-- `psd_basis` alone makes the whitening matrix invertible. -/
theorem inv_of_basis {n : ℕ} (Wm H : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ)
    (h : Psd (κ • (Wmᵀ * H * Wm) - 1)) : Wm * Wm⁻¹ = 1 := by
  have hdet : Wm.det ≠ 0 := by
    intro h0
    obtain ⟨z, hz, hWz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have q := h z
    rw [quad_sub, quad_smul, quad_congr, quad_one, hWz] at q
    have e : quad H 0 = 0 := by simp [quad]
    rw [e, mul_zero, zero_sub] at q
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    have pos : 0 < ∑ j, z j ^ 2 :=
      sum_pos' (fun j _ => sq_nonneg _) ⟨i, mem_univ i, sq_pos_of_ne_zero (by simpa using hi)⟩
    linarith
  exact Matrix.mul_nonsing_inv Wm (Ne.isUnit hdet)

end CRALP.Cert

namespace CRALP.Cert

open MeasureTheory CRALP.Assembly CRALP.Checks CRALP.Short
open WeilDefect WeilDefect.MasterRecon
open WeilDefect.MasterReturn
open WeilDefect.MasterReturn.LogCarrierContinuous
open WeilDefect.MasterReturn.LogCarrierClosedDomainIdentity
open WeilDefect.MasterReturn.LogCarrierCompactFactor

/-- CONDITIONAL on the two `Checks` inputs only: the inequality for every complex vector of the
carrier. -/
theorem complex_from_checks
    (even : Checks evenFrame (51/100) (43/100) (1 / 100000000000000000000))
    (odd : Checks oddFrame (45/100) (39/100) (1 / 100000000000000000000)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : NeutralLogHilbertCarrier Assembly.a,
      δ * ‖g‖ ^ 2 ≤ arithmeticForm Assembly.a g := by
  obtain ⟨ε, hε, h⟩ := fixed_collar_from_checks even odd
  refine ReturnBridge.carrier_coercive_of_real_positivity fun f hf hne => ?_
  have n0 : 0 ≤ Assembly.normSq f := integral_nonneg fun x => sq_nonneg _
  have npos : 0 < Assembly.normSq f := by
    refine lt_of_le_of_ne n0 fun e => hne ?_
    have i : Integrable (fun x => f x ^ 2) := hf.1.integrable_sq
    have z := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (f x)) i).1 e.symm
    filter_upwards [z] with x hx
    exact (pow_eq_zero_iff two_ne_zero).1 hx
  have e0 : 0 ≤ Assembly.elog f := by
    unfold Assembly.elog
    refine mul_nonneg (by positivity) (integral_nonneg fun r => ?_)
    exact mul_nonneg (Real.log_nonneg (by linarith [abs_nonneg r])) (sq_nonneg _)
  exact lt_of_lt_of_le (mul_pos hε (by linarith)) (h f hf)

end CRALP.Cert

#print axioms CRALP.Cert.certOk_sound
#print axioms CRALP.Cert.inv_of_basis
#print axioms CRALP.Cert.complex_from_checks
