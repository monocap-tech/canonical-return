import FreqPPSound
import FreqFarCore
import FarPole

/-! Soundness of the far-tail constant ranges: each box contains the constant used by the far-tail
bound (`FarSeries`, `FarPole`). The kernel checks used are `far_chk`, `nf2_chk`, `nf3_chk`. -/

namespace CRALP.Freq

open Finset CRALP.Pilot CRALP.Assembly CRALP.GammaSine CRALP.GammaEntries CRALP.Coefficients
  CRALP.Entries CRALP.Digamma CRALP.PoleGamma
open scoped Real BigOperators

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

lemma encl_k (k : ℤ) (hk : 0 ≤ k) {b : Box} {x : ℝ} (h : Encl b x) :
    Encl (scale k b) ((k:ℝ) * x) := encl_scale hk h

lemma encl_absB {b : Box} {x : ℝ} (h : Encl b x) : Encl (absB b) |x| := by
  have g : (0:ℝ) < (gS:ℝ) := by rw [gS_cast]; positivity
  have h' := (encl_iff _ _).1 h
  unfold absB
  by_cases c1 : 0 ≤ b.lo
  · rw [if_pos (decide_eq_true c1)]
    have l : (0:ℝ) ≤ (b.lo:ℝ) := by exact_mod_cast c1
    have x0 : 0 ≤ x := nonneg_of_mul_nonneg_left (l.trans h'.1) g
    rw [abs_of_nonneg x0]
    exact h
  · rw [if_neg (by simpa using c1)]
    by_cases c2 : b.hi ≤ 0
    · rw [if_pos (decide_eq_true c2)]
      have u : (b.hi:ℝ) ≤ 0 := by exact_mod_cast c2
      have x0 : x ≤ 0 := by
        by_contra c
        exact absurd (h'.2.trans u) (not_le.2 (mul_pos (not_le.1 c) g))
      rw [abs_of_nonpos x0]
      exact encl_neg h
    · rw [if_neg (by simpa using c2), encl_iff]
      refine ⟨by simpa using mul_nonneg (abs_nonneg x) g.le, ?_⟩
      have e : |x| * (gS:ℝ) = |x * gS| := by rw [abs_mul, abs_of_pos g]
      rw [e]
      dsimp only
      rw [Int.cast_max, Int.cast_neg, abs_le]
      constructor
      · have a1 := le_max_left (-(b.lo:ℝ)) (b.hi:ℝ)
        linarith [h'.1]
      · exact h'.2.trans (le_max_right _ _)

/-! ## Pole constants -/

lemma encl_ecAt (e : Bool) (i : ℕ) (hi : i < 44) :
    Encl (ecAt e i) (CRALP.PoleGamma.ec e i) := (encl_ecL e).2 i hi

lemma encl_d0 (e : Bool) : Encl (d0B e) (CRALP.FarPole.D0c e) := by
  have two : Encl (scale 2 (b0B e)) (2 * b0 e) := encl_two (encl_b0 e)
  exact encl_add (encl_add (encl_sub (encl_ib e) two) (encl_mul (encl_b1 e) encl_s1))
    (encl_mul (encl_quarter (encl_b0 e)) encl_s2)

lemma q44 : Real.exp (-22/5) ^ 44 ≤ (13/1000 : ℝ)^44 :=
  pow_le_pow_left₀ (Real.exp_pos _).le q_le 44

lemma encl_dc (e : Bool) : Encl (dcB e) (CRALP.FarPole.Dc e) := by
  unfold dcB CRALP.FarPole.Dc
  refine encl_sub (encl_d0 e) ?_
  refine encl_widen (sumB_sound (t := CRALP.PoleGamma.ec e) 44 (fun i hi => encl_ecAt e i hi)) ?_
  rw [gS_cast, Int.cast_one]
  have hs := CRALP.FarPole.ec_sum e
  have split : (∑' n, CRALP.PoleGamma.ec e n)
      = ∑ i ∈ range 44, CRALP.PoleGamma.ec e i + ∑' m, CRALP.PoleGamma.ec e (m+44) :=
    (hs.sum_add_tsum_nat_add 44).symm
  set q := Real.exp (-22/5) with hq
  have q0 : 0 ≤ q := (Real.exp_pos _).le
  have q1 : q ≤ 13/1000 := q_le
  have qlt : q < 1 := by linarith
  have bnd : ∀ m, ‖CRALP.PoleGamma.ec e (m+44)‖ ≤ 4 * q^44 * q^m := by
    intro m
    rw [Real.norm_eq_abs]
    refine (ec_le e (m+44)).trans ?_
    have h := ex_le_geo m
    rw [← hq] at h
    calc ex (bm (m+44+1)) * 4 ≤ (q^44 * q^m) * 4 := mul_le_mul_of_nonneg_right h (by norm_num)
      _ = 4 * q^44 * q^m := by ring
  have g := (hasSum_geometric_of_lt_one q0 qlt).mul_left (4 * q^44)
  have le1 := tsum_of_norm_bounded g bnd
  have inv2 : (1-q)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have num : 4 * q^44 * (1-q)⁻¹ ≤ 1/(10:ℝ)^80 := by
    calc 4 * q^44 * (1-q)⁻¹ ≤ 4 * (13/1000:ℝ)^44 * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left q44 (by norm_num)) inv2
            (inv_nonneg.2 (by linarith)) (by positivity)
      _ ≤ 1/(10:ℝ)^80 := by norm_num
  rw [split, add_sub_cancel_left, ← Real.norm_eq_abs]
  exact le1.trans num

lemma sq_geo : ∀ m : ℕ, (2*(m:ℝ) + 181/2)^2 ≤ 8191 * 2^m
  | 0 => by norm_num
  | m+1 => by
    have h := sq_geo m
    have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have step : (2*((m+1 : ℕ):ℝ) + 181/2)^2 ≤ 2 * (2*(m:ℝ) + 181/2)^2 := by
      push_cast
      nlinarith [mul_nonneg m0 m0]
    calc (2*((m+1 : ℕ):ℝ) + 181/2)^2 ≤ 2 * (2*(m:ℝ) + 181/2)^2 := step
      _ ≤ 2 * (8191 * 2^m) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = 8191 * 2^(m+1) := by rw [pow_succ]; ring

lemma encl_e2 (e : Bool) : Encl (e2B e) (CRALP.FarPole.E2c e) := by
  unfold e2B CRALP.FarPole.E2c
  have items : ∀ i < 44, Encl (e2Term e i) (|CRALP.PoleGamma.ec e i| * bm (i+1) ^ 2) := by
    intro i hi
    refine encl_mul (encl_absB (encl_ecAt e i hi)) (encl_q _ _ (by norm_num) _ ?_)
    unfold bm
    push_cast
    ring
  refine encl_widen (sumB_sound (t := fun i => |CRALP.PoleGamma.ec e i| * bm (i+1) ^ 2) 44 items) ?_
  rw [gS_cast]
  have hs := CRALP.FarPole.E2_summable e
  have split : (∑' n, |CRALP.PoleGamma.ec e n| * bm (n+1) ^ 2)
      = ∑ i ∈ range 44, |CRALP.PoleGamma.ec e i| * bm (i+1) ^ 2
        + ∑' m, |CRALP.PoleGamma.ec e (m+44)| * bm (m+44+1) ^ 2 :=
    (hs.sum_add_tsum_nat_add 44).symm
  set q := Real.exp (-22/5) with hq
  have q0 : 0 ≤ q := (Real.exp_pos _).le
  have q1 : q ≤ 13/1000 := q_le
  have r0 : 0 ≤ 2*q := by linarith
  have rlt : 2*q < 1 := by linarith
  have bnd : ∀ m, ‖|CRALP.PoleGamma.ec e (m+44)| * bm (m+44+1) ^ 2‖
      ≤ (4 * q^44 * 8191) * (2*q)^m := by
    intro m
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
    have h := ex_le_geo m
    rw [← hq] at h
    have c : |CRALP.PoleGamma.ec e (m+44)| ≤ (q^44 * q^m) * 4 :=
      (ec_le e (m+44)).trans (mul_le_mul_of_nonneg_right h (by norm_num))
    have b : bm (m+44+1) ^ 2 ≤ 8191 * 2^m := by
      have eb : bm (m+44+1) = 2*(m:ℝ) + 181/2 := by
        unfold bm
        push_cast
        ring
      rw [eb]
      exact sq_geo m
    calc |CRALP.PoleGamma.ec e (m+44)| * bm (m+44+1) ^ 2
        ≤ ((q^44 * q^m) * 4) * (8191 * 2^m) :=
          mul_le_mul c b (sq_nonneg _) (by positivity)
      _ = (4 * q^44 * 8191) * (2*q)^m := by rw [mul_pow]; ring
  have g := (hasSum_geometric_of_lt_one r0 rlt).mul_left (4 * q^44 * 8191)
  have le1 := tsum_of_norm_bounded g bnd
  have inv2 : (1-2*q)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have num : 4 * q^44 * 8191 * (1-2*q)⁻¹ ≤ ((1000:ℤ):ℝ)/(10:ℝ)^80 := by
    calc 4 * q^44 * 8191 * (1-2*q)⁻¹ ≤ 4 * (13/1000:ℝ)^44 * 8191 * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left q44 (by norm_num)) (by norm_num)) inv2
            (inv_nonneg.2 (by linarith)) (by positivity)
      _ ≤ ((1000:ℤ):ℝ)/(10:ℝ)^80 := by norm_num
  rw [split, add_sub_cancel_left, ← Real.norm_eq_abs]
  exact le1.trans num

lemma encl_logJ (e : Bool) :
    Encl (logJB e) (Real.log ((if e then 2047 else 2048) / (4 * a))) := by
  have l2 : Encl (scale 9 (logL 2)) (9 * Real.log 2) := by
    simpa using encl_k 9 (by norm_num) encl_logL.1
  have s21 : Encl (logS 21) (Real.log (22/20)) := by
    have h := logS_sound 21 (by norm_num)
    have v : (1+(1:ℝ)/((21:ℤ):ℝ))/(1-(1:ℝ)/((21:ℤ):ℝ)) = 22/20 := by norm_num
    rwa [v] at h
  have s4095 : Encl (logS 4095) (Real.log (4096/4094)) := by
    have h := logS_sound 4095 (by norm_num)
    have v : (1+(1:ℝ)/((4095:ℤ):ℝ))/(1-(1:ℝ)/((4095:ℤ):ℝ)) = 4096/4094 := by norm_num
    rwa [v] at h
  have p9 : Real.log ((2:ℝ)^9) = 9 * Real.log 2 := by
    rw [Real.log_pow]
    norm_num
  cases e
  · have v : (2048:ℝ) / (4 * a) = 2^9 / (22/20) := by unfold a; norm_num
    simp only [logJB, Bool.false_eq_true, if_false]
    rw [v, Real.log_div (by positivity) (by norm_num), p9]
    exact encl_sub l2 s21
  · have v : (2047:ℝ) / (4 * a) = 2^9 / ((22/20) * (4096/4094)) := by unfold a; norm_num
    simp only [logJB, if_true]
    rw [v, Real.log_div (by positivity) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), p9, ← sub_sub]
    exact encl_sub (encl_sub l2 s21) s4095

lemma J0_eq (F : CRALP.Short.Frame) :
    CRALP.FarPole.J0 F = if F.even then 2047 else 2048 := by
  unfold CRALP.FarPole.J0 CRALP.FarSeries.off
  cases F.even <;> norm_num

lemma encl_gam2 (e : Bool) : Encl (gam2B e) (CRALP.FarPole.gam2 e) := by
  have A := encl_absB (encl_b0 e)
  have B := encl_absB (encl_b1 e)
  have f : Encl (scale 4 (absB (b0B e))) (4 * |b0 e|) := by
    simpa using encl_k 4 (by norm_num) A
  exact encl_divP (encl_add (encl_add f (encl_half A))
    (encl_two (encl_add B (encl_quarter A)))) encl_rootA.1 encl_rootA.2

lemma encl_gam3 (e : Bool) : Encl (gam3B e) (CRALP.FarPole.gam3 e) := by
  have A := encl_absB (encl_b0 e)
  have B := encl_absB (encl_b1 e)
  have D := encl_absB (encl_d0 e)
  exact encl_divP (encl_two (encl_add (encl_add (encl_add (encl_quarter D) (encl_e2 e)) B)
    (encl_half A))) encl_rootA.1 encl_rootA.2

/-! ## Prime powers -/

lemma primeData (n : ℕ) (hn : n ∈ CRALP.PrimeNorm.S) :
    Encl (logL n) (Real.log n) ∧ Encl (wL n) (W n)
      ∧ Encl (rootN n) (Real.sqrt n) ∧ 0 < (rootN n).lo ∧ (0:ℝ) < n ∧ n ∈ primeL := by
  obtain ⟨l2, l3, l4, l5, l7, l8, l9⟩ := encl_logL
  obtain ⟨w2, w3, w4, w5, w7, w8, w9⟩ := encl_W
  obtain ⟨r2, r3, r4, r5, r7, r8, r9⟩ := encl_rootN
  simp only [CRALP.PrimeNorm.S, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by exact_mod_cast l2, w2, r2.1, r2.2, by norm_num, by decide⟩
  · exact ⟨by exact_mod_cast l3, w3, r3.1, r3.2, by norm_num, by decide⟩
  · exact ⟨by exact_mod_cast l4, w4, r4.1, r4.2, by norm_num, by decide⟩
  · exact ⟨by exact_mod_cast l5, w5, r5.1, r5.2, by norm_num, by decide⟩
  · exact ⟨by exact_mod_cast l7, w7, r7.1, r7.2, by norm_num, by decide⟩
  · exact ⟨by exact_mod_cast l8, w8, r8.1, r8.2, by norm_num, by decide⟩
  · exact ⟨by exact_mod_cast l9, w9, r9.1, r9.2, by norm_num, by decide⟩

lemma encl_pSum {g : ℕ → Box} {t : ℕ → ℝ} (h : ∀ n ∈ CRALP.PrimeNorm.S, Encl (g n) (t n)) :
    Encl (pSum g) (∑ n ∈ CRALP.PrimeNorm.S, t n) := by
  have e : ∑ n ∈ CRALP.PrimeNorm.S, t n
      = t 2 + (t 3 + (t 4 + (t 5 + (t 7 + (t 8 + t 9))))) := by
    unfold CRALP.PrimeNorm.S
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  rw [e]
  have m : ∀ n, n ∈ ({2, 3, 4, 5, 7, 8, 9} : Finset ℕ) → Encl (g n) (t n) := h
  exact encl_add (m 2 (by decide)) (encl_add (m 3 (by decide)) (encl_add (m 4 (by decide))
    (encl_add (m 5 (by decide)) (encl_add (m 7 (by decide)) (encl_add (m 8 (by decide))
      (m 9 (by decide)))))))

lemma encl_two_over_rootA : Encl (gdiv (ofQ 2 1) rootAL) (2 / Real.sqrt a) :=
  encl_divP (encl_q 2 1 (by norm_num) _ (by norm_num)) encl_rootA.1 encl_rootA.2

lemma encl_pr2 (e : Bool) : Encl (pr2B e) (CRALP.FarPole.pr2 e) :=
  encl_mul encl_two_over_rootA
    (encl_pSum fun n hn => encl_mul (primeData n hn).2.1 (encl_absB (encl_b1 e)))

lemma encl_bt (e : Bool) (n : ℕ) (hn : n ∈ CRALP.PrimeNorm.S) :
    Encl (pnB e n) (CRALP.FarPole.bt e n) := by
  have d := primeData n hn
  exact encl_pn e n d.2.2.2.2.1 d.2.2.1 d.2.2.2.1

lemma encl_pr3 (e : Bool) : Encl (pr3B e) (CRALP.FarPole.pr3 e) :=
  encl_mul encl_two_over_rootA (encl_pSum fun n hn => encl_mul (primeData n hn).2.1
    (encl_quarter (encl_add (encl_absB (encl_bt e n hn)) (encl_absB (encl_b0 e)))))

lemma encl_wbt (e : Bool) :
    Encl (wbtB e) (∑ n ∈ CRALP.PrimeNorm.S, W n * CRALP.FarPole.bt e n) :=
  encl_pSum fun n hn => encl_mul (primeData n hn).2.1 (encl_bt e n hn)

/-! ## The prime phases -/

lemma farChk1 {n : ℕ} (hn : n ∈ primeL) :
    (trigB n (vB 1)).2.2 = true ∧ 0 < (absB (sinB n)).lo ∧ 0 < (th2B n).lo
      ∧ ∀ m ∈ primeL, n ≠ m → 0 < (difB n m).lo ∧ 0 < (addB n m).lo := by
  have h := far_chk
  unfold farOk at h
  have h1 := List.all_eq_true.1 h n hn
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := h1
  refine ⟨a1, a2, a3, fun m hm ne => ?_⟩
  have h2 := List.all_eq_true.1 a4 m hm
  rw [Bool.or_eq_true] at h2
  rcases h2 with c | c
  · exact absurd (by simpa using c) ne
  · simpa only [Bool.and_eq_true, decide_eq_true_eq] using c

lemma thS_log (n : ↥CRALP.PrimeNorm.S) : v 1 * Real.log (n:ℕ) = CRALP.FarPole.thS n := by
  unfold v CRALP.FarPole.thS
  push_cast
  ring

lemma encl_phase (n : ↥CRALP.PrimeNorm.S) :
    Encl (sinB n) (Real.sin (CRALP.FarPole.thS n))
      ∧ Encl (cosB n) (Real.cos (CRALP.FarPole.thS n)) := by
  have d := primeData n n.2
  have h := trigB_sound (n := (n:ℕ)) (encl_v 1) d.1 (farChk1 d.2.2.2.2.2).1
  rw [thS_log] at h
  exact h

lemma encl_sin1 (n : ↥CRALP.PrimeNorm.S) :
    Encl (absB (sinB n)) |Real.sin (CRALP.FarPole.thS n)| ∧ 0 < (absB (sinB n)).lo :=
  ⟨encl_absB (encl_phase n).1, (farChk1 (primeData n n.2).2.2.2.2.2).2.1⟩

lemma encl_th2 (n : ↥CRALP.PrimeNorm.S) :
    Encl (th2B n) |Real.sin (2 * CRALP.FarPole.thS n)| ∧ 0 < (th2B n).lo := by
  refine ⟨?_, (farChk1 (primeData n n.2).2.2.2.2.2).2.2.1⟩
  have p := encl_phase n
  have e : Real.sin (2 * CRALP.FarPole.thS n)
      = 2 * (Real.sin (CRALP.FarPole.thS n) * Real.cos (CRALP.FarPole.thS n)) := by
    rw [Real.sin_two_mul]
    ring
  rw [e]
  exact encl_absB (encl_two (encl_mul p.1 p.2))

lemma encl_pairs (n m : ↥CRALP.PrimeNorm.S) (h : (n:ℕ) ≠ (m:ℕ)) :
    (Encl (difB n m) |Real.sin (CRALP.FarPole.thS n - CRALP.FarPole.thS m)| ∧ 0 < (difB n m).lo)
      ∧ (Encl (addB n m) |Real.sin (CRALP.FarPole.thS n + CRALP.FarPole.thS m)|
        ∧ 0 < (addB n m).lo) := by
  have c := (farChk1 (primeData n n.2).2.2.2.2.2).2.2.2 m (primeData m m.2).2.2.2.2.2 h
  have p := encl_phase n
  have q := encl_phase m
  refine ⟨⟨?_, c.1⟩, ⟨?_, c.2⟩⟩
  · rw [Real.sin_sub]
    exact encl_absB (encl_sub (encl_mul p.1 q.2) (encl_mul p.2 q.1))
  · rw [Real.sin_add]
    exact encl_absB (encl_add (encl_mul p.1 q.2) (encl_mul p.2 q.1))

lemma encl_kern (e : Bool) (i k : ↥CRALP.PrimeNorm.S) :
    Encl (kernB e i k)
      (CRALP.FarOsc.kern (if e then 2047 else 2048) CRALP.FarPole.thS i k) := by
  have hJ : (0:ℤ) < jQ e := by cases e <;> decide
  have J : ((jQ e : ℤ):ℝ) = (if e then 2047 else 2048) := by
    cases e <;> norm_num [jQ]
  have inv : Encl (ofQ 1 (jQ e * jQ e)) (1 / (if e then (2047:ℝ) else 2048)^2) := by
    refine encl_q _ _ (mul_pos hJ hJ) _ ?_
    rw [Int.cast_one, Int.cast_mul, J, sq]
  have half' : Encl (ofQ 1 (2 * jQ e)) (1 / (2 * (if e then (2047:ℝ) else 2048))) := by
    refine encl_q _ _ (by omega) _ ?_
    rw [Int.cast_one, Int.cast_mul, J]
    norm_num
  unfold kernB CRALP.FarOsc.kern
  by_cases h : i = k
  · subst h
    rw [if_pos (beq_self_eq_true _), if_pos rfl]
    have t := encl_th2 i
    have d := encl_divP inv t.1 t.2
    rw [div_div] at d
    exact encl_half (encl_add half' d)
  · have ne : (i:ℕ) ≠ (k:ℕ) := fun c => h (Subtype.ext c)
    rw [if_neg (by simpa using ne), if_neg h]
    have p := encl_pairs i k ne
    have d1 := encl_divP inv p.1.1 p.1.2
    have d2 := encl_divP inv p.2.1 p.2.2
    rw [div_div] at d1 d2
    exact encl_half (encl_add d1 d2)

/-! ## The series norms -/

lemma nf_root {p q : ℕ} {b : Box} (h : nfOk p q b = true) :
    Encl b (Real.sqrt ((p:ℝ)/q)) := by
  unfold nfOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hq, h0⟩, h1⟩, h3⟩, h4⟩ := h
  have qR : (0:ℝ) < q := by exact_mod_cast hq
  have g : (0:ℝ) < (gS:ℝ) := by rw [gS_cast]; positivity
  have c3 : (b.lo:ℝ) * b.lo * q ≤ p * gS * gS := by exact_mod_cast h3
  have c4 : (p:ℝ) * gS * gS ≤ b.hi * b.hi * q := by exact_mod_cast h4
  have l0 : (0:ℝ) ≤ b.lo := by exact_mod_cast h0
  have u0 : (0:ℝ) ≤ b.hi := by exact_mod_cast h1
  have s0 : (0:ℝ) ≤ (p:ℝ)/q := div_nonneg (Nat.cast_nonneg p) qR.le
  have e : Real.sqrt ((p:ℝ)/q) * gS = Real.sqrt ((p:ℝ) * gS * gS / q) := by
    have r : (p:ℝ) * gS * gS / q = (p:ℝ)/q * (gS:ℝ)^2 := by ring
    rw [r, Real.sqrt_mul s0, Real.sqrt_sq g.le]
  rw [encl_iff, e]
  constructor
  · refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ qR, sq]
    exact c3
  · rw [Real.sqrt_le_left u0, div_le_iff₀ qR, sq]
    exact c4

theorem encl_nf (l k : ℕ) (hl : l < 33) (hk : k = 2 ∨ k = 3) :
    Encl (nfAt (nfL k) l) (CRALP.FarSeries.Nf (2*l+k) * (1214:ℝ)^(2*l)) := by
  have ok : nfOk (nfP l k) (nfQ l k) (nfAt (nfL k) l) = true := by
    rcases hk with rfl | rfl
    · exact List.all_eq_true.1 nf2_chk l (List.mem_range.2 hl)
    · exact List.all_eq_true.1 nf3_chk l (List.mem_range.2 hl)
  have h := nf_root ok
  have T : (0:ℝ) ≤ (1214:ℝ)^(2*l) := by positivity
  have e : Real.sqrt ((nfP l k : ℝ)/(nfQ l k))
      = CRALP.FarSeries.Nf (2*l+k) * (1214:ℝ)^(2*l) := by
    unfold CRALP.FarSeries.Nf
    set s := 2*l+k with hs
    have X : (0:ℝ) ≤ (11/15)^(2*s) / (2 * ((2*s-1 : ℕ) : ℝ) * 2047 ^ (2*s-1)) := by positivity
    have r : (nfP l k : ℝ)/(nfQ l k)
        = (11/15)^(2*s) / (2 * ((2*s-1 : ℕ) : ℝ) * 2047 ^ (2*s-1)) * ((1214:ℝ)^(2*l))^2 := by
      have p4 : ((1214:ℝ)^(2*l))^2 = (1214:ℝ)^(4*l) := by
        rw [← pow_mul]
        congr 1
        omega
      unfold nfP nfQ
      rw [← hs, p4]
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, div_div]
    rw [r, Real.sqrt_mul X, Real.sqrt_sq T]
  rwa [e] at h

/-! ## The generator coefficient without the prime phases -/

lemma encl_AG (e : Bool) (j : ℕ) (hj : 1 ≤ j) (hok : (freqCalc e j).2 = true) :
    Encl (gsub (freqCalc e j).1.a (freqCalc e j).1.t) (CRALP.FarCoeff.AG e j) := by
  have h := freq_sound e j hj hok
  have d := encl_sub h.2.1 h.2.2
  rw [CRALP.FarCoeff.AI_split, add_sub_cancel_right] at d
  exact d

end CRALP.Freq

#print axioms CRALP.Freq.encl_d0
#print axioms CRALP.Freq.encl_dc
#print axioms CRALP.Freq.encl_e2
#print axioms CRALP.Freq.encl_logJ
#print axioms CRALP.Freq.encl_gam2
#print axioms CRALP.Freq.encl_gam3
#print axioms CRALP.Freq.encl_pr2
#print axioms CRALP.Freq.encl_pr3
#print axioms CRALP.Freq.encl_wbt
#print axioms CRALP.Freq.encl_phase
#print axioms CRALP.Freq.encl_kern
#print axioms CRALP.Freq.encl_nf
#print axioms CRALP.Freq.encl_AG
