import FreqPoleSound
import FreqPPCore

/-! Soundness of the pole-pole ranges: `bppB` and `cppB` contain `bE e none none` and
`cE e none none`. No flags: the statement is unconditional. -/

namespace CRALP.Freq

open Finset CRALP.Pilot CRALP.Assembly CRALP.GammaSine CRALP.GammaEntries CRALP.Coefficients
  CRALP.Entries CRALP.Digamma CRALP.PoleGamma
open scoped Real BigOperators

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

lemma sumB_sound {g : ℕ → Box} {t : ℕ → ℝ} : ∀ n : ℕ, (∀ i < n, Encl (g i) (t i)) →
    Encl (sumB g n) (∑ i ∈ range n, t i)
  | 0, _ => by simpa [sumB] using encl_zero
  | n+1, h => by
    unfold sumB
    simp only [forceB_eq]
    rw [sum_range_succ]
    exact encl_add (sumB_sound n (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

lemma block_sum (h : ℕ → ℝ) : ∀ K : ℕ,
    ∑ k ∈ range K, ∑ i ∈ range 32, h (32*k+i) = ∑ m ∈ range (32*K), h m
  | 0 => by simp
  | K+1 => by
    rw [sum_range_succ, block_sum h K, show 32*(K+1) = 32*K+32 by ring, sum_range_add h (32*K) 32]

lemma pair_split (f : ℕ → ℝ) : ∀ M : ℕ,
    ∑ i ∈ range (2*M+1), f i = f 0 + ∑ m ∈ range M, (f (2*m+1) + f (2*m+2))
  | 0 => by simp
  | M+1 => by
    rw [show 2*(M+1)+1 = 2*M+1+1+1 by ring, sum_range_succ, sum_range_succ, pair_split f M,
      sum_range_succ (fun m => f (2*m+1) + f (2*m+2)) M, show 2*M+1+1 = 2*M+2 by ring]
    ring

lemma sqrt_exp (x : ℝ) (hx : 0 < x) : Real.sqrt x = Real.exp (Real.log x / 2) := by
  have h : x = Real.exp (Real.log x / 2) * Real.exp (Real.log x / 2) := by
    rw [← Real.exp_add, add_halves, Real.exp_log hx]
  calc Real.sqrt x
      = Real.sqrt (Real.exp (Real.log x / 2) * Real.exp (Real.log x / 2)) := by rw [← h]
    _ = _ := Real.sqrt_mul_self (Real.exp_pos _).le

noncomputable def ppR (e : Bool) (n : ℕ) : ℝ :=
  W n * (2 * Real.sinh (a - Real.log n / 2)
    + sg e * ((2*a - Real.log n) * Real.cosh (Real.log n / 2)))

lemma encl_ppTerm (e : Bool) {n : ℕ} (n0 : (0:ℝ) < n) (hL : Encl (logL n) (Real.log n))
    (hW : Encl (wL n) (W n)) (hr : Encl (rootN n) (Real.sqrt n) ∧ 0 < (rootN n).lo) :
    Encl (ppTerm e n) (ppR e n) := by
  have s := sqrt_exp (n:ℝ) n0
  have c115 : Encl (ofQ 11 5) (11/5) := encl_q 11 5 (by norm_num) _ (by norm_num)
  have x := encl_sub (encl_divP encl_expA hr.1 hr.2) (encl_mul hr.1 encl_e1)
  have y := encl_mul (encl_sub c115 hL) (encl_half (encl_add hr.1 (encl_divP encl_one hr.1 hr.2)))
  have e1 : Real.exp (a - Real.log n / 2) = Real.exp (11/10) / Real.sqrt n := by
    rw [s, ← Real.exp_sub]
    congr 1
    unfold a
    ring
  have e2 : Real.exp (-(a - Real.log n / 2)) = Real.sqrt n * Real.exp (-11/10) := by
    rw [s, ← Real.exp_add]
    congr 1
    unfold a
    ring
  have e3 : Real.exp (-(Real.log n / 2)) = 1 / Real.sqrt n := by
    rw [s, Real.exp_neg, one_div]
  have two : 2 * Real.sinh (a - Real.log n / 2)
      = Real.exp (11/10) / Real.sqrt n - Real.sqrt n * Real.exp (-11/10) := by
    rw [Real.sinh_eq, e1, e2]
    ring
  have ch : (2*a - Real.log n) * Real.cosh (Real.log n / 2)
      = (11/5 - Real.log n) * ((Real.sqrt n + 1 / Real.sqrt n) / 2) := by
    rw [Real.cosh_eq, e3, ← s, show 2*a = (11/5 : ℝ) by unfold a; norm_num]
  unfold ppTerm ppR
  simp only [forceB_eq]
  rw [two, ch]
  cases e
  · simp only [Bool.false_eq_true, if_false]
    have h := encl_mul hW (encl_sub x y)
    have eq : ∀ u v w : ℝ, w * (u - v) = w * (u + sg false * v) := by
      intro u v w
      unfold sg
      simp only [Bool.false_eq_true, if_false]
      ring
    rw [eq] at h
    exact h
  · simp only [if_true]
    have eq : ∀ u v w : ℝ, w * (u + v) = w * (u + sg true * v) := by
      intro u v w
      unfold sg
      simp only [if_true]
      ring
    have h := encl_mul hW (encl_add x y)
    rw [eq] at h
    exact h

lemma encl_ppP (e : Bool) : Encl (ppP e) (CRALP.Assemble.pPP e) := by
  obtain ⟨l2, l3, l4, l5, l7, l8, l9⟩ := encl_logL
  obtain ⟨w2, w3, w4, w5, w7, w8, w9⟩ := encl_W
  obtain ⟨r2, r3, r4, r5, r7, r8, r9⟩ := encl_rootN
  have e' : CRALP.Assemble.pPP e
      = ppR e 2 + (ppR e 3 + (ppR e 4 + (ppR e 5 + (ppR e 7 + (ppR e 8 + ppR e 9))))) := by
    have d : CRALP.Assemble.pPP e = ∑ n ∈ CRALP.PrimeNorm.S, ppR e n := rfl
    rw [d]
    unfold CRALP.PrimeNorm.S
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  rw [e']
  exact encl_add (encl_ppTerm e (by norm_num) (by exact_mod_cast l2) w2 r2)
    (encl_add (encl_ppTerm e (by norm_num) (by exact_mod_cast l3) w3 r3)
    (encl_add (encl_ppTerm e (by norm_num) (by exact_mod_cast l4) w4 r4)
    (encl_add (encl_ppTerm e (by norm_num) (by exact_mod_cast l5) w5 r5)
    (encl_add (encl_ppTerm e (by norm_num) (by exact_mod_cast l7) w7 r7)
    (encl_add (encl_ppTerm e (by norm_num) (by exact_mod_cast l8) w8 r8)
    (encl_ppTerm e (by norm_num) (by exact_mod_cast l9) w9 r9))))))

noncomputable def kh1 : ℝ :=
  (Real.exp (-(11/20)) / 2) * (Real.exp (-(11/20)) / 2)
    * (Real.exp (11/10) * Real.exp (11/10) - 1 - 11/5)
noncomputable def kh2 : ℝ :=
  (Real.exp (-(11/20)) / 2) * (Real.exp (11/20) / 2)
    * (121/50 + 11/5 - 1 + Real.exp (-11/10) * Real.exp (-11/10))
noncomputable def kh3 : ℝ :=
  (Real.exp (11/20) / 2) * (Real.exp (11/20) / 2)
    * (1 - 16/5 * (Real.exp (-11/10) * Real.exp (-11/10)))

lemma Kh_split (e : Bool) : Kh e = 2 * (kh1 + sg e * kh2 + kh3) := by
  have x1 : Real.exp (-a/2) = Real.exp (-(11/20)) := by rw [half_a]
  have x2 : Real.exp (a/2) = Real.exp (11/20) := by
    rw [show a/2 = (11/20 : ℝ) by unfold a; norm_num]
  have x3 : Real.exp (2*a) = Real.exp (11/10) * Real.exp (11/10) := by
    rw [← Real.exp_add]
    congr 1
    unfold a
    norm_num
  have x4 : Real.exp (-(2*a)) = Real.exp (-11/10) * Real.exp (-11/10) := by
    rw [← Real.exp_add]
    congr 1
    unfold a
    norm_num
  have x5 : 2*a = (11/5 : ℝ) := by unfold a; norm_num
  unfold Kh kh1 kh2 kh3
  rw [x1, x2, x3, x4, x5]
  unfold sg
  cases e <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ring

lemma encl_kh (e : Bool) : Encl (khB e) (Kh e) := by
  have qm := encl_half encl_expNegHalf
  have qp := encl_half encl_expHalf
  have c115 : Encl (ofQ 11 5) (11/5) := encl_q 11 5 (by norm_num) _ (by norm_num)
  have c12150 : Encl (ofQ 121 50) (121/50) := encl_q 121 50 (by norm_num) _ (by norm_num)
  have c165 : Encl (ofQ 16 5) (16/5) := encl_q 16 5 (by norm_num) _ (by norm_num)
  have em := encl_mul encl_e1 encl_e1
  have t1 : Encl khT1 kh1 :=
    encl_mul (encl_mul qm qm) (encl_sub (encl_sub (encl_mul encl_expA encl_expA) encl_one) c115)
  have t2 : Encl khT2 kh2 :=
    encl_mul (encl_mul qm qp) (encl_add (encl_sub (encl_add c12150 c115) encl_one) em)
  have t3 : Encl khT3 kh3 := encl_mul (encl_mul qp qp) (encl_sub encl_one (encl_mul c165 em))
  have s : Encl (if e then khT2 else gneg khT2) (sg e * kh2) := by
    cases e
    · have h := encl_neg t2
      simpa [sg] using h
    · simpa [sg] using t2
  rw [Kh_split]
  exact encl_two (encl_add (encl_add t1 s) t3)

lemma encl_s4 : Encl s4B S4c := by
  have p := encl_divN (d := 6) (by norm_num) (encl_mul encl_pi encl_pi)
  have p' : Encl (divN (gmul piL piL) 6) (π^2/6) := by
    rw [sq]
    simpa using p
  exact encl_sub (encl_sub p' encl_one) (encl_two (encl_sub encl_one encl_logL.1))

lemma encl_gppC (e : Bool) (n : ℕ) : Encl (gppC e n) (gpp e n) := by
  unfold gppC
  simp only [forceB_eq]
  have h1 := encl_e1
  have base := encl_mul (encl_mul (encl_mul h1 h1) (encl_mul h1 h1)) h1
  have exb := powB_sound encl_e4 n _ _ base
  rw [← ex_split] at exb
  have bet : Encl (ofQ (4*(n:ℤ)+5) 2) (bm (n+1)) := by
    refine encl_q _ 2 (by norm_num) _ ?_
    unfold bm
    push_cast
    ring
  have den : Encl (ofQ ((4*(n:ℤ)+5)*(4*(n:ℤ)+5) - 1) 4) (bm (n+1) ^ 2 - 1/4) := by
    refine encl_q _ 4 (by norm_num) _ ?_
    unfold bm
    push_cast
    ring
  have d0 : 0 < (ofQ ((4*(n:ℤ)+5)*(4*(n:ℤ)+5) - 1) 4).lo := by
    refine ofQ_lo_pos _ _ (by norm_num) ?_
    have n0 : (0:ℤ) ≤ n := Int.natCast_nonneg n
    have k : 4 ≤ (4*(n:ℤ)+5)*(4*(n:ℤ)+5) - 1 := by nlinarith
    have g : (1:ℤ) ≤ gS := by decide +kernel
    calc (4:ℤ) = 4 * 1 := by norm_num
      _ ≤ ((4*(n:ℤ)+5)*(4*(n:ℤ)+5) - 1) * gS := mul_le_mul k g (by norm_num) (by omega)
  have num := encl_sub (encl_mul bet (encl_b0 e)) (encl_b1 e)
  have t := encl_divP (encl_divP (encl_mul (encl_mul exb num) num) den d0) den d0
  have eq : ∀ x y z : ℝ, x * y * y / z / z = x * y^2 / z^2 := by
    intro x y z
    rw [div_div, ← sq, mul_assoc, ← sq]
  rw [eq] at t
  exact t

lemma ex_le_geo (m : ℕ) : ex (bm (m+44+1)) ≤ Real.exp (-22/5) ^ 44 * Real.exp (-22/5) ^ m := by
  set q := Real.exp (-22/5) with hq
  have q0 : 0 ≤ q := (Real.exp_pos _).le
  have e1 : Real.exp (-11/10) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have e0 : 0 ≤ Real.exp (-11/10) := (Real.exp_pos _).le
  rw [ex_split, ← hq, ← pow_add, add_comm 44 m]
  have five : Real.exp (-11/10) * Real.exp (-11/10)
      * (Real.exp (-11/10) * Real.exp (-11/10)) * Real.exp (-11/10) ≤ 1 := by
    have two : Real.exp (-11/10) * Real.exp (-11/10) ≤ 1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by norm_num)
    have four : Real.exp (-11/10) * Real.exp (-11/10)
        * (Real.exp (-11/10) * Real.exp (-11/10)) ≤ 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by norm_num)
    exact (mul_le_of_le_one_left e0 four).trans e1
  exact mul_le_of_le_one_left (pow_nonneg q0 _) five

lemma gpp_le (e : Bool) (n : ℕ) : |gpp e n| ≤ ex (bm (n+1)) * 16 := by
  have hb := bm_big n
  have β0 : 0 < bm (n+1) := by linarith
  have q0 : 0 < bm (n+1) ^ 2 - 1/4 := by linarith [q_big n]
  have x0' : 0 < ex (bm (n+1)) := Real.exp_pos _
  have w : |bm (n+1) * b0 e - b1 e| ≤ bm (n+1) * |b0 e| + |b1 e| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos β0]
  have k1 : bm (n+1) ≤ bm (n+1) ^ 2 - 1/4 := by nlinarith
  have k2 : 1 ≤ bm (n+1) ^ 2 - 1/4 := by linarith [q_big n]
  have m : bm (n+1) * |b0 e| + |b1 e| ≤ (|b0 e| + |b1 e|) * (bm (n+1) ^ 2 - 1/4) := by
    nlinarith [mul_le_mul_of_nonneg_right k1 (abs_nonneg (b0 e)),
      mul_le_mul_of_nonneg_right k2 (abs_nonneg (b1 e))]
  have num : |bm (n+1) * b0 e - b1 e| ≤ 4 * (bm (n+1) ^ 2 - 1/4) :=
    w.trans (m.trans (mul_le_mul_of_nonneg_right (abs_b01 e) q0.le))
  have sqb : (bm (n+1) * b0 e - b1 e) ^ 2 ≤ 16 * (bm (n+1) ^ 2 - 1/4) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) num 2
    have h' : (4 * (bm (n+1) ^ 2 - 1/4)) ^ 2 = 16 * (bm (n+1) ^ 2 - 1/4) ^ 2 := by ring
    rw [sq_abs, h'] at h
    exact h
  unfold gpp
  rw [abs_of_nonneg (div_nonneg (mul_nonneg x0'.le (sq_nonneg _)) (sq_nonneg _)),
    div_le_iff₀ (pow_pos q0 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left sqb x0'.le

lemma gpp_tail (e : Bool) :
    |(∑' n, gpp e n) - ∑ i ∈ range 44, gpp e i| ≤ (1:ℝ)/(10:ℝ)^80 := by
  have hs : Summable (gpp e) := gpp_summable e
  have split : (∑' n, gpp e n) = ∑ i ∈ range 44, gpp e i + ∑' m, gpp e (m+44) :=
    (hs.sum_add_tsum_nat_add 44).symm
  set q := Real.exp (-22/5) with hq
  have q0 : 0 ≤ q := (Real.exp_pos _).le
  have q1 : q ≤ 13/1000 := q_le
  have qlt : q < 1 := by linarith
  have bnd : ∀ m, ‖gpp e (m+44)‖ ≤ 16 * q^44 * q^m := by
    intro m
    rw [Real.norm_eq_abs]
    refine (gpp_le e (m+44)).trans ?_
    calc ex (bm (m+44+1)) * 16 ≤ (q^44 * q^m) * 16 :=
          mul_le_mul_of_nonneg_right (ex_le_geo m) (by norm_num)
      _ = 16 * q^44 * q^m := by ring
  have g := (hasSum_geometric_of_lt_one q0 qlt).mul_left (16 * q^44)
  have le1 := tsum_of_norm_bounded g bnd
  have inv2 : (1-q)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have num : 16 * q^44 * (1-q)⁻¹ ≤ 1/(10:ℝ)^80 := by
    calc 16 * q^44 * (1-q)⁻¹ ≤ 16 * (13/1000:ℝ)^44 * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q0 q1 44) (by norm_num)) inv2
            (inv_nonneg.2 (by linarith)) (by positivity)
      _ ≤ 1/(10:ℝ)^80 := by norm_num
  rw [split, add_sub_cancel_left, ← Real.norm_eq_abs]
  exact le1.trans num

lemma encl_gppS (e : Bool) : Encl (gppS e) (∑' n, gpp e n) := by
  have r := sumB_sound (g := gppC e) (t := gpp e) 44 (fun i _ => encl_gppC e i)
  unfold gppS
  refine encl_widen r ?_
  rw [gS_cast, Int.cast_one]
  exact gpp_tail e

lemma encl_jtail (e : Bool) : Encl (jtailB e) (jtail e) := by
  have b0' := encl_b0 e
  have b1' := encl_b1 e
  have t1 := encl_neg (encl_mul (encl_half (encl_bm e)) encl_s2)
  have t2 := encl_two (encl_mul (encl_mul b0' b0') encl_s1)
  have t3 := encl_two (encl_mul (encl_sub (encl_quarter (encl_mul b0' b0')) (encl_mul b1' b1'))
    encl_s4)
  have g := encl_two (encl_gppS e)
  have gs : Encl (if e then scale 2 (gppS e) else gneg (scale 2 (gppS e)))
      (sg e * (2 * ∑' n, gpp e n)) := by
    cases e
    · have h := encl_neg g
      simpa [sg] using h
    · simpa [sg] using g
  have h := encl_sub (encl_add (encl_add t1 t2) t3) gs
  have eq : jtail e
      = -(CRALP.PoleGamma.Bm e / 2 * S2c) + 2 * (b0 e * b0 e * S1c)
        + 2 * ((b0 e * b0 e / 4 - b1 e * b1 e) * S4c) - sg e * (2 * ∑' n, gpp e n) := by
    unfold jtail
    ring
  rw [eq]
  exact h

theorem bpp_sound (e : Bool) : Encl (bppB e) (CRALP.Assemble.bE e none none) := by
  have d : CRALP.Assemble.bE e none none
      = 2 * sg e * CRALP.PoleGamma.Bm e * CRALP.PoleGamma.Bm e - CRALP.Assemble.pPP e
        + (gammaBracket 0 * CRALP.PoleGamma.Bm e + (4 * CRALP.PoleGamma.Bm e - Kh e) + jtail e) := rfl
  have bm' := encl_bm e
  have sq' := encl_two (encl_mul bm' bm')
  have sg' : Encl (if e then scale 2 (gmul (bmB e) (bmB e)) else gneg (scale 2 (gmul (bmB e) (bmB e))))
      (sg e * (2 * (CRALP.PoleGamma.Bm e * CRALP.PoleGamma.Bm e))) := by
    cases e
    · have h := encl_neg sq'
      simpa [sg] using h
    · simpa [sg] using sq'
  have four : Encl (scale 4 (bmB e)) (4 * CRALP.PoleGamma.Bm e) := by
    simpa using encl_scale (k := 4) (by norm_num) bm'
  have h := encl_add (encl_sub sg' (encl_ppP e))
    (encl_add (encl_add (encl_mul encl_g0 bm') (encl_sub four (encl_kh e))) (encl_jtail e))
  have eq : CRALP.Assemble.bE e none none
      = sg e * (2 * (CRALP.PoleGamma.Bm e * CRALP.PoleGamma.Bm e)) - CRALP.Assemble.pPP e
        + (gammaBracket 0 * CRALP.PoleGamma.Bm e + (4 * CRALP.PoleGamma.Bm e - Kh e) + jtail e) := by
    rw [d]
    ring
  rw [eq]
  exact h

lemma jOf_pos (e : Bool) (m : ℕ) : 1 ≤ jOf e m := by
  unfold jOf
  split <;> omega

lemma encl_cmTerm (e : Bool) (j : ℕ) (hj : 1 ≤ j) :
    Encl (cmTerm e j) ((CRALP.Comparator.Dcap j - (21/8 + CRALP.Reduce.dc)) * (cm e j * cm e j)) := by
  unfold cmTerm
  simp only [forceB_eq]
  have encv := encl_v j
  have v0 := vB_lo j
  have encv2 : Encl (gmul (vB j) (vB j)) (v j * v j) := encl_mul encv encv
  have v2lo : 0 ≤ (gmul (vB j) (vB j)).lo := sq_lo_nonneg v0 (lo_le_hi encv)
  have encD : Encl (ofQ (dcapQ j).1 (dcapQ j).2) (CRALP.Comparator.Dcap j) := by
    have dc := dcap_eq j
    rw [dc.1]
    exact encl_ofQ _ dc.2
  have k : Encl kB (21/8 + CRALP.Reduce.dc) := by
    refine encl_q _ _ (by norm_num) _ ?_
    unfold CRALP.Reduce.dc
    norm_num
  exact encl_mul (encl_sub encD k) (encl_cm2 e j encv2 v2lo)

noncomputable def cR (e : Bool) (i : ℕ) : ℝ :=
  (CRALP.Comparator.Dcap i - (21/8 + CRALP.Reduce.dc)) * CRALP.Assemble.pc e i ^ 2

lemma cR_pair (e : Bool) (m : ℕ) : cR e (2*m+1) + cR e (2*m+2)
    = (CRALP.Comparator.Dcap (jOf e m) - (21/8 + CRALP.Reduce.dc))
      * (cm e (jOf e m) * cm e (jOf e m)) := by
  have odd : -((-1 : ℝ) ^ (2*m+1)) = 1 := by
    rw [pow_succ, pow_mul]
    norm_num
  have even : -((-1 : ℝ) ^ (2*m+2)) = -1 := by
    rw [show 2*m+2 = 2*(m+1) by ring, pow_mul]
    norm_num
  have h1 : 1 ≤ 2*m+1 := by omega
  have h2 : 1 ≤ 2*m+2 := by omega
  have p1 : CRALP.Assemble.pc e (2*m+1) = if e then cm e (2*m+1) else 0 := by
    unfold CRALP.Assemble.pc
    rw [odd]
    cases e <;> norm_num [sg, h1]
  have p2 : CRALP.Assemble.pc e (2*m+2) = if e then 0 else cm e (2*m+2) := by
    unfold CRALP.Assemble.pc
    rw [even]
    cases e <;> norm_num [sg, h2]
  unfold cR
  rw [p1, p2]
  unfold jOf
  cases e <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ring

lemma encl_cmSum (e : Bool) :
    Encl (cmSum e) (∑ i ∈ range 2049, cR e i) := by
  set h : ℕ → ℝ := fun m => (CRALP.Comparator.Dcap (jOf e m) - (21/8 + CRALP.Reduce.dc))
    * (cm e (jOf e m) * cm e (jOf e m)) with hh
  have r : Encl (cmSum e) (∑ k ∈ range 32, ∑ i ∈ range 32, h (32*k+i)) := by
    unfold cmSum
    exact sumB_sound 32 (fun k _ => sumB_sound 32 (fun i _ =>
      encl_cmTerm e (jOf e (32*k+i)) (jOf_pos e _)))
  have z : cR e 0 = 0 := by
    have p : CRALP.Assemble.pc e 0 = 0 := by
      unfold CRALP.Assemble.pc
      exact if_neg (fun c => absurd c.1 (by omega))
    unfold cR
    rw [p]
    ring
  have total : ∑ i ∈ range 2049, cR e i = ∑ m ∈ range 1024, h m := by
    rw [show (2049:ℕ) = 2*1024+1 by norm_num, pair_split (cR e) 1024, z, zero_add]
    exact sum_congr rfl (fun m _ => cR_pair e m)
  rw [total, show (1024:ℕ) = 32*32 by norm_num, ← block_sum h 32]
  exact r

theorem cpp_sound (e : Bool) : Encl (cppB e) (CRALP.Assemble.cE e none none) := by
  have d : CRALP.Assemble.cE e none none
      = (21/8 + CRALP.Reduce.dc) * CRALP.PoleGamma.Bm e + (∑ i ∈ range 2049, cR e i)
        - CRALP.Assemble.pPP e := rfl
  have k : Encl kB (21/8 + CRALP.Reduce.dc) := by
    refine encl_q _ _ (by norm_num) _ ?_
    unfold CRALP.Reduce.dc
    norm_num
  rw [d]
  exact encl_sub (encl_add (encl_mul k (encl_bm e)) (encl_cmSum e)) (encl_ppP e)

end CRALP.Freq

#print axioms CRALP.Freq.encl_ppP
#print axioms CRALP.Freq.encl_kh
#print axioms CRALP.Freq.encl_gppS
#print axioms CRALP.Freq.encl_jtail
#print axioms CRALP.Freq.encl_cmSum
#print axioms CRALP.Freq.bpp_sound
#print axioms CRALP.Freq.cpp_sound
