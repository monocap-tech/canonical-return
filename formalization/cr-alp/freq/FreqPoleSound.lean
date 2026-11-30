import FreqDiagSound
import FreqPoleCore

/-! Soundness of the pole-sine ranges: for every frequency `j ≥ 1` whose internal checks pass, the two
ranges of `poleCalc` contain `bE e j none` and `cE e j none`. -/

namespace CRALP.Freq

open Finset CRALP.Pilot CRALP.Assembly CRALP.GammaSine CRALP.GammaEntries CRALP.Coefficients
  CRALP.Entries CRALP.Digamma CRALP.PoleGamma
open scoped Real BigOperators

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

lemma encl_q (p q : ℤ) (hq : 0 < q) (x : ℝ) (h : (p:ℝ)/q = x) : Encl (ofQ p q) x :=
  h ▸ encl_ofQ p hq

lemma encl_half {b : Box} {x : ℝ} (h : Encl b x) : Encl (divN b 2) (x/2) := by
  simpa using encl_divN (d := 2) (by norm_num) h

lemma encl_quarter {b : Box} {x : ℝ} (h : Encl b x) : Encl (divN b 4) (x/4) := by
  simpa using encl_divN (d := 4) (by norm_num) h

lemma encl_two {b : Box} {x : ℝ} (h : Encl b x) : Encl (scale 2 b) (2*x) := by
  simpa using encl_scale (k := 2) (by norm_num) h

lemma ofQ_lo_pos (p q : ℤ) (hq : 0 < q) (h : q ≤ p * gS) : 0 < (ofQ p q).lo := by
  have h1 : (1:ℤ) ≤ p * gS / q := (Int.le_ediv_iff_mul_le hq).2 (by omega)
  show 0 < p * gS / q
  omega

/-! ## Constant literals -/

lemma encl_expHalf : Encl expHalfL (Real.exp (11/20)) := by
  refine encl_within expHalf_chk (expS_sound (encl_q 11 20 (by norm_num) _ (by norm_num)) ?_)
  rw [abs_of_nonneg (by norm_num)]
  norm_num

lemma encl_expNegHalf : Encl expNegHalfL (Real.exp (-(11/20))) := by
  refine encl_within expNegHalf_chk
    (expS_sound (encl_q (-11) 20 (by norm_num) _ (by norm_num)) ?_)
  rw [abs_neg, abs_of_nonneg (by norm_num)]
  norm_num

lemma encl_expA : Encl expAL (Real.exp (11/10)) := by
  refine encl_within expA_chk (expS_sound (encl_q 11 10 (by norm_num) _ (by norm_num)) ?_)
  rw [abs_of_nonneg (by norm_num)]

lemma encl_rootA : Encl rootAL (Real.sqrt a) ∧ 0 < rootAL.lo := by
  have h := rootA_chk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨?_, h1⟩
  unfold Encl
  have aR : a = 11/10 := by unfold a; norm_num
  have k3 : (rootAL.lo:ℝ) * rootAL.lo * 10 ≤ 11 * (gS:ℝ) * gS := by exact_mod_cast h3
  have k4 : 11 * (gS:ℝ) * gS ≤ (rootAL.hi:ℝ) * rootAL.hi * 10 := by exact_mod_cast h4
  refine CRALP.DirectedInterval.sqrtRounded (a := a) (b := a) ⟨le_rfl, le_rfl⟩
    (div_nonneg (by exact_mod_cast h1.le) gS_posR.le)
    (div_nonneg (by exact_mod_cast h2.le) gS_posR.le) ?_ ?_
  · rw [div_pow, div_le_iff₀ (pow_pos gS_posR 2), aR, sq, sq]
    linarith
  · rw [div_pow, le_div_iff₀ (pow_pos gS_posR 2), aR, sq, sq]
    linarith

lemma encl_psiQ : Encl psiQL (psiR (1/4)) := by
  have h := psiQ_chk
  simp only [Bool.and_eq_true] at h
  have s := (psiRe_sound (y := ⟨0, 0⟩) (Y := 0) encl_zero le_rfl h.2).1
  have e : (Complex.digamma ((1/4 : ℂ) + ((0:ℝ):ℂ) * Complex.I)).re = psiR (1/4) := by
    unfold psiR
    congr 2
    push_cast
    ring
  rw [e] at s
  exact encl_within h.1 s

lemma sh0_sound : ∀ M : ℕ, Encl (sh0 M) (∑ m ∈ range M, 1/((m:ℝ)+1))
  | 0 => by simpa [sh0] using encl_zero
  | M+1 => by
    unfold sh0
    simp only [forceB_eq]
    rw [sum_range_succ]
    refine encl_add (sh0_sound M) (encl_q 1 ((M:ℤ)+1) (by positivity) _ ?_)
    push_cast
    ring

lemma encl_psiOne : Encl psiOneL (psiR 1) := by
  have h := psiOne_chk
  simp only [Bool.and_eq_true] at h
  obtain ⟨hw1, hok⟩ := h
  refine encl_within hw1 ?_
  unfold psiOneC at hok ⊢
  simp only [forceB_eq] at hok ⊢
  set u := ofQ 1 129 with hu
  set w : ℂ := (((129:ℝ)) : ℂ) with hw
  have wre : w.re = 129 := by simp [hw]
  have wi : w⁻¹ = ((((129:ℝ)⁻¹) : ℝ) : ℂ) := by rw [hw, Complex.ofReal_inv]
  have encu : Encl u (129:ℝ)⁻¹ := encl_q 1 129 (by norm_num) _ (by norm_num)
  have encq : Encl2 ⟨gmul u u, ⟨0, 0⟩⟩ (w⁻¹ * w⁻¹) := by
    rw [wi, ← Complex.ofReal_mul]
    exact ⟨by rw [Complex.ofReal_re]; exact encl_mul encu encu,
      by rw [Complex.ofReal_im]; exact encl_zero⟩
  have hS0 := horner_sound (q := ⟨gmul u u, ⟨0, 0⟩⟩) (Q := w⁻¹ * w⁻¹) encq 24 0 (by norm_num)
  set S0 : ℂ := ∑ k ∈ range 24, β k * (w⁻¹)^(2*(k+1)) with hS0d
  have eS0 : ∑ k ∈ range 24, β (0+k) * (w⁻¹ * w⁻¹)^(k+1) = S0 := by
    rw [hS0d]
    refine sum_congr rfl (fun k _ => ?_)
    rw [zero_add, pow_mul, sq]
  rw [eS0] at hS0
  have encN : Encl (ofQ (129*129) 1) ((129:ℝ)^2) :=
    encl_q (129*129) 1 (by norm_num) _ (by norm_num)
  have eln := lnB_sound encN (by positivity) hok
  have wU : w ∈ U := by
    show 1 < w.re
    rw [wre]
    norm_num
  have nsq : Complex.normSq w = (129:ℝ)^2 := by
    rw [hw, Complex.normSq_ofReal, sq]
  have logre : (Complex.log w).re = Real.log ((129:ℝ)^2) / 2 := by
    rw [Complex.log_re, Complex.norm_def, nsq, Real.log_sqrt (by positivity)]
  have ure : (w⁻¹).re = (129:ℝ)⁻¹ := by rw [wi, Complex.ofReal_re]
  have Ere : (E 24 w).re = Real.log ((129:ℝ)^2) / 2 - (129:ℝ)⁻¹ / 2 - S0.re := by
    unfold E
    have h2 : ((1/2 : ℂ) * w⁻¹).re = (w⁻¹).re / 2 := by
      rw [show (1/2 : ℂ) = (((1/2 : ℝ)) : ℂ) by norm_num, Complex.re_ofReal_mul]
      ring
    rw [Complex.sub_re, Complex.sub_re, logre, h2, ure, hS0d]
  have encE : Encl (gsub (gsub (divN (lnB (ofQ (129*129) 1)).1 2) (divN u 2))
      (horner ⟨gmul u u, ⟨0, 0⟩⟩ 24 0).re) (E 24 w).re := by
    rw [Ere]
    exact encl_sub (encl_sub (encl_half eln) (encl_half encu)) hS0.1
  have bound : |(Complex.digamma w).re - (E 24 w).re| ≤ ((1000:ℤ):ℝ)/(gS:ℝ) := by
    have h : ‖Complex.digamma w - E 24 w‖
        ≤ CRALP.Digamma.Bm (2*(23+1)) / (((2*23+1 : ℕ) : ℝ)+1) * (w.re⁻¹)^(2*23+1+1) :=
      digamma_bound 23 wU
    have e1 : (2*(23+1) : ℕ) = 48 := by norm_num
    have e2 : (2*23+1+1 : ℕ) = 48 := by norm_num
    have e3 : ((2*23+1 : ℕ) : ℝ)+1 = 48 := by norm_num
    rw [e1, e2, e3, wre] at h
    rw [← Complex.sub_re, gS_cast]
    refine (Complex.abs_re_le_norm _).trans (h.trans ?_)
    have mono : ((129:ℝ)⁻¹)^48 ≤ ((513/4 : ℝ)⁻¹)^48 :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) (by norm_num)) 48
    have nn : (0:ℝ) ≤ CRALP.Digamma.Bm 48 / 48 := by
      unfold CRALP.Digamma.Bm
      positivity
    refine (mul_le_mul_of_nonneg_left mono nn).trans ?_
    simpa using digamma_guard
  have h0 := encl_sub (encl_widen encE bound) (sh0_sound 128)
  set z : ℂ := (((1:ℝ)) : ℂ) with hz
  have zpos : 0 < z.re := by rw [hz, Complex.ofReal_re]; norm_num
  have hw' : z + ((128:ℕ):ℂ) = w := by
    rw [hz, hw]
    push_cast
    norm_num
  have term : ∀ m : ℕ, ((z + (m:ℂ))⁻¹).re = 1/((m:ℝ)+1) := by
    intro m
    rw [show z + (m:ℂ) = (((m:ℝ)+1 : ℝ) : ℂ) by rw [hz]; push_cast; ring, ← Complex.ofReal_inv,
      Complex.ofReal_re, one_div]
  have shift : psiR 1 = (Complex.digamma w).re - ∑ m ∈ range 128, 1/((m:ℝ)+1) := by
    have hr := Complex.digamma_apply_add_nat (notPole zpos) 128
    rw [hw'] at hr
    have hi := congrArg Complex.re hr
    rw [Complex.add_re, Complex.re_sum, sum_congr rfl (fun m _ => term m)] at hi
    unfold psiR
    rw [← hz]
    linarith
  rw [shift]
  exact h0

/-! ## Closed forms of the constants -/

lemma S2_closed : S2c = 2 * psiR (1/4) - 2 * psiR 1 + 2 * Real.log 2 + 6 := by
  have h54 : psiR (5/4) = psiR (1/4) + 4 := by
    unfold psiR
    have hp : 0 < ((((1/4 : ℝ)) : ℂ)).re := by rw [Complex.ofReal_re]; norm_num
    rw [show (((5/4 : ℝ)) : ℂ) = (((1/4 : ℝ)) : ℂ) + 1 by push_cast; norm_num,
      Complex.digamma_apply_add_one _ (notPole hp), Complex.add_re, ← Complex.ofReal_inv,
      Complex.ofReal_re]
    norm_num
  have hlog : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hhalf : Complex.digamma (1/2) =
      (((-2 * Real.log 2 - Real.eulerMascheroniConstant : ℝ)) : ℂ) := by
    rw [Complex.digamma_one_half, hlog]
    push_cast
    ring
  have h32 : Complex.digamma (((3/2 : ℝ)) : ℂ) =
      (((-2 * Real.log 2 - Real.eulerMascheroniConstant + 2 : ℝ)) : ℂ) := by
    have hp : 0 < ((1/2 : ℂ)).re := by norm_num
    rw [show (((3/2 : ℝ)) : ℂ) = (1/2 : ℂ)+1 by norm_num,
      Complex.digamma_apply_add_one _ (notPole hp), hhalf]
    push_cast
    norm_num
  have h1 : Complex.digamma (((1 : ℝ)) : ℂ) =
      (((-Real.eulerMascheroniConstant : ℝ)) : ℂ) := by
    rw [Complex.ofReal_one, Complex.digamma_one]
    push_cast
    ring
  have p32 : psiR (3/2) = psiR 1 - 2 * Real.log 2 + 2 := by
    unfold psiR
    rw [h32, h1, Complex.ofReal_re, Complex.ofReal_re]
    ring
  unfold S2c
  rw [h54, p32]
  ring

lemma encl_s1 : Encl s1B S1c := encl_sub encl_one encl_logL.1

lemma encl_s2 : Encl s2B S2c := by
  rw [S2_closed]
  have six : Encl (ofQ 6 1) 6 := encl_q 6 1 (by norm_num) _ (by norm_num)
  exact encl_add (encl_add (encl_sub (encl_two encl_psiQ) (encl_two encl_psiOne))
    (encl_two encl_logL.1)) six

lemma encl_g0 : Encl g0B (gammaBracket 0) := by
  have e : gammaBracket 0 = psiR (1/4) - Real.log π := by
    rw [gammaBracket_eq, zv_zero]
    rfl
  rw [e]
  exact encl_sub encl_psiQ encl_logPi

/-! ## Quantities of one sector -/

lemma half_a : -a/2 = -(11/20 : ℝ) := by unfold a; norm_num

lemma encl_b0 (e : Bool) : Encl (b0B e) (b0 e) := by
  unfold b0 P b0B
  cases e
  · simp only [Bool.false_eq_true, if_false]
    rw [half_a, Real.sinh_eq, neg_neg]
    exact encl_half (encl_sub encl_expNegHalf encl_expHalf)
  · simp only [if_true]
    rw [half_a, Real.cosh_eq, neg_neg, add_comm (Real.exp _)]
    exact encl_half (encl_add encl_expHalf encl_expNegHalf)

lemma encl_b1 (e : Bool) : Encl (b1B e) (b1 e) := by
  unfold b1 P' b1B
  cases e
  · simp only [Bool.false_eq_true, if_false]
    rw [half_a, Real.cosh_eq, neg_neg]
    have h := encl_quarter (encl_add encl_expHalf encl_expNegHalf)
    have eq : (Real.exp (11/20) + Real.exp (-(11/20))) / 4
        = (Real.exp (-(11/20)) + Real.exp (11/20)) / 2 / 2 := by ring
    rwa [eq] at h
  · simp only [if_true]
    rw [half_a, Real.sinh_eq, neg_neg]
    have h := encl_quarter (encl_sub encl_expNegHalf encl_expHalf)
    have eq : (Real.exp (-(11/20)) - Real.exp (11/20)) / 4
        = (Real.exp (-(11/20)) - Real.exp (11/20)) / 2 / 2 := by ring
    rwa [eq] at h

lemma sinh_a : Real.sinh a = (Real.exp (11/10) - Real.exp (-11/10)) / 2 := by
  rw [Real.sinh_eq, show a = 11/10 by unfold a; norm_num,
    show (-(11/10) : ℝ) = -11/10 by norm_num]

lemma encl_bm (e : Bool) : Encl (bmB e) (CRALP.PoleGamma.Bm e) := by
  have s : Encl (divN (gsub expAL e1L) 2) (Real.sinh a) := by
    rw [sinh_a]
    exact encl_half (encl_sub encl_expA encl_e1)
  have c : Encl (ofQ 11 10) a := encl_q 11 10 (by norm_num) _ (by unfold a; norm_num)
  unfold CRALP.PoleGamma.Bm bmB
  cases e
  · have h := encl_sub s c
    have eq : Real.sinh a - a = Real.sinh a + sg false * a := by simp [sg]; ring
    rw [eq] at h
    exact h
  · have h := encl_add s c
    have eq : Real.sinh a + a = Real.sinh a + sg true * a := by simp [sg]
    rw [eq] at h
    exact h

lemma Ib_res (e : Bool) : Ib e (1/2) = Real.exp (-a/2) * (sg e * CRALP.PoleGamma.Bm e) := by
  have pt : ∀ x : ℝ, P e x * Real.exp (-(1/2) * (x + a))
      = Real.exp (-a/2) * (1 + sg e * Real.exp (-x)) / 2 := by
    intro x
    have s : Real.exp (-(1/2) * (x + a)) = Real.exp (-(x/2)) * Real.exp (-a/2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have one : Real.exp (x/2) * Real.exp (-(x/2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have two : Real.exp (-(x/2)) * Real.exp (-(x/2)) = Real.exp (-x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [s]
    unfold P sg
    cases e
    · simp only [Bool.false_eq_true, if_false]
      rw [Real.sinh_eq]
      linear_combination (Real.exp (-a/2) / 2) * one - (Real.exp (-a/2) / 2) * two
    · simp only [if_true]
      rw [Real.cosh_eq]
      linear_combination (Real.exp (-a/2) / 2) * one + (Real.exp (-a/2) / 2) * two
  have d : ∀ x : ℝ, HasDerivAt
      (fun y => Real.exp (-a/2) * (y - sg e * Real.exp (-y)) / 2)
      (Real.exp (-a/2) * (1 + sg e * Real.exp (-x)) / 2) x := by
    intro x
    have h := (((hasDerivAt_id x).sub
      (((hasDerivAt_id x).neg.exp).const_mul (sg e))).const_mul (Real.exp (-a/2))).div_const 2
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply, id_eq]
    ring
  unfold Ib
  rw [intervalIntegral.integral_congr (g := fun x => Real.exp (-a/2) * (1 + sg e * Real.exp (-x)) / 2)
    (fun x _ => pt x),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  beta_reduce
  unfold CRALP.PoleGamma.Bm
  rw [Real.sinh_eq, neg_neg]
  have s2 : sg e * sg e = 1 := by rw [← sq]; exact sg_sq e
  linear_combination (-(Real.exp (-a/2)) * a) * s2

lemma encl_ib (e : Bool) : Encl (ibB e) (Ib e (1/2)) := by
  have x : Encl (gmul expNegHalfL (bmB e)) (Real.exp (-a/2) * CRALP.PoleGamma.Bm e) := by
    rw [half_a]
    exact encl_mul encl_expNegHalf (encl_bm e)
  rw [Ib_res]
  unfold ibB
  cases e
  · have h := encl_neg x
    have eq : -(Real.exp (-a/2) * CRALP.PoleGamma.Bm false)
        = Real.exp (-a/2) * (sg false * CRALP.PoleGamma.Bm false) := by simp [sg]
    rw [eq] at h
    exact h
  · have eq : Real.exp (-a/2) * CRALP.PoleGamma.Bm true
        = Real.exp (-a/2) * (sg true * CRALP.PoleGamma.Bm true) := by simp [sg]
    rw [eq] at x
    exact x

/-! ## Square roots of the prime powers and `P (log n - a)` -/

lemma encl_rootN :
    (Encl (rootN 2) (Real.sqrt (2:ℕ)) ∧ 0 < (rootN 2).lo)
    ∧ (Encl (rootN 3) (Real.sqrt (3:ℕ)) ∧ 0 < (rootN 3).lo)
    ∧ (Encl (rootN 4) (Real.sqrt (4:ℕ)) ∧ 0 < (rootN 4).lo)
    ∧ (Encl (rootN 5) (Real.sqrt (5:ℕ)) ∧ 0 < (rootN 5).lo)
    ∧ (Encl (rootN 7) (Real.sqrt (7:ℕ)) ∧ 0 < (rootN 7).lo)
    ∧ (Encl (rootN 8) (Real.sqrt (8:ℕ)) ∧ 0 < (rootN 8).lo)
    ∧ (Encl (rootN 9) (Real.sqrt (9:ℕ)) ∧ 0 < (rootN 9).lo) := by
  have rt := root_chk
  simp only [Bool.and_eq_true] at rt
  obtain ⟨⟨⟨⟨r2, r3⟩, r5⟩, r7⟩, r8⟩ := rt
  have s4 : Encl (ofQ 2 1) (Real.sqrt ((4:ℕ):ℝ)) := by
    refine encl_q 2 1 (by norm_num) _ ?_
    rw [show ((4:ℕ):ℝ) = (2:ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have s9 : Encl (ofQ 3 1) (Real.sqrt ((9:ℕ):ℝ)) := by
    refine encl_q 3 1 (by norm_num) _ ?_
    rw [show ((9:ℕ):ℝ) = (3:ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have p4 : 0 < (ofQ 2 1).lo := by decide +kernel
  have p9 : 0 < (ofQ 3 1).lo := by decide +kernel
  exact ⟨encl_root 2 r2, encl_root 3 r3, ⟨s4, p4⟩, encl_root 5 r5, encl_root 7 r7,
    encl_root 8 r8, ⟨s9, p9⟩⟩

lemma encl_pn (e : Bool) (n : ℕ) (hn : (0:ℝ) < n) (hr : Encl (rootN n) (Real.sqrt n))
    (r0 : 0 < (rootN n).lo) : Encl (pnB e n) (P e (Real.log n - a)) := by
  have s : Real.sqrt n = Real.exp (Real.log n / 2) := by
    have h : (n:ℝ) = Real.exp (Real.log n / 2) * Real.exp (Real.log n / 2) := by
      rw [← Real.exp_add, add_halves, Real.exp_log hn]
    calc Real.sqrt n
        = Real.sqrt (Real.exp (Real.log n / 2) * Real.exp (Real.log n / 2)) := by rw [← h]
      _ = _ := Real.sqrt_mul_self (Real.exp_pos _).le
  have e1 : Real.exp ((Real.log n - a)/2) = Real.sqrt n * Real.exp (-(11/20)) := by
    rw [s, ← Real.exp_add]
    congr 1
    unfold a
    ring
  have e2 : Real.exp (-((Real.log n - a)/2)) = Real.exp (11/20) / Real.sqrt n := by
    rw [s, ← Real.exp_sub]
    congr 1
    unfold a
    ring
  have t := encl_mul hr encl_expNegHalf
  have u := encl_divP encl_expHalf hr r0
  unfold P pnB
  cases e
  · simp only [Bool.false_eq_true, if_false]
    rw [Real.sinh_eq, e1, e2]
    exact encl_half (encl_sub t u)
  · simp only [if_true]
    rw [Real.cosh_eq, e1, e2]
    exact encl_half (encl_add t u)

/-! ## The exponentially small pole series -/

lemma powB_sound {x : Box} {X : ℝ} (hx : Encl x X) : ∀ (n : ℕ) (acc : Box) (A : ℝ),
    Encl acc A → Encl (powB x n acc) (A * X^n)
  | 0, acc, A, h => by simpa [powB] using h
  | n+1, acc, A, h => by
    unfold powB
    have r := powB_sound hx n _ _ (encl_mul h hx)
    have eq : A * X * X^n = A * X^(n+1) := by rw [pow_succ]; ring
    rwa [eq] at r

lemma ex_split (n : ℕ) : ex (bm (n+1))
    = Real.exp (-11/10) * Real.exp (-11/10) * (Real.exp (-11/10) * Real.exp (-11/10))
      * Real.exp (-11/10) * Real.exp (-22/5) ^ n := by
  rw [← Real.exp_nat_mul]
  unfold ex
  simp only [← Real.exp_add]
  congr 1
  unfold bm a
  push_cast
  ring

lemma encl_ecC (e : Bool) (n : ℕ) : Encl (ecC e n) (CRALP.PoleGamma.ec e n) := by
  unfold ecC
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
  have t := encl_divP (encl_mul exb (encl_sub (encl_mul bet (encl_b0 e)) (encl_b1 e))) den d0
  unfold CRALP.PoleGamma.ec
  cases e
  · simp only [Bool.false_eq_true, if_false]
    have h := encl_neg t
    have eq : ∀ x y z : ℝ, -(x * y / z) = sg false * x * y / z := by
      intro x y z
      simp [sg]
      ring
    rw [eq] at h
    exact h
  · simp only [if_true]
    have eq : ∀ x y z : ℝ, x * y / z = sg true * x * y / z := by
      intro x y z
      simp [sg]
    rw [eq] at t
    exact t

lemma ecOk_all (e : Bool) : ecOk e = true := by
  cases e
  · exact ecF_chk
  · exact ecT_chk

lemma encl_ecL (e : Bool) : (ecL e).length = 44
    ∧ ∀ i < 44, Encl ((ecL e).getD i ⟨0, 0⟩) (CRALP.PoleGamma.ec e i) := by
  have h := ecOk_all e
  unfold ecOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun i hi => ?_⟩
  exact encl_within (List.all_eq_true.1 h.2 i (List.mem_range.2 hi)) (encl_ecC e i)

noncomputable def ecTerm (e : Bool) (V : ℝ) (n : ℕ) : ℝ :=
  CRALP.PoleGamma.ec e n / (bm (n+1) ^ 2 + V ^ 2)

lemma ecLoop_sound (e : Bool) {v2 : Box} {V : ℝ} (hv : Encl v2 (V*V)) (h0 : 0 ≤ v2.lo) :
    ∀ (ts : List Box) (n : ℕ) (acc : Box) (A : ℝ),
      (∀ i < ts.length, Encl (ts.getD i ⟨0, 0⟩) (CRALP.PoleGamma.ec e (n+i))) → Encl acc A →
      Encl (ecLoop v2 ts n acc) (A + ∑ i ∈ range ts.length, ecTerm e V (n+i))
  | [], n, acc, A, _, ha => by simpa [ecLoop] using ha
  | t :: ts, n, acc, A, ht, ha => by
    unfold ecLoop
    simp only [forceB_eq]
    have head : Encl t (CRALP.PoleGamma.ec e n) := by
      have h := ht 0 (Nat.succ_pos _)
      simpa using h
    have d : Encl (gadd (ofQ ((4*(n:ℤ)+5)*(4*(n:ℤ)+5)) 4) v2) (bm (n+1) ^ 2 + V ^ 2) := by
      have q : Encl (ofQ ((4*(n:ℤ)+5)*(4*(n:ℤ)+5)) 4) (bm (n+1) ^ 2) := by
        refine encl_q _ 4 (by norm_num) _ ?_
        unfold bm
        push_cast
        ring
      have h := encl_add q hv
      rwa [← sq V] at h
    have d0 : 0 < (gadd (ofQ ((4*(n:ℤ)+5)*(4*(n:ℤ)+5)) 4) v2).lo := by
      have p : 0 < (ofQ ((4*(n:ℤ)+5)*(4*(n:ℤ)+5)) 4).lo := by
        refine ofQ_lo_pos _ _ (by norm_num) ?_
        have n0 : (0:ℤ) ≤ n := Int.natCast_nonneg n
        have k : 4 ≤ (4*(n:ℤ)+5)*(4*(n:ℤ)+5) := by nlinarith
        have g : (1:ℤ) ≤ gS := by decide +kernel
        calc (4:ℤ) = 4 * 1 := by norm_num
          _ ≤ (4*(n:ℤ)+5)*(4*(n:ℤ)+5) * gS := mul_le_mul k g (by norm_num) (by omega)
      show 0 < (ofQ ((4*(n:ℤ)+5)*(4*(n:ℤ)+5)) 4).lo + v2.lo
      omega
    have step : Encl (gadd acc (gdiv t (gadd (ofQ ((4*(n:ℤ)+5)*(4*(n:ℤ)+5)) 4) v2)))
        (A + ecTerm e V n) := encl_add ha (encl_divP head d d0)
    have rest : ∀ i < ts.length, Encl (ts.getD i ⟨0, 0⟩) (CRALP.PoleGamma.ec e (n+1+i)) := by
      intro i hi
      have h := ht (i+1) (Nat.succ_lt_succ hi)
      rw [List.getD_cons_succ, show n+(i+1) = n+1+i by omega] at h
      exact h
    have r := ecLoop_sound e hv h0 ts (n+1) _ _ rest step
    have eq : A + ∑ i ∈ range (t :: ts).length, ecTerm e V (n+i)
        = A + ecTerm e V n + ∑ i ∈ range ts.length, ecTerm e V (n+1+i) := by
      have sh : ∀ i : ℕ, ecTerm e V (n+(i+1)) = ecTerm e V (n+1+i) := fun i => by
        rw [show n+(i+1) = n+1+i by omega]
      rw [List.length_cons, sum_range_succ', Nat.add_zero,
        sum_congr rfl (fun i _ => sh i)]
      ring
    rw [eq]
    exact r

lemma abs_b01 (e : Bool) : |b0 e| + |b1 e| ≤ 4 := by
  have hm : Real.exp (-(11/20 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hp : Real.exp (11/20 : ℝ) ≤ 3 := by
    have h := Real.exp_le_exp.mpr (show (11/20 : ℝ) ≤ 1 by norm_num)
    have := Real.exp_one_lt_d9
    linarith
  have pm := Real.exp_pos (-(11/20 : ℝ))
  have pp := Real.exp_pos (11/20 : ℝ)
  have h0 : |b0 e| ≤ 2 := by
    unfold b0 P
    rw [abs_le]
    cases e <;> simp only [Bool.false_eq_true, if_false, if_true] <;> rw [half_a]
    · rw [Real.sinh_eq, neg_neg]
      constructor <;> linarith
    · rw [Real.cosh_eq, neg_neg]
      constructor <;> linarith
  have h1 : |b1 e| ≤ 2 := by
    unfold b1 P'
    rw [abs_le]
    cases e <;> simp only [Bool.false_eq_true, if_false, if_true] <;> rw [half_a]
    · rw [Real.cosh_eq, neg_neg]
      constructor <;> linarith
    · rw [Real.sinh_eq, neg_neg]
      constructor <;> linarith
  linarith

lemma ec_le (e : Bool) (n : ℕ) : |CRALP.PoleGamma.ec e n| ≤ ex (bm (n+1)) * 4 := by
  have hb := bm_big n
  have β0 : 0 < bm (n+1) := by linarith
  have q0 : 0 < bm (n+1) ^ 2 - 1/4 := by linarith [q_big n]
  have s : |sg e| = 1 := by cases e <;> simp [sg]
  have x0' : 0 < ex (bm (n+1)) := Real.exp_pos _
  unfold CRALP.PoleGamma.ec
  rw [abs_div, abs_of_pos q0, div_le_iff₀ q0, abs_mul, abs_mul, s, one_mul, abs_of_pos x0',
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ x0'.le
  have w : |bm (n+1) * b0 e - b1 e| ≤ bm (n+1) * |b0 e| + |b1 e| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos β0]
  have k1 : bm (n+1) ≤ bm (n+1) ^ 2 - 1/4 := by nlinarith
  have k2 : 1 ≤ bm (n+1) ^ 2 - 1/4 := by linarith [q_big n]
  have m : bm (n+1) * |b0 e| + |b1 e| ≤ (|b0 e| + |b1 e|) * (bm (n+1) ^ 2 - 1/4) := by
    nlinarith [mul_le_mul_of_nonneg_right k1 (abs_nonneg (b0 e)),
      mul_le_mul_of_nonneg_right k2 (abs_nonneg (b1 e))]
  exact w.trans (m.trans (mul_le_mul_of_nonneg_right (abs_b01 e) q0.le))

lemma ec_tail (e : Bool) (V : ℝ) :
    |(∑' n, ecTerm e V n) - ∑ i ∈ range 44, ecTerm e V i| ≤ (1:ℝ)/(10:ℝ)^80 := by
  have hs : Summable (ecTerm e V) := ec_summable e V
  have split : (∑' n, ecTerm e V n) = ∑ i ∈ range 44, ecTerm e V i + ∑' m, ecTerm e V (m+44) :=
    (hs.sum_add_tsum_nat_add 44).symm
  set q := Real.exp (-22/5) with hq
  have q0 : 0 ≤ q := (Real.exp_pos _).le
  have q1 : q ≤ 13/1000 := q_le
  have qlt : q < 1 := by linarith
  have bnd : ∀ m, ‖ecTerm e V (m+44)‖ ≤ 4 * q^44 * q^m := by
    intro m
    have one_le : (1:ℝ) ≤ bm (m+44+1) ^ 2 + V ^ 2 := by
      have h := bm_big (m+44)
      nlinarith [sq_nonneg V]
    have e1 : Real.exp (-11/10) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have e0 : 0 ≤ Real.exp (-11/10) := (Real.exp_pos _).le
    have xle : ex (bm (m+44+1)) ≤ q^44 * q^m := by
      rw [ex_split, ← hq, ← pow_add, add_comm 44 m]
      have five : Real.exp (-11/10) * Real.exp (-11/10)
          * (Real.exp (-11/10) * Real.exp (-11/10)) * Real.exp (-11/10) ≤ 1 := by
        have two := mul_le_one₀ e1 e0 e1
        have n2 := mul_nonneg e0 e0
        exact mul_le_one₀ (mul_le_one₀ two n2 two) e0 e1
      exact mul_le_of_le_one_left (pow_nonneg q0 _) five
    unfold ecTerm
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le one_pos one_le)]
    refine (div_le_self (abs_nonneg _) one_le).trans ((ec_le e (m+44)).trans ?_)
    calc ex (bm (m+44+1)) * 4 ≤ (q^44 * q^m) * 4 :=
          mul_le_mul_of_nonneg_right xle (by norm_num)
      _ = 4 * q^44 * q^m := by ring
  have g := (hasSum_geometric_of_lt_one q0 qlt).mul_left (4 * q^44)
  have le1 := tsum_of_norm_bounded g bnd
  have inv2 : (1-q)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have num : 4 * q^44 * (1-q)⁻¹ ≤ 1/(10:ℝ)^80 := by
    calc 4 * q^44 * (1-q)⁻¹ ≤ 4 * (13/1000:ℝ)^44 * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q0 q1 44) (by norm_num)) inv2
            (inv_nonneg.2 (by linarith)) (by positivity)
      _ ≤ 1/(10:ℝ)^80 := by norm_num
  rw [split, add_sub_cancel_left, ← Real.norm_eq_abs]
  exact le1.trans num

lemma ecSB_sound (e : Bool) {v2 : Box} {V : ℝ} (hv : Encl v2 (V*V)) (h0 : 0 ≤ v2.lo) :
    Encl (ecSB e v2) (∑' n, ecTerm e V n) := by
  have l := encl_ecL e
  have items : ∀ i < (ecL e).length,
      Encl ((ecL e).getD i ⟨0, 0⟩) (CRALP.PoleGamma.ec e (0+i)) := by
    intro i hi
    rw [zero_add]
    exact l.2 i (l.1 ▸ hi)
  have r := ecLoop_sound e hv h0 (ecL e) 0 ⟨0, 0⟩ 0 items encl_zero
  have eq : (0 + ∑ i ∈ range (ecL e).length, ecTerm e V (0+i))
      = ∑ i ∈ range 44, ecTerm e V i := by
    rw [l.1]
    simp only [zero_add]
  rw [eq] at r
  unfold ecSB
  refine encl_widen r ?_
  rw [gS_cast, Int.cast_one]
  exact ec_tail e V

/-! ## The prime part -/

noncomputable def ppT (e : Bool) (V : ℝ) (n : ℕ) : ℝ :=
  W n * (V * (P e (Real.log n - a) + b0 e * Real.cos (V * Real.log n))
    - b1 e * Real.sin (V * Real.log n))

lemma ppOne_sound (e : Bool) {n : ℕ} {vb : Box} {V : ℝ} (hv : Encl vb V)
    (hL : Encl (logL n) (Real.log n)) (hW : Encl (wL n) (W n)) (n0 : (0:ℝ) < n)
    (hr : Encl (rootN n) (Real.sqrt n) ∧ 0 < (rootN n).lo) (hok : (ppOne e n vb).2 = true) :
    Encl (ppOne e n vb).1 (ppT e V n) := by
  unfold ppOne at hok ⊢
  rcases h : trigB n vb with ⟨s, c, o⟩
  rw [h] at hok
  have ht := trigB_sound hv hL (by rw [h]; exact hok)
  rw [h] at ht
  unfold ppT
  exact encl_mul hW (encl_sub
    (encl_mul hv (encl_add (encl_pn e n n0 hr.1 hr.2) (encl_mul (encl_b0 e) ht.2)))
    (encl_mul (encl_b1 e) ht.1))

lemma ppB_sound (e : Bool) {vb : Box} {V : ℝ} (hv : Encl vb V) (hok : (ppB e vb).2 = true) :
    Encl (ppB e vb).1 (∑ n ∈ CRALP.PrimeNorm.S, ppT e V n) := by
  obtain ⟨l2, l3, l4, l5, l7, l8, l9⟩ := encl_logL
  obtain ⟨w2, w3, w4, w5, w7, w8, w9⟩ := encl_W
  obtain ⟨r2, r3, r4, r5, r7, r8, r9⟩ := encl_rootN
  unfold ppB at hok ⊢
  simp only [Bool.and_eq_true] at hok ⊢
  obtain ⟨⟨⟨⟨⟨⟨o2, o3⟩, o4⟩, o5⟩, o7⟩, o8⟩, o9⟩ := hok
  have e' : ∑ n ∈ CRALP.PrimeNorm.S, ppT e V n
      = ppT e V 2 + (ppT e V 3 + (ppT e V 4 + (ppT e V 5 + (ppT e V 7
        + (ppT e V 8 + ppT e V 9))))) := by
    unfold CRALP.PrimeNorm.S
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  rw [e']
  exact encl_add (ppOne_sound e hv (by exact_mod_cast l2) w2 (by norm_num) r2 o2)
    (encl_add (ppOne_sound e hv (by exact_mod_cast l3) w3 (by norm_num) r3 o3)
    (encl_add (ppOne_sound e hv (by exact_mod_cast l4) w4 (by norm_num) r4 o4)
    (encl_add (ppOne_sound e hv (by exact_mod_cast l5) w5 (by norm_num) r5 o5)
    (encl_add (ppOne_sound e hv (by exact_mod_cast l7) w7 (by norm_num) r7 o7)
    (encl_add (ppOne_sound e hv (by exact_mod_cast l8) w8 (by norm_num) r8 o8)
    (ppOne_sound e hv (by exact_mod_cast l9) w9 (by norm_num) r9 o9))))))

/-! ## The pole-sine pair -/

theorem pole_sound (e : Bool) (j : ℕ) (hj : 1 ≤ j) (hok : (poleCalc e j).2.2 = true) :
    Encl (poleCalc e j).1 (CRALP.Assemble.bE e (some j) none)
      ∧ Encl (poleCalc e j).2.1 (CRALP.Assemble.cE e (some j) none) := by
  have eb : CRALP.Assemble.bE e (some j) none = CRALP.Assemble.bMP e j := rfl
  have ecc : CRALP.Assemble.cE e (some j) none
      = CRALP.Comparator.Dcap j * cm e j - CRALP.Assemble.pMP e j := rfl
  rw [eb, ecc]
  unfold poleCalc at hok ⊢
  simp only [forceB_eq] at hok ⊢
  set vb := vB j with hvb
  have encv : Encl vb (v j) := encl_v j
  have v0 : 0 ≤ vb.lo := vB_lo j
  have Vne : v j ≠ 0 := by
    unfold v a
    have : (0:ℝ) < j := by exact_mod_cast hj
    have := Real.pi_pos
    positivity
  set y := divN vb 2 with hy
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨oim, ore⟩, opp⟩, od⟩ := hok
  unfold divOk at od
  simp only [Bool.and_eq_true, decide_eq_true_eq] at od
  obtain ⟨⟨⟨⟨⟨dv, dq⟩, dd⟩, dav⟩, d2v⟩, d2v2⟩ := od
  have ency : Encl y (v j / 2) := encl_half encv
  have y0 : 0 ≤ y.lo := by
    show 0 ≤ vb.lo / 2
    exact Int.ediv_nonneg v0 (by norm_num)
  have ez : (1/4 : ℂ) + ((v j / 2 : ℝ):ℂ) * Complex.I = zv (v j) := by
    unfold zv
    push_cast
    ring
  have encim := (imPsi_sound ency y0 oim)
  have encre := (psiRe_sound ency y0 ore).1
  rw [ez] at encim encre
  have encv2 : Encl (gmul vb vb) (v j * v j) := encl_mul encv encv
  have v2lo : 0 ≤ (gmul vb vb).lo := sq_lo_nonneg v0 (lo_le_hi encv)
  have quarter : Encl (ofQ 1 4) (1/4) := encl_q 1 4 (by norm_num) _ (by norm_num)
  have encq := encl_add encv2 quarter
  have sa := encl_rootA
  have encd := encl_mul sa.1 encq
  have encb0 := encl_b0 e
  have encb1 := encl_b1 e
  have enccm := encl_divP (encl_two (encl_mul encv encb0)) encd dd
  have encpp := ppB_sound e encv opp
  have encpmp := encl_divP (encl_two encpp) encd dd
  have enclam := encl_sub encre encl_psiQ
  have encrs := encl_divP encim (encl_two encv) d2v
  have enciq := encl_divP encl_one encq dq
  have encs3 := encl_sub (encl_divP enclam (encl_two encv2) d2v2) (encl_two enciq)
  have encinner := encl_add (encl_add (encl_sub (encl_ib e) (encl_two encb0))
      (encl_mul encb1 (encl_sub encl_s1 (encl_sub encrs enciq))))
    (encl_mul (encl_quarter encb0) (encl_sub encl_s2 encs3))
  have encesp := encl_sub (encl_divP encinner encq dq) (ecSB_sound e encv2 v2lo)
  have enct := encl_two (encl_mul enccm (encl_bm e))
  have encgam := encl_sub
    (encl_add (encl_mul encl_g0 enccm)
      (encl_mul enclam (encl_sub enccm (encl_divP encb0 (encl_mul sa.1 encv) dav))))
    (encl_mul (encl_divP (encl_two encv) sa.1 sa.2) encesp)
  have encsig : Encl (if e then scale 2 (gmul (gdiv (scale 2 (gmul vb (b0B e)))
          (gmul rootAL (gadd (gmul vb vb) (ofQ 1 4)))) (bmB e))
        else gneg (scale 2 (gmul (gdiv (scale 2 (gmul vb (b0B e)))
          (gmul rootAL (gadd (gmul vb vb) (ofQ 1 4)))) (bmB e))))
      (sg e * (2 * (2 * (v j * b0 e) / (Real.sqrt a * (v j * v j + 1/4))
        * CRALP.PoleGamma.Bm e))) := by
    cases e
    · have h := encl_neg enct
      simpa [sg] using h
    · simpa [sg] using enct
  have encbmp := encl_add (encl_sub encsig encpmp) encgam
  have cmv : cm e j = 2 * (v j * b0 e) / (Real.sqrt a * (v j * v j + 1/4)) := by
    unfold cm b0
    rw [sq]
    ring
  have pmv : CRALP.Assemble.pMP e j = 2 * (∑ n ∈ CRALP.PrimeNorm.S, ppT e (v j) n)
      / (Real.sqrt a * (v j * v j + 1/4)) := by
    unfold CRALP.Assemble.pMP
    rw [mul_sum, sum_div]
    refine sum_congr rfl (fun n _ => ?_)
    unfold ppT b0 b1
    rw [sq]
    ring
  have encD : Encl (ofQ (dcapQ j).1 (dcapQ j).2) (CRALP.Comparator.Dcap j) := by
    have dc := dcap_eq j
    rw [dc.1]
    exact encl_ofQ _ dc.2
  refine ⟨?_, ?_⟩
  swap
  · rw [cmv, pmv]
    exact encl_sub (encl_mul encD enccm) encpmp
  have lam : CRALP.PoleGamma.Lam j = (Complex.digamma (zv (v j))).re - psiR (1/4) := by
    rw [Lam_eq]
    rfl
  have rsv : Rs (v j) = (Complex.digamma (zv (v j))).im / (2 * v j) := rfl
  have esp : EsP e j
      = (Ib e (1/2) - 2 * b0 e
          + b1 e * (S1c - ((Complex.digamma (zv (v j))).im / (2 * v j) - 1 / (v j * v j + 1/4)))
          + b0 e / 4 * (S2c - (((Complex.digamma (zv (v j))).re - psiR (1/4)) / (2 * (v j * v j))
            - 2 * (1 / (v j * v j + 1/4))))) / (v j * v j + 1/4)
        - ∑' n, ecTerm e (v j) n := by
    unfold EsP
    rw [lam, rsv]
    simp only [ecTerm, sq, mul_one_div]
  have total : CRALP.Assemble.bMP e j
      = sg e * (2 * (2 * (v j * b0 e) / (Real.sqrt a * (v j * v j + 1/4))
            * CRALP.PoleGamma.Bm e))
        - 2 * (∑ n ∈ CRALP.PrimeNorm.S, ppT e (v j) n) / (Real.sqrt a * (v j * v j + 1/4))
        + (gammaBracket 0 * (2 * (v j * b0 e) / (Real.sqrt a * (v j * v j + 1/4)))
          + ((Complex.digamma (zv (v j))).re - psiR (1/4))
            * (2 * (v j * b0 e) / (Real.sqrt a * (v j * v j + 1/4))
              - b0 e / (Real.sqrt a * v j))
          - 2 * v j / Real.sqrt a * EsP e j) := by
    have m : CRALP.Assemble.bMP e j
        = 2 * sg e * cm e j * CRALP.PoleGamma.Bm e - CRALP.Assemble.pMP e j
          + (gammaBracket 0 * cm e j + CRALP.PoleGamma.Lam j * (cm e j - b0 e / (Real.sqrt a * v j))
            - 2 * v j / Real.sqrt a * EsP e j) := rfl
    rw [m, pmv, cmv, lam]
    ring
  rw [total, esp]
  unfold bmpB espB
  simp only [forceB_eq]
  exact encbmp

end CRALP.Freq

#print axioms CRALP.Freq.encl_psiQ
#print axioms CRALP.Freq.encl_psiOne
#print axioms CRALP.Freq.S2_closed
#print axioms CRALP.Freq.Ib_res
#print axioms CRALP.Freq.encl_ecL
#print axioms CRALP.Freq.ecSB_sound
#print axioms CRALP.Freq.ppB_sound
#print axioms CRALP.Freq.pole_sound
