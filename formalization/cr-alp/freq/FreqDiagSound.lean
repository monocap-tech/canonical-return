import FreqDiagCore
import FreqSound
import FreqDcap

/-! Soundness of the diagonal ranges: for every frequency `j ≥ 1` whose internal checks pass, the two
ranges of `diagCalc` contain `bE e j j` and `cE e j j`. -/

namespace CRALP.Freq

open Finset CRALP.Pilot CRALP.Assembly CRALP.GammaSine CRALP.GammaEntries CRALP.Coefficients
  CRALP.Entries CRALP.Digamma
open scoped Real BigOperators

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

lemma encl_one : Encl one 1 := by simpa [one] using encl_ofQ 1 (q := 1) (by norm_num)

/-! ## Logarithm -/

lemma logU_sound {u : Box} {U : ℝ} (hu : Encl u U) (hU : |U| ≤ 1/3) :
    Encl (logU u) (Real.log ((1+U)/(1-U))) := by
  have hu1 : |U| < 1 := lt_of_le_of_lt hU (by norm_num)
  have h := ser_sound (x := gmul u u) (X := U*U) (st := fun _ => 1)
    (ot := fun k => 2*(k:ℤ)+1) (T := fun k => U^(2*k+1))
    (encl_mul hu hu) (fun _ => by norm_num) (fun i => by positivity)
    (fun i => by
      simp only [Int.cast_one, div_one]
      rw [show 2*(i+1)+1 = 2*i+1+2 by omega, pow_add]
      ring)
    90 0 u ⟨0, 0⟩ 0 (by simpa using hu) encl_zero
  have h2 := encl_scale (k := 2) (by norm_num) h
  unfold logU
  refine encl_widen h2 ?_
  have e : (0 + ∑ i ∈ range 90, U^(2*(0+i)+1) / ((2*((0+i : ℕ):ℤ)+1 : ℤ) : ℝ))
      = ∑ i ∈ range 90, U^(2*i+1) / (2*(i:ℝ)+1) := by
    rw [zero_add]
    refine sum_congr rfl (fun i _ => ?_)
    rw [zero_add]
    push_cast
    ring
  rw [e]
  have b := Real.sum_range_sub_log_div_le hu1 90
  have hden (i : ℕ) : ((2*i+1 : ℕ) : ℝ) = 2*(i : ℝ)+1 := by push_cast; ring
  have b' : |1/2 * Real.log ((1+U)/(1-U)) - ∑ i ∈ range 90, U^(2*i+1) / (2*(i:ℝ)+1)|
      ≤ |U|^181 / (1-U^2) := by
    rw [show (2*90+1 : ℕ) = 181 by norm_num] at b
    simpa only [hden] using b
  have d : (1/2:ℝ) ≤ 1 - U^2 := by
    have : U^2 ≤ (1/3:ℝ)^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hU 2
    nlinarith
  have num : |U|^181 / (1-U^2) ≤ 1/(10:ℝ)^80 := by
    have p : |U|^181 ≤ (1/3:ℝ)^181 := pow_le_pow_left₀ (abs_nonneg _) hU 181
    calc |U|^181 / (1-U^2) ≤ (1/3:ℝ)^181 / (1/2) := by
          exact div_le_div₀ (by positivity) p (by norm_num) d
      _ ≤ 1/(10:ℝ)^80 := by norm_num
  have eq2 : Real.log ((1+U)/(1-U)) - ((2:ℤ):ℝ) * ∑ i ∈ range 90, U^(2*i+1) / (2*(i:ℝ)+1)
      = 2 * (1/2 * Real.log ((1+U)/(1-U)) - ∑ i ∈ range 90, U^(2*i+1) / (2*(i:ℝ)+1)) := by
    push_cast
    ring
  rw [eq2, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), gS_cast]
  calc 2 * _ ≤ 2 * (1/(10:ℝ)^80) := mul_le_mul_of_nonneg_left (b'.trans num) (by norm_num)
    _ = ((2:ℤ):ℝ)/(10:ℝ)^80 := by push_cast; ring

lemma ratio_id (x : ℝ) (hx : 0 < x) : (1 + (x-1)/(x+1)) / (1 - (x-1)/(x+1)) = x := by
  have h : x + 1 ≠ 0 := by linarith
  have a1 : 1 + (x-1)/(x+1) = 2*x/(x+1) := by
    field_simp
    ring
  have a2 : 1 - (x-1)/(x+1) = 2/(x+1) := by
    field_simp
    ring
  rw [a1, a2, div_div_div_cancel_right₀ h]
  ring

lemma third_of_flag {u : Box} {U : ℝ} (hu : Encl u U) (l : -gS ≤ 3 * u.lo) (h : 3 * u.hi ≤ gS) :
    |U| ≤ 1/3 := by
  have e := (encl_iff u U).1 hu
  have l' : -(gS:ℝ) ≤ 3 * (u.lo:ℝ) := by exact_mod_cast l
  have h' : 3 * (u.hi:ℝ) ≤ (gS:ℝ) := by exact_mod_cast h
  rw [abs_le]
  constructor
  · have : -(1/3:ℝ) * gS ≤ U * gS := by linarith [e.1]
    exact le_of_mul_le_mul_right this gS_posR
  · have : U * gS ≤ (1/3:ℝ) * gS := by linarith [e.2]
    exact le_of_mul_le_mul_right this gS_posR

lemma lnB_sound {N : Box} {ν : ℝ} (hN : Encl N ν) (hν : 0 < ν) (hok : (lnB N).2 = true) :
    Encl (lnB N).1 (Real.log ν) := by
  unfold lnB at hok ⊢
  simp only [force_eq, forceB_eq] at hok ⊢
  set k := ilog 64 (fl (4 * N.lo) (3 * gS)) with hk
  set x := divN N ((2 ^ k : ℕ) : ℤ) with hx
  set u := gdiv (gsub x one) (gadd x one) with hu
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨d0, k1⟩, k2⟩ := hok
  have p0 : (0:ℤ) < ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos (by norm_num : (0:ℕ) < 2) k
  set t : ℝ := ν / 2^k with ht
  have tpos : 0 < t := div_pos hν (pow_pos two_pos k)
  have encx : Encl x t := by
    have h := encl_divN p0 hN
    have e : ν / ((((2 ^ k : ℕ) : ℤ)) : ℝ) = t := by
      rw [ht]
      norm_num
    rwa [e] at h
  have encu : Encl u ((t-1)/(t+1)) :=
    encl_divP (encl_sub encx encl_one) (encl_add encx encl_one) d0
  have bnd : |(t-1)/(t+1)| ≤ 1/3 := third_of_flag encu k1 k2
  have el := logU_sound encu bnd
  rw [ratio_id t tpos] at el
  have ek := encl_scale (k := (k:ℤ)) (Int.natCast_nonneg k) encl_logL.1
  have h := encl_add ek el
  have e : (((k:ℤ)):ℝ) * Real.log 2 + Real.log t = Real.log ν := by
    rw [ht, Real.log_div hν.ne' (pow_ne_zero k two_ne_zero), Real.log_pow]
    push_cast
    ring
  rwa [e] at h

lemma encl_logPi : Encl logPiL (Real.log π) := by
  refine encl_within logpi_chk ?_
  unfold logPiC
  set t : ℝ := π / 4 with ht
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_four
  have tpos : 0 < t := by rw [ht]; linarith
  have encx : Encl (divN piL 4) t := by
    have h := encl_divN (d := 4) (by norm_num) encl_pi
    simpa [ht] using h
  have d0 : 0 < (gadd (divN piL 4) one).lo := by decide +kernel
  have encu : Encl (gdiv (gsub (divN piL 4) one) (gadd (divN piL 4) one)) ((t-1)/(t+1)) :=
    encl_divP (encl_sub encx encl_one) (encl_add encx encl_one) d0
  have bnd : |(t-1)/(t+1)| ≤ 1/3 := by
    have a : 0 < t + 1 := by linarith
    rw [abs_le, le_div_iff₀ a, div_le_iff₀ a]
    constructor
    · rw [ht]; linarith
    · rw [ht]; linarith
  have el := logU_sound encu bnd
  rw [ratio_id t tpos] at el
  have h' := encl_add (encl_scale (k := 2) (by norm_num) encl_logL.1) el
  have e : ((2:ℤ):ℝ) * Real.log 2 + Real.log t = Real.log π := by
    have l4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, log_pow2]
    rw [ht, Real.log_div Real.pi_ne_zero (by norm_num), l4]
    push_cast
    ring
  rwa [e] at h'

/-! ## Real parts of digamma and of its derivative -/

noncomputable def bernR (i : ℕ) : ℝ := ((bernoulli (2*(i+1)) : ℚ) : ℝ)

lemma encl_bern (i : ℕ) (hi : i < 24) : Encl (bernB i) (bernR i) := by
  have h := encl_ofQ (tn (2*(i+1))) berD_pos
  have e : ((tn (2*(i+1)) : ℤ) : ℝ) / ((berD : ℤ) : ℝ) = bernR i := by
    unfold bernR
    rw [link (2*(i+1)) (by omega), Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
  rw [e] at h
  exact h

lemma hornerG_sound {cB : ℕ → Box} {c : ℕ → ℝ} (hc : ∀ i < 24, Encl (cB i) (c i))
    {q : CB} {Q : ℂ} (hq : Encl2 q Q) : ∀ (n i : ℕ), i + n ≤ 24 →
    Encl2 (hornerG cB q n i) (∑ k ∈ range n, ((c (i+k) : ℝ) : ℂ) * Q^(k+1)) := by
  intro n
  induction n with
  | zero =>
    intro i _
    rw [sum_range_zero]
    exact ⟨by simpa [hornerG] using encl_zero, by simpa [hornerG] using encl_zero⟩
  | succ n ih =>
    intro i hi
    have h := ih (i+1) (by omega)
    have e : ∑ k ∈ range (n+1), ((c (i+k) : ℝ) : ℂ) * Q^(k+1)
        = Q * (((c i : ℝ) : ℂ) + ∑ k ∈ range n, ((c (i+1+k) : ℝ) : ℂ) * Q^(k+1)) := by
      rw [sum_range_succ', mul_add, mul_sum, add_comm (Q * ((c i : ℝ) : ℂ))]
      congr 1
      · refine sum_congr rfl (fun k _ => ?_)
        rw [show i+(k+1) = i+1+k by omega, pow_succ Q (k+1)]
        ring
      · rw [Nat.add_zero, zero_add, pow_one]
        ring
    rw [e]
    unfold hornerG
    rcases hh : hornerG cB q n (i+1) with ⟨hr, hi'⟩
    rw [hh] at h
    simp only [forceB_eq]
    refine encl_cmul hq ⟨?_, ?_⟩
    · dsimp only
      rw [Complex.add_re, Complex.ofReal_re]
      exact encl_add (hc i (by omega)) h.1
    · dsimp only
      rw [Complex.add_im, Complex.ofReal_im, zero_add]
      exact h.2

lemma den16 {y2 : Box} (h2 : 0 ≤ y2.lo) (m : ℕ) :
    0 < (gadd (ofQ ((4*(m:ℤ)+1)*(4*(m:ℤ)+1)) 16) y2).lo := by
  have c0 : 0 < (ofQ ((4*(m:ℤ)+1)*(4*(m:ℤ)+1)) 16).lo := by
    unfold ofQ fl
    dsimp only
    set p : ℤ := (4*(m:ℤ)+1)*(4*(m:ℤ)+1) with hp
    have hp1 : (1:ℤ) ≤ p := by
      rw [hp]
      nlinarith [Int.natCast_nonneg m]
    have hg : (16:ℤ) ≤ gS := by decide
    have : (16:ℤ) ≤ p * gS := by nlinarith
    omega
  show 0 < (ofQ ((4*(m:ℤ)+1)*(4*(m:ℤ)+1)) 16).lo + y2.lo
  omega

lemma encl_den16 {y2 : Box} {Y : ℝ} (hy2 : Encl y2 (Y*Y)) (m : ℕ) :
    Encl (gadd (ofQ ((4*(m:ℤ)+1)*(4*(m:ℤ)+1)) 16) y2) (((m:ℝ)+1/4)^2 + Y^2) := by
  have h := encl_add (encl_ofQ ((4*(m:ℤ)+1)*(4*(m:ℤ)+1)) (q := 16) (by norm_num)) hy2
  have e : ((((4*(m:ℤ)+1)*(4*(m:ℤ)+1) : ℤ)) : ℝ)/((16:ℤ):ℝ) + Y*Y = ((m:ℝ)+1/4)^2 + Y^2 := by
    push_cast
    ring
  rwa [e] at h

lemma encl_x4 (m : ℕ) : Encl (ofQ (4*(m:ℤ)+1) 4) ((m:ℝ)+1/4) := by
  have h := encl_ofQ (4*(m:ℤ)+1) (q := 4) (by norm_num)
  have e : (((4*(m:ℤ)+1 : ℤ)) : ℝ)/((4:ℤ):ℝ) = (m:ℝ)+1/4 := by
    push_cast
    ring
  rwa [e] at h

lemma sh1_sound {y2 : Box} {Y : ℝ} (hy2 : Encl y2 (Y*Y)) (h2 : 0 ≤ y2.lo) : ∀ M : ℕ,
    Encl (sh1 y2 M) (∑ m ∈ range M, ((m:ℝ)+1/4) / (((m:ℝ)+1/4)^2 + Y^2)) := by
  intro M
  induction M with
  | zero => simpa [sh1] using encl_zero
  | succ M ih =>
    simp only [sh1, forceB_eq]
    rw [sum_range_succ]
    exact encl_add ih (encl_divP (encl_x4 M) (encl_den16 hy2 M) (den16 h2 M))

lemma sh2_sound {y y2 : Box} {Y : ℝ} (hy : Encl y Y) (hy2 : Encl y2 (Y*Y)) (h2 : 0 ≤ y2.lo) :
    ∀ M : ℕ, Encl (sh2 y y2 M) (∑ m ∈ range M,
      (((m:ℝ)+1/4) / (((m:ℝ)+1/4)^2 + Y^2) * (((m:ℝ)+1/4) / (((m:ℝ)+1/4)^2 + Y^2))
        - Y / (((m:ℝ)+1/4)^2 + Y^2) * (Y / (((m:ℝ)+1/4)^2 + Y^2)))) := by
  intro M
  induction M with
  | zero => simpa [sh2] using encl_zero
  | succ M ih =>
    simp only [sh2, forceB_eq]
    rw [sum_range_succ]
    have t := encl_divP (encl_x4 M) (encl_den16 hy2 M) (den16 h2 M)
    have s := encl_divP hy (encl_den16 hy2 M) (den16 h2 M)
    exact encl_add ih (encl_sub (encl_mul t t) (encl_mul s s))

lemma trigamma_guard : Bm 48 * ((513/4 : ℝ)⁻¹)^49 ≤ (1000:ℝ)/(10:ℝ)^80 := by
  have key : 4 * Nat.factorial 48 * 10^77 * 4^49 ≤ 6^48 * 513^49 := by decide +kernel
  have h : (4:ℝ) * (Nat.factorial 48 : ℝ) * 10^77 * 4^49 ≤ 6^48 * 513^49 := by
    exact_mod_cast key
  have e : (1000:ℝ)/(10:ℝ)^80 = 1/(10:ℝ)^77 := by norm_num
  rw [e]
  unfold Bm
  rw [inv_div, div_pow, div_mul_div_comm,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine le_trans (le_of_eq ?_) h
  ring

lemma psiRe_sound {y : Box} {Y : ℝ} (hy : Encl y Y) (hy0 : 0 ≤ y.lo)
    (hok : (psiRe y).2.2 = true) :
    Encl (psiRe y).1 (Complex.digamma ((1/4 : ℂ) + (Y:ℂ) * Complex.I)).re
      ∧ Encl (psiRe y).2.1 (deriv Complex.digamma ((1/4 : ℂ) + (Y:ℂ) * Complex.I)).re := by
  unfold psiRe at hok ⊢
  simp only [forceB_eq] at hok ⊢
  set y2 := gmul y y with hy2d
  set N := gadd (ofQ (513*513) 16) y2 with hNd
  set ur := gdiv (ofQ 513 4) N with hurd
  set ui := gneg (gdiv y N) with huid
  set w : ℂ := ((513/4 : ℝ) : ℂ) + (Y:ℂ) * Complex.I with hw
  have wre : w.re = 513/4 := by simp [hw]
  have wim : w.im = Y := by simp [hw]
  have ency2 : Encl y2 (Y*Y) := encl_mul hy hy
  have y2lo : 0 ≤ y2.lo := sq_lo_nonneg hy0 (lo_le_hi hy)
  set ν : ℝ := (513/4:ℝ)^2 + Y^2 with hν
  have νpos : 0 < ν := by positivity
  have encN : Encl N ν := by
    have h := encl_add (encl_ofQ (513*513) (q := 16) (by norm_num)) ency2
    have e : (((513*513 : ℤ)) : ℝ)/((16:ℤ):ℝ) + Y*Y = ν := by
      rw [hν]
      push_cast
      ring
    rwa [e] at h
  have N0 : 0 < N.lo := by
    have c0 : 0 < (ofQ (513*513) 16).lo := by decide +kernel
    show 0 < (ofQ (513*513) 16).lo + y2.lo
    omega
  have nsq : Complex.normSq w = ν := by
    rw [Complex.normSq_apply, wre, wim, hν]
    ring
  have encur : Encl ur (w⁻¹).re := by
    rw [Complex.inv_re, wre, nsq]
    refine encl_divP ?_ encN N0
    have h := encl_ofQ 513 (q := 4) (by norm_num)
    simpa using h
  have encui : Encl ui (w⁻¹).im := by
    rw [Complex.inv_im, wim, nsq, neg_div]
    exact encl_neg (encl_divP hy encN N0)
  have enc2u : Encl2 ⟨ur, ui⟩ w⁻¹ := ⟨encur, encui⟩
  have encq := encl_cmul enc2u enc2u
  rcases hq : cmul ⟨ur, ui⟩ ⟨ur, ui⟩ with ⟨qr, qi⟩
  rw [hq] at encq
  simp only [forceB_eq] at hok ⊢
  have hS0 := horner_sound (q := ⟨qr, qi⟩) (Q := w⁻¹ * w⁻¹) encq 24 0 (by norm_num)
  have hS1 := hornerG_sound (cB := bernB) (c := bernR) encl_bern (q := ⟨qr, qi⟩)
    (Q := w⁻¹ * w⁻¹) encq 24 0 (by norm_num)
  set S0 : ℂ := ∑ k ∈ range 24, β k * (w⁻¹)^(2*(k+1)) with hS0d
  set S1 : ℂ := ∑ k ∈ range 24, ((bernR k : ℝ) : ℂ) * (w⁻¹ * w⁻¹)^(k+1) with hS1d
  have eS0 : ∑ k ∈ range 24, β (0+k) * (w⁻¹ * w⁻¹)^(k+1) = S0 := by
    rw [hS0d]
    refine sum_congr rfl (fun k _ => ?_)
    rw [zero_add, pow_mul, sq]
  have eS1 : ∑ k ∈ range 24, ((bernR (0+k) : ℝ) : ℂ) * (w⁻¹ * w⁻¹)^(k+1) = S1 := by
    rw [hS1d]
    refine sum_congr rfl (fun k _ => ?_)
    rw [zero_add]
  rw [eS0] at hS0
  rw [eS1] at hS1
  have eln := lnB_sound encN νpos hok
  have wU : w ∈ U := by
    show 1 < w.re
    rw [wre]
    norm_num
  -- the real part of the asymptotic expression
  have logre : (Complex.log w).re = Real.log ν / 2 := by
    rw [Complex.log_re, Complex.norm_def, nsq, Real.log_sqrt νpos.le]
  have Ere : (E 24 w).re = Real.log ν / 2 - (w⁻¹).re / 2 - S0.re := by
    unfold E
    have h2 : ((1/2 : ℂ) * w⁻¹).re = (w⁻¹).re / 2 := by
      rw [show (1/2 : ℂ) = (((1/2 : ℝ)) : ℂ) by norm_num, Complex.re_ofReal_mul]
      ring
    rw [Complex.sub_re, Complex.sub_re, logre, h2, hS0d]
  have E1re : (E' 24 w).re = (w⁻¹).re + (w⁻¹ * w⁻¹).re / 2
      + ((w⁻¹).re * S1.re - (w⁻¹).im * S1.im) := by
    have es : ∑ i ∈ range 24, ((bernoulli (2*(i+1)) : ℚ) : ℂ) * (w⁻¹)^(2*(i+1)+1)
        = w⁻¹ * S1 := by
      rw [hS1d, mul_sum]
      refine sum_congr rfl (fun i _ => ?_)
      have c : ((bernoulli (2*(i+1)) : ℚ) : ℂ) = ((bernR i : ℝ) : ℂ) := by
        unfold bernR
        exact (Complex.ofReal_ratCast _).symm
      rw [c, pow_succ, pow_mul, sq]
      ring
    unfold E'
    have h2 : ((1/2 : ℂ) * (w⁻¹)^2).re = (w⁻¹ * w⁻¹).re / 2 := by
      rw [show (1/2 : ℂ) = (((1/2 : ℝ)) : ℂ) by norm_num, Complex.re_ofReal_mul, sq]
      ring
    rw [es, Complex.add_re, Complex.add_re, h2, Complex.mul_re w⁻¹ S1]
  have encE : Encl (gsub (gsub (divN (lnB N).1 2) (divN ur 2)) (horner ⟨qr, qi⟩ 24 0).re)
      (E 24 w).re := by
    rw [Ere]
    have h := encl_sub (encl_sub (encl_divN (d := 2) (by norm_num) eln)
      (encl_divN (d := 2) (by norm_num) encur)) hS0.1
    simp only [Int.cast_ofNat] at h
    exact h
  have encE1 : Encl (gadd (gadd ur (divN qr 2))
      (gsub (gmul ur (hornerG bernB ⟨qr, qi⟩ 24 0).re) (gmul ui (hornerG bernB ⟨qr, qi⟩ 24 0).im)))
      (E' 24 w).re := by
    rw [E1re]
    have h := encl_add (encl_add encur (encl_divN (d := 2) (by norm_num) encq.1))
      (encl_sub (encl_mul encur hS1.1) (encl_mul encui hS1.2))
    simp only [Int.cast_ofNat] at h
    exact h
  have bound : |(Complex.digamma w).re - (E 24 w).re| ≤ ((1000:ℤ):ℝ)/(gS:ℝ) := by
    have h : ‖Complex.digamma w - E 24 w‖
        ≤ Bm (2*(23+1)) / (((2*23+1 : ℕ) : ℝ)+1) * (w.re⁻¹)^(2*23+1+1) := digamma_bound 23 wU
    have e1 : (2*(23+1) : ℕ) = 48 := by norm_num
    have e2 : (2*23+1+1 : ℕ) = 48 := by norm_num
    have e3 : ((2*23+1 : ℕ) : ℝ)+1 = 48 := by norm_num
    rw [e1, e2, e3, wre] at h
    rw [← Complex.sub_re, gS_cast]
    refine (Complex.abs_re_le_norm _).trans (h.trans ?_)
    simpa using digamma_guard
  have bound1 : |(deriv Complex.digamma w).re - (E' 24 w).re| ≤ ((1000:ℤ):ℝ)/(gS:ℝ) := by
    have h : ‖deriv Complex.digamma w - E' 24 w‖
        ≤ Bm (2*(23+1)) * (w.re⁻¹)^(2*(23+1)+1) := trigamma_bound 23 wU
    have e1 : (2*(23+1) : ℕ) = 48 := by norm_num
    have e2 : (2*(23+1)+1 : ℕ) = 49 := by norm_num
    rw [e2, e1, wre] at h
    rw [← Complex.sub_re, gS_cast]
    refine (Complex.abs_re_le_norm _).trans (h.trans ?_)
    simpa using trigamma_guard
  have encsh1 := sh1_sound ency2 y2lo 128
  have encsh2 := sh2_sound hy ency2 y2lo 128
  have h0 := encl_sub (encl_widen encE bound) encsh1
  have h1 := encl_add (encl_widen encE1 bound1) encsh2
  -- the shift by 128
  set z : ℂ := (1/4 : ℂ) + (Y:ℂ) * Complex.I with hz
  have zre : z.re = 1/4 := by simp [hz]
  have zim : z.im = Y := by simp [hz]
  have zpos : 0 < z.re := by rw [zre]; norm_num
  have hw' : z + ((128:ℕ):ℂ) = w := by
    apply Complex.ext
    · rw [Complex.add_re, Complex.natCast_re, zre, wre]
      norm_num
    · rw [Complex.add_im, Complex.natCast_im, zim, wim, add_zero]
  have nsqm : ∀ m : ℕ, Complex.normSq (z + (m:ℂ)) = ((m:ℝ)+1/4)^2 + Y^2 := by
    intro m
    rw [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.natCast_re,
      Complex.natCast_im, zre, zim, add_zero]
    ring
  have tre : ∀ m : ℕ, ((z + (m:ℂ))⁻¹).re = ((m:ℝ)+1/4) / (((m:ℝ)+1/4)^2 + Y^2) := by
    intro m
    rw [Complex.inv_re, nsqm, Complex.add_re, Complex.natCast_re, zre, add_comm (1/4 : ℝ)]
  have tim : ∀ m : ℕ, ((z + (m:ℂ))⁻¹).im = -(Y / (((m:ℝ)+1/4)^2 + Y^2)) := by
    intro m
    rw [Complex.inv_im, nsqm, Complex.add_im, Complex.natCast_im, zim, add_zero, neg_div]
  have shift0 : (Complex.digamma z).re = (Complex.digamma w).re
      - ∑ m ∈ range 128, ((m:ℝ)+1/4) / (((m:ℝ)+1/4)^2 + Y^2) := by
    have hr := Complex.digamma_apply_add_nat (notPole zpos) 128
    rw [hw'] at hr
    have hi := congrArg Complex.re hr
    rw [Complex.add_re, Complex.re_sum, sum_congr rfl (fun m _ => tre m)] at hi
    linarith
  have shift1 : (deriv Complex.digamma z).re = (deriv Complex.digamma w).re
      + ∑ m ∈ range 128,
        (((m:ℝ)+1/4) / (((m:ℝ)+1/4)^2 + Y^2) * (((m:ℝ)+1/4) / (((m:ℝ)+1/4)^2 + Y^2))
          - Y / (((m:ℝ)+1/4)^2 + Y^2) * (Y / (((m:ℝ)+1/4)^2 + Y^2))) := by
    have hr := deriv_shift zpos 128 (by rw [hw']; exact wU)
    rw [hw'] at hr
    have hi := congrArg Complex.re hr
    have term : ∀ m : ℕ, (((z + (m:ℂ))⁻¹)^2).re
        = ((m:ℝ)+1/4) / (((m:ℝ)+1/4)^2 + Y^2) * (((m:ℝ)+1/4) / (((m:ℝ)+1/4)^2 + Y^2))
          - Y / (((m:ℝ)+1/4)^2 + Y^2) * (Y / (((m:ℝ)+1/4)^2 + Y^2)) := by
      intro m
      rw [sq, Complex.mul_re, tre, tim, neg_mul_neg]
    rw [Complex.add_re, Complex.re_sum, sum_congr rfl (fun m _ => term m)] at hi
    exact hi
  rw [shift0, shift1]
  exact ⟨h0, h1⟩

/-! ## The squared exponential series -/

noncomputable def e2T (V : ℝ) (m : ℕ) : ℝ :=
  Real.exp (-(bm m) * (2 * a)) / ((bm m) ^ 2 + V ^ 2) ^ 2

lemma e2sL_sound {v2 : Box} {V : ℝ} (hv : Encl v2 (V*V)) (h0 : 0 ≤ v2.lo) :
    ∀ (n m : ℕ) (num acc : Box) (A : ℝ), Encl num (Real.exp (-(bm m) * (2 * a))) →
      Encl acc A → Encl (e2sL v2 n m num acc) (A + ∑ i ∈ range n, e2T V (m+i)) := by
  intro n
  induction n with
  | zero =>
    intro m num acc A _ ha
    simpa [e2sL] using ha
  | succ n ih =>
    intro m num acc A hn ha
    simp only [e2sL, forceB_eq]
    set p : ℤ := (4*(m:ℤ)+1)*(4*(m:ℤ)+1) with hp
    have encd := encl_add (encl_ofQ p (q := 4) (by norm_num)) hv
    have d0 : 0 < (gadd (ofQ p 4) v2).lo := by
      have c0 : 0 < (ofQ p 4).lo := by
        unfold ofQ fl
        dsimp only
        have hp1 : (1:ℤ) ≤ p := by
          rw [hp]
          nlinarith [Int.natCast_nonneg m]
        have hg : (4:ℤ) ≤ gS := by decide
        have : (4:ℤ) ≤ p * gS := by nlinarith
        omega
      show 0 < (ofQ p 4).lo + v2.lo
      omega
    have ht : Encl (gdiv (gdiv num (gadd (ofQ p 4) v2)) (gadd (ofQ p 4) v2)) (e2T V m) := by
      have h := encl_divP (encl_divP hn encd d0) encd d0
      have e : (p:ℝ)/((4:ℤ):ℝ) + V*V = (bm m)^2 + V^2 := by
        rw [hp]
        unfold bm
        push_cast
        ring
      rw [e, div_div, ← sq] at h
      exact h
    have hn' : Encl (gmul num e4L) (Real.exp (-(bm (m+1)) * (2 * a))) := by
      have e : Real.exp (-(bm (m+1)) * (2 * a))
          = Real.exp (-(bm m) * (2 * a)) * Real.exp (-22/5) := by
        rw [exp_split, exp_split, pow_succ, mul_assoc]
      rw [e]
      exact encl_mul hn encl_e4
    have h := ih (m+1) _ _ _ hn' (encl_add ha ht)
    have e : A + ∑ i ∈ range (n+1), e2T V (m+i)
        = (A + e2T V m) + ∑ i ∈ range n, e2T V (m+1+i) := by
      have e' : ∑ i ∈ range n, e2T V (m+(i+1)) = ∑ i ∈ range n, e2T V (m+1+i) :=
        sum_congr rfl (fun i _ => by rw [show m+(i+1) = m+1+i by omega])
      rw [sum_range_succ', e', Nat.add_zero]
      ring
    rw [e]
    exact h

lemma e2s_tail (V : ℝ) (hV : V ≠ 0) :
    |E2s V - ∑ i ∈ range 44, e2T V i| ≤ (1:ℝ)/(10:ℝ)^80 := by
  have hs : Summable (e2T V) := E2s_summable V hV
  have e : E2s V = ∑ i ∈ range 44, e2T V i + ∑' m, e2T V (m+44) :=
    (hs.sum_add_tsum_nat_add 44).symm
  set q := Real.exp (-22/5) with hq
  have q0 : 0 ≤ q := (Real.exp_pos _).le
  have q1 : q ≤ 13/1000 := q_le
  have qlt : q < 1 := by linarith
  have tnn : ∀ m, 0 ≤ e2T V (m+44) := by
    intro m
    exact div_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have tle : ∀ m, e2T V (m+44) ≤ q^44 * q^m := by
    intro m
    unfold e2T
    have b : (1:ℝ) ≤ (bm (m+44))^2 + V^2 := by
      have h1 : (1:ℝ) ≤ bm (m+44) := by
        unfold bm
        have : (0:ℝ) ≤ m := Nat.cast_nonneg m
        push_cast
        linarith
      nlinarith [sq_nonneg V]
    refine (div_le_self (Real.exp_pos _).le (one_le_pow₀ b)).trans ?_
    rw [exp_split, ← hq, add_comm m 44, pow_add]
    have e1 : Real.exp (-11/10) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    calc Real.exp (-11/10) * (q^44 * q^m) ≤ 1 * (q^44 * q^m) :=
          mul_le_mul_of_nonneg_right e1 (mul_nonneg (pow_nonneg q0 _) (pow_nonneg q0 _))
      _ = q^44 * q^m := one_mul _
  have gs : Summable (fun m => q^44 * q^m) :=
    (summable_geometric_of_lt_one q0 qlt).mul_left _
  have ts : Summable (fun m => e2T V (m+44)) := Summable.of_nonneg_of_le tnn tle gs
  have le1 : ∑' m, e2T V (m+44) ≤ q^44 * (1-q)⁻¹ := by
    refine (ts.tsum_le_tsum tle gs).trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one q0 qlt]
  have inv2 : (1-q)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have num : q^44 * (1-q)⁻¹ ≤ 1/(10:ℝ)^80 := by
    calc q^44 * (1-q)⁻¹ ≤ (13/1000:ℝ)^44 * 2 :=
          mul_le_mul (pow_le_pow_left₀ q0 q1 44) inv2 (inv_nonneg.2 (by linarith)) (by positivity)
      _ ≤ 1/(10:ℝ)^80 := by norm_num
  rw [e, add_sub_cancel_left, abs_of_nonneg (tsum_nonneg tnn)]
  exact le1.trans num

lemma e2sB_sound {v : Box} {V : ℝ} (hv : Encl v V) (h0 : 0 ≤ v.lo) (hV : V ≠ 0) :
    Encl (e2sB v) (E2s V) := by
  unfold e2sB
  simp only [forceB_eq]
  have hv2 : Encl (gmul v v) (V*V) := encl_mul hv hv
  have n0 : Encl e1L (Real.exp (-(bm 0) * (2 * a))) := by
    rw [exp_split, pow_zero, mul_one]
    exact encl_e1
  have h := e2sL_sound hv2 (sq_lo_nonneg h0 (lo_le_hi hv)) 44 0 e1L ⟨0, 0⟩ 0 n0 encl_zero
  have e : (0 + ∑ i ∈ range 44, e2T V (0+i)) = ∑ i ∈ range 44, e2T V i := by
    simp only [zero_add]
  rw [e] at h
  refine encl_widen h ?_
  rw [gS_cast, Int.cast_one]
  exact e2s_tail V hV

/-! ## The prime part -/

lemma trigB_sound {n : ℕ} {vb : Box} {V : ℝ} (hv : Encl vb V)
    (hL : Encl (logL n) (Real.log n)) (hok : (trigB n vb).2.2 = true) :
    Encl (trigB n vb).1 (Real.sin (V * Real.log n))
      ∧ Encl (trigB n vb).2.1 (Real.cos (V * Real.log n)) := by
  unfold trigB at hok ⊢
  simp only [forceB_eq, force_eq] at hok ⊢
  set x := gmul vb (logL n) with hx
  set k := fl (x.lo + piL.lo) (2 * piL.lo) with hk
  set r : Box := ⟨x.lo - 2 * k * piL.hi, x.hi - 2 * k * piL.lo⟩ with hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨k0, r1⟩, r2⟩ := hok
  have encx : Encl x (V * Real.log n) := encl_mul hv hL
  set R : ℝ := V * Real.log n - (k:ℝ) * (2 * Real.pi) with hR
  have encr : Encl r R := by
    have ex := (encl_iff _ _).1 encx
    have ep := (encl_iff _ _).1 encl_pi
    have kR : (0:ℝ) ≤ 2 * (k:ℝ) := by
      have : (0:ℝ) ≤ k := by exact_mod_cast k0
      linarith
    have m1 := mul_le_mul_of_nonneg_left ep.1 kR
    have m2 := mul_le_mul_of_nonneg_left ep.2 kR
    rw [encl_iff, hr, hR]
    dsimp only
    push_cast
    constructor
    · nlinarith only [ex.1, m2]
    · nlinarith only [ex.2, m1]
  have bnd : |R| ≤ 4 := by
    have e := (encl_iff _ _).1 encr
    have l : -4 * (gS:ℝ) ≤ (r.lo:ℝ) := by exact_mod_cast r1
    have u : (r.hi:ℝ) ≤ 4 * (gS:ℝ) := by exact_mod_cast r2
    rw [abs_le]
    exact ⟨le_of_mul_le_mul_right (l.trans e.1) gS_posR,
      le_of_mul_le_mul_right (e.2.trans u) gS_posR⟩
  have hs := sinS_sound encr bnd
  have encr2 : Encl (divN r 2) (R/2) := by
    have h := encl_divN (d := 2) (by norm_num) encr
    simpa using h
  have bnd2 : |R/2| ≤ 4 := by
    rw [abs_div, abs_two]
    linarith [abs_nonneg R]
  have hh := sinS_sound encr2 bnd2
  have hc := encl_sub encl_one (encl_scale (k := 2) (by norm_num) (encl_mul hh hh))
  have ec : (1:ℝ) - ((2:ℤ):ℝ) * (Real.sin (R/2) * Real.sin (R/2)) = Real.cos R := by
    have h1 := Real.cos_two_mul (R/2)
    have h2 := Real.sin_sq_add_cos_sq (R/2)
    rw [show 2 * (R/2) = R by ring] at h1
    rw [h1]
    push_cast
    nlinarith [h2]
  rw [ec, hR, CRALP.ElementarySeries.cosPeriod] at hc
  rw [hR, CRALP.ElementarySeries.sinPeriod] at hs
  exact ⟨hs, hc⟩

noncomputable def pT (V : ℝ) (n : ℕ) : ℝ :=
  W n * ((11/5 - Real.log n) * Real.cos (V * Real.log n) + Real.sin (V * Real.log n) / V)

lemma pOne_sound {n : ℕ} {vb : Box} {V : ℝ} (hv : Encl vb V) (v0 : 0 < vb.lo)
    (hL : Encl (logL n) (Real.log n)) (hW : Encl (wL n) (W n)) (hok : (pOne n vb).2 = true) :
    Encl (pOne n vb).1 (pT V n) := by
  unfold pOne at hok ⊢
  rcases h : trigB n vb with ⟨s, c, o⟩
  rw [h] at hok
  have ht := trigB_sound hv hL (by rw [h]; exact hok)
  rw [h] at ht
  have e115 : Encl (ofQ 11 5) (11/5) := by
    have h := encl_ofQ 11 (q := 5) (by norm_num)
    simpa using h
  unfold pT
  exact encl_mul hW (encl_add (encl_mul (encl_sub e115 hL) ht.2) (encl_divP ht.1 hv v0))

lemma pdB_sound {vb : Box} {V : ℝ} (hv : Encl vb V) (v0 : 0 < vb.lo) (hok : (pdB vb).2 = true) :
    Encl (pdB vb).1 (∑ n ∈ CRALP.PrimeNorm.S, W n * (((2*a - Real.log n) * Real.cos (V * Real.log n)
      + Real.sin (V * Real.log n) / V) / a)) := by
  obtain ⟨l2, l3, l4, l5, l7, l8, l9⟩ := encl_logL
  obtain ⟨w2, w3, w4, w5, w7, w8, w9⟩ := encl_W
  unfold pdB at hok ⊢
  simp only [Bool.and_eq_true] at hok ⊢
  obtain ⟨⟨⟨⟨⟨⟨o2, o3⟩, o4⟩, o5⟩, o7⟩, o8⟩, o9⟩ := hok
  have e : ∑ n ∈ CRALP.PrimeNorm.S, W n * (((2*a - Real.log n) * Real.cos (V * Real.log n)
        + Real.sin (V * Real.log n) / V) / a)
      = 10/11 * (pT V 2 + (pT V 3 + (pT V 4 + (pT V 5 + (pT V 7 + (pT V 8 + pT V 9)))))) := by
    have t : ∀ n : ℕ, W n * (((2*a - Real.log n) * Real.cos (V * Real.log n)
        + Real.sin (V * Real.log n) / V) / a) = 10/11 * pT V n := by
      intro n
      have e1 : (2:ℝ)*a = 11/5 := by unfold a; norm_num
      have e2 : ∀ z : ℝ, z / a = 10/11 * z := by
        intro z
        unfold a
        ring
      rw [e1, e2]
      unfold pT
      ring
    rw [sum_congr rfl (fun n _ => t n), ← mul_sum]
    congr 1
    unfold CRALP.PrimeNorm.S
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  rw [e]
  have c : Encl (ofQ 10 11) (10/11) := by
    have h := encl_ofQ 10 (q := 11) (by norm_num)
    simpa using h
  exact encl_mul c (encl_add (pOne_sound hv v0 (by exact_mod_cast l2) w2 o2)
    (encl_add (pOne_sound hv v0 (by exact_mod_cast l3) w3 o3)
    (encl_add (pOne_sound hv v0 (by exact_mod_cast l4) w4 o4)
    (encl_add (pOne_sound hv v0 (by exact_mod_cast l5) w5 o5)
    (encl_add (pOne_sound hv v0 (by exact_mod_cast l7) w7 o7)
    (encl_add (pOne_sound hv v0 (by exact_mod_cast l8) w8 o8)
    (pOne_sound hv v0 (by exact_mod_cast l9) w9 o9)))))))

/-! ## The boundary coefficient -/

lemma encl_p2 (e : Bool) : Encl (p2B e) (P e (-a) * P e (-a)) := by
  have h1 : 0 < e1L.lo := by decide +kernel
  have inv := encl_divP encl_one encl_e1 h1
  have s : Encl (ofQ (if e then 2 else -2) 1) (if e then (2:ℝ) else -2) := by
    cases e
    · have h := encl_ofQ (-2) (q := 1) (by norm_num)
      simpa using h
    · have h := encl_ofQ 2 (q := 1) (by norm_num)
      simpa using h
  have h := encl_divN (d := 4) (by norm_num) (encl_add (encl_add encl_e1 inv) s)
  have eq : (Real.exp (-11/10) + 1 / Real.exp (-11/10) + (if e then (2:ℝ) else -2)) / ((4:ℤ):ℝ)
      = P e (-a) * P e (-a) := by
    have x : -a / 2 = -(11/20 : ℝ) := by unfold a; norm_num
    have ex : Real.exp (-11/10) = Real.exp (-(11/20)) * Real.exp (-(11/20)) := by
      rw [← Real.exp_add]
      norm_num
    have y : Real.exp (-(11/20 : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
    have inv2 : Real.exp (11/20) = (Real.exp (-(11/20 : ℝ)))⁻¹ := by
      rw [Real.exp_neg, inv_inv]
    unfold P
    cases e
    · simp only [Bool.false_eq_true, if_false]
      rw [x, Real.sinh_eq, neg_neg, ex, inv2]
      generalize Real.exp (-(11/20 : ℝ)) = z at y ⊢
      have h1 : z * z⁻¹ = 1 := mul_inv_cancel₀ y
      rw [one_div, mul_inv]
      push_cast
      linear_combination (1/2 : ℝ) * h1
    · simp only [if_true]
      rw [x, Real.cosh_eq, neg_neg, ex, inv2]
      generalize Real.exp (-(11/20 : ℝ)) = z at y ⊢
      have h1 : z * z⁻¹ = 1 := mul_inv_cancel₀ y
      rw [one_div, mul_inv]
      push_cast
      linear_combination (-1/2 : ℝ) * h1
  rw [eq] at h
  exact h

lemma cm_sq (e : Bool) (j : ℕ) : cm e j * cm e j
    = 40/11 * (v j * v j * (P e (-a) * P e (-a)))
      / (v j * v j + 1/4) / (v j * v j + 1/4) := by
  have ha : (0:ℝ) < a := by unfold a; norm_num
  have s : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
  have c : (40/11 : ℝ) = 4 / a := by unfold a; norm_num
  have l : cm e j * cm e j
      = (2 * v j * P e (-a)) * (2 * v j * P e (-a))
        / ((Real.sqrt a * Real.sqrt a) * ((v j * v j + 1/4) * (v j * v j + 1/4))) := by
    unfold cm
    rw [div_mul_div_comm]
    congr 1
    ring
  rw [l, s, c, div_div, div_mul_eq_mul_div, div_div]
  congr 1
  ring

lemma encl_cm2 {v2 : Box} (e : Bool) (j : ℕ) (hv : Encl v2 (v j * v j)) (h0 : 0 ≤ v2.lo) :
    Encl (cm2B e v2) (cm e j * cm e j) := by
  unfold cm2B
  simp only [forceB_eq]
  have q : Encl (ofQ 1 4) (1/4) := by
    have h := encl_ofQ 1 (q := 4) (by norm_num)
    simpa using h
  have c : Encl (ofQ 40 11) (40/11) := by
    have h := encl_ofQ 40 (q := 11) (by norm_num)
    simpa using h
  have d0 : 0 < (gadd v2 (ofQ 1 4)).lo := by
    have c0 : 0 < (ofQ 1 4).lo := by decide +kernel
    show 0 < v2.lo + (ofQ 1 4).lo
    omega
  have d := encl_add hv q
  rw [cm_sq]
  exact encl_divP (encl_divP (encl_mul c (encl_mul hv (encl_p2 e))) d d0) d d0

/-! ## The diagonal pair -/

lemma vB_pos (j : ℕ) (hj : 1 ≤ j) : 0 < (vB j).lo := by
  have p : (11:ℤ) ≤ piL.lo := by decide +kernel
  have jZ : (1:ℤ) ≤ j := by exact_mod_cast hj
  unfold vB fl
  dsimp only
  have : (11:ℤ) ≤ 5 * (j:ℤ) * piL.lo := by nlinarith
  omega

lemma encl_kb : Encl kbox (2 / a) := encl_kbox

/-- Every frequency whose internal checks pass has proven ranges for its diagonal entries. -/
theorem diag_sound (e : Bool) (j : ℕ) (hj : 1 ≤ j) (hok : (diagCalc e j).2.2 = true) :
    Encl (diagCalc e j).1 (CRALP.Assemble.bE e (some j) (some j))
      ∧ Encl (diagCalc e j).2.1 (CRALP.Assemble.cE e (some j) (some j)) := by
  have eb : CRALP.Assemble.bE e (some j) (some j) = CRALP.Assemble.bD e j := if_pos rfl
  have ec : CRALP.Assemble.cE e (some j) (some j)
      = CRALP.Comparator.Dcap j - CRALP.Assemble.pD j := if_pos rfl
  rw [eb, ec]
  unfold diagCalc at hok ⊢
  simp only [forceB_eq] at hok ⊢
  set vb := vB j with hvb
  have encv : Encl vb (v j) := encl_v j
  have v0 : 0 ≤ vb.lo := vB_lo j
  have vpos : 0 < vb.lo := vB_pos j hj
  have Vne : v j ≠ 0 := by
    unfold v a
    have : (0:ℝ) < j := by exact_mod_cast hj
    have := Real.pi_pos
    positivity
  set y := divN vb 2 with hy
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨oim, ore⟩, opd⟩ := hok
  have ency : Encl y (v j / 2) := by
    have h := encl_divN (d := 2) (by norm_num) encv
    simpa using h
  have y0 : 0 ≤ y.lo := by
    show 0 ≤ vb.lo / 2
    exact Int.ediv_nonneg v0 (by norm_num)
  have ez : (1/4 : ℂ) + ((v j / 2 : ℝ):ℂ) * Complex.I = zv (v j) := by
    unfold zv
    push_cast
    ring
  have encim := imPsi_sound ency y0 oim
  have encre := psiRe_sound ency y0 ore
  rw [ez] at encim encre
  have encp := pdB_sound encv vpos opd
  have encpD : Encl (pdB vb).1 (CRALP.Assemble.pD j) := encp
  have encv2 : Encl (gmul vb vb) (v j * v j) := encl_mul encv encv
  have v2lo : 0 ≤ (gmul vb vb).lo := sq_lo_nonneg v0 (lo_le_hi encv)
  have dc := dcap_eq j
  have encD : Encl (ofQ (dcapQ j).1 (dcapQ j).2) (CRALP.Comparator.Dcap j) := by
    rw [dc.1]
    exact encl_ofQ _ dc.2
  refine ⟨?_, encl_sub encD encpD⟩
  unfold bdB
  simp only [forceB_eq]
  set im := (imPsi y).1 with him
  set re0 := (psiRe y).1 with hre0
  set re1 := (psiRe y).2.1 with hre1
  have encc := encl_scale (k := 2) (by norm_num) (encl_cm2 e j encv2 v2lo)
  have ences := encl_mul encv2 (e2sB_sound encv v0 Vne)
  have encsc : Encl (if e then scale 2 (cm2B e (gmul vb vb)) else gneg (scale 2 (cm2B e (gmul vb vb))))
      (sg e * (2 * (cm e j * cm e j))) := by
    cases e
    · have h := encl_neg encc
      simpa [sg] using h
    · simpa [sg] using encc
  have encses : Encl (if e then gmul (gmul vb vb) (e2sB vb)
        else gneg (gmul (gmul vb vb) (e2sB vb)))
      (sg e * (v j * v j * E2s (v j))) := by
    cases e
    · have h := encl_neg ences
      simpa [sg] using h
    · simpa [sg] using ences
  have s4 : 0 < (scale 4 vb).lo := by
    show 0 < 4 * vb.lo
    omega
  have encq1 := encl_divP encim (encl_scale (k := 4) (by norm_num) encv) s4
  have encq2 := encl_divN (d := 8) (by norm_num) encre.2
  have encinner := encl_add (encl_sub encq1 encq2) encses
  have encg := encl_sub (encl_sub encre.1 encl_logPi) (encl_mul encl_kb encinner)
  have h := encl_add (encl_sub encsc encpD) encg
  have eq : CRALP.Assemble.bD e j
      = sg e * (2 * (cm e j * cm e j)) - CRALP.Assemble.pD j
        + ((Complex.digamma (zv (v j))).re - Real.log π
          - 2 / a * ((Complex.digamma (zv (v j))).im / (((4:ℤ):ℝ) * v j)
            - (deriv Complex.digamma (zv (v j))).re / ((8:ℤ):ℝ)
            + sg e * (v j * v j * E2s (v j)))) := by
    have R : 2 / a * v j ^ 2 * (R2s (v j) - -(sg e) * E2s (v j))
        = 2 / a * ((Complex.digamma (zv (v j))).im / (((4:ℤ):ℝ) * v j)
          - (deriv Complex.digamma (zv (v j))).re / ((8:ℤ):ℝ)
          + sg e * (v j * v j * E2s (v j))) := by
      have A : v j ^ 2 * ((Complex.digamma (zv (v j))).im / (4 * v j ^ 3))
          = (Complex.digamma (zv (v j))).im / (4 * v j) := by
        rw [← mul_div_assoc, div_eq_div_iff (mul_ne_zero four_ne_zero (pow_ne_zero 3 Vne))
          (mul_ne_zero four_ne_zero Vne)]
        ring
      have B : v j ^ 2 * ((deriv Complex.digamma (zv (v j))).re / (8 * v j ^ 2))
          = (deriv Complex.digamma (zv (v j))).re / 8 := by
        rw [← mul_div_assoc, div_eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 Vne))
          (by norm_num)]
        ring
      have split : 2 / a * v j ^ 2 * (R2s (v j) - -(sg e) * E2s (v j))
          = 2 / a * (v j ^ 2 * ((Complex.digamma (zv (v j))).im / (4 * v j ^ 3))
            - v j ^ 2 * ((deriv Complex.digamma (zv (v j))).re / (8 * v j ^ 2))
            + sg e * (v j * v j * E2s (v j))) := by
        unfold R2s
        ring
      rw [split, A, B]
      simp only [Int.cast_ofNat]
    unfold CRALP.Assemble.bD CRALP.Assemble.pD
    rw [gammaBracket_eq, R]
    ring
  rw [eq]
  exact h

end CRALP.Freq

#print axioms CRALP.Freq.logU_sound
#print axioms CRALP.Freq.encl_logPi
#print axioms CRALP.Freq.psiRe_sound
#print axioms CRALP.Freq.e2sB_sound
#print axioms CRALP.Freq.pdB_sound
#print axioms CRALP.Freq.encl_cm2
#print axioms CRALP.Freq.diag_sound
