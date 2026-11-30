import FarOsc

/-! The pole-function terms past the cutoff: their leading expression, the remainders with
inverse square and cube bounds, and the square-sum bound `P`. With `FarSeries` this bounds both
far-tail fields of `Bounds` by finitely computable expressions. -/

namespace CRALP.FarPole

open Finset Filter Topology CRALP.Assembly CRALP.Attachment CRALP.Tail CRALP.Comparator
  CRALP.Short CRALP.Reduce CRALP.Entries CRALP.GammaSine CRALP.GammaEntries CRALP.PoleGamma
  CRALP.Assemble CRALP.Represent CRALP.FarCoeff CRALP.FarSeries CRALP.FarOsc
  CRALP.Coefficients CRALP.Digamma
open scoped Real BigOperators Classical

/-! ## The Gamma weight against the logarithm -/

lemma psi_x0_lim : Tendsto (fun N : ℕ => Real.log N - ∑ n ∈ range N, 2 / bm n) atTop
    (𝓝 (Complex.digamma x0).re) := by
  have h := (Complex.continuous_re.tendsto _).comp (psi_shift x0)
  rw [Complex.zero_re] at h
  have h' := (tendsto_const_nhds (x := (Complex.digamma x0).re)).sub h
  rw [sub_zero] at h'
  refine h'.congr fun N => ?_
  rw [Function.comp_apply, Complex.sub_re, Complex.ofReal_re,
    CRALP.Comparator.psi_shift_sum x0_pos, Complex.add_re, Complex.re_sum]
  have e : ∑ n ∈ range N, ((x0 + (n:ℂ))⁻¹).re = ∑ n ∈ range N, 2 / bm n :=
    sum_congr rfl fun n _ => by rw [inv_x0, Complex.ofReal_re]
  rw [e]
  ring

lemma psi_zv_lim (u : ℝ) :
    Tendsto (fun N : ℕ => Real.log N - ∑ n ∈ range N, 2 * bm n / ((bm n) ^ 2 + u ^ 2)) atTop
      (𝓝 (Complex.digamma (zv u)).re) := by
  have h := psi_x0_lim.add (symbol_series u).tendsto_sum_nat
  rw [add_sub_cancel] at h
  refine h.congr fun N => ?_
  have e : ∀ n ∈ range N, 2 * u ^ 2 / (bm n * ((bm n) ^ 2 + u ^ 2))
      = 2 / bm n - 2 * bm n / ((bm n) ^ 2 + u ^ 2) := by
    intro n _
    have h1 := (bm_pos n).ne'
    have h2 := (den_pos u n).ne'
    field_simp
    ring
  rw [sum_congr rfl e, sum_sub_distrib]
  ring

lemma cell_bound (u : ℝ) (u0 : 0 < u) (n : ℕ) :
    |2 * bm n / ((bm n) ^ 2 + u ^ 2)
        - (Real.log ((bm (n+1)) ^ 2 + u ^ 2) - Real.log ((bm n) ^ 2 + u ^ 2)) / 2|
      ≤ 2 / u * (Real.arctan (bm (n+1) / u) - Real.arctan (bm n / u)) := by
  set f : ℝ → ℝ := fun y => y / (y ^ 2 + u ^ 2) with hf
  set k : ℝ → ℝ := fun y => Real.arctan (y / u) / u with hk
  have den : ∀ y : ℝ, 0 < y ^ 2 + u ^ 2 := fun y => by positivity
  have df : ∀ y, HasDerivAt f ((u ^ 2 - y ^ 2) / (y ^ 2 + u ^ 2) ^ 2) y := by
    intro y
    have h := (hasDerivAt_id y).div ((hasDerivAt_pow 2 y).add_const (u ^ 2)) (den y).ne'
    refine h.congr_deriv ?_
    simp only [id_eq]
    have := (den y).ne'
    push_cast
    field_simp
    ring
  have dk : ∀ y, HasDerivAt k (1 / (y ^ 2 + u ^ 2)) y := by
    intro y
    have h := (((hasDerivAt_id y).div_const u).arctan).div_const u
    refine h.congr_deriv ?_
    simp only [id_eq]
    have h1 : u ≠ 0 := u0.ne'
    have h2 := (den y).ne'
    have h3 : 1 + (y / u) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have mono : ∀ s : ℝ, s ^ 2 = 1 → Monotone (fun y => k y + s * f y) := by
    intro s hs
    refine monotone_of_hasDerivAt_nonneg
      (fun y => (dk y).add ((df y).const_mul s)) (fun y => ?_)
    have q := (den y).ne'
    have e : 1 / (y ^ 2 + u ^ 2) + s * ((u ^ 2 - y ^ 2) / (y ^ 2 + u ^ 2) ^ 2)
        = (y ^ 2 + u ^ 2 + s * (u ^ 2 - y ^ 2)) / (y ^ 2 + u ^ 2) ^ 2 := by
      field_simp
    show 0 ≤ 1 / (y ^ 2 + u ^ 2) + s * ((u ^ 2 - y ^ 2) / (y ^ 2 + u ^ 2) ^ 2)
    rw [e]
    refine div_nonneg ?_ (sq_nonneg _)
    have : s = 1 ∨ s = -1 := sq_eq_one_iff.mp hs
    rcases this with h | h <;> rw [h]
    · nlinarith [sq_nonneg u]
    · nlinarith [sq_nonneg y]
  have step : bm (n+1) = bm n + 2 := by
    unfold bm
    push_cast
    ring
  have lt : bm n < bm (n+1) := by linarith
  set F : ℝ → ℝ := fun y => Real.log (y ^ 2 + u ^ 2) / 2 with hF
  have dF : ∀ y, HasDerivAt F (f y) y := by
    intro y
    have h := (((hasDerivAt_pow 2 y).add_const (u ^ 2)).log (den y).ne').div_const 2
    refine h.congr_deriv ?_
    simp only [hf]
    have := (den y).ne'
    push_cast
    field_simp
  obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope F f lt
    (fun y _ => (dF y).continuousAt.continuousWithinAt) (fun y _ => dF y)
  have two : bm (n+1) - bm n = 2 := by linarith
  rw [two] at hc2
  have lhs : 2 * bm n / ((bm n) ^ 2 + u ^ 2)
        - (Real.log ((bm (n+1)) ^ 2 + u ^ 2) - Real.log ((bm n) ^ 2 + u ^ 2)) / 2
      = 2 * (f (bm n) - f c) := by
    rw [hc2]
    simp only [hf, hF]
    ring
  have a1 := mono 1 (one_pow 2) hc1.1.le
  have a2 := mono (-1) (by norm_num) hc1.1.le
  have top : k c ≤ k (bm (n+1)) := by
    simp only [hk]
    exact div_le_div_of_nonneg_right
      (Real.arctan_strictMono.monotone (div_le_div_of_nonneg_right hc1.2.le u0.le)) u0.le
  have bound : |f (bm n) - f c| ≤ k (bm (n+1)) - k (bm n) := by
    simp only at a1 a2
    rw [abs_le]
    constructor <;> linarith
  rw [lhs, abs_mul, abs_two]
  refine (mul_le_mul_of_nonneg_left bound two_pos.le).trans (le_of_eq ?_)
  simp only [hk]
  ring

theorem gamma_log (u : ℝ) (u1 : 1 ≤ u) :
    |gammaBracket u - Real.log (u / (2 * π))| ≤ 4 / u := by
  have u0 : 0 < u := by linarith
  set L : ℝ := (Complex.digamma (zv u)).re with hL
  set base : ℝ := Real.log ((bm 0) ^ 2 + u ^ 2) / 2 - Real.log 2 with hbase
  have den : ∀ m : ℕ, 0 < (bm m) ^ 2 + u ^ 2 := fun m => den_pos u m
  have close : ∀ N : ℕ, |(Real.log N - ∑ n ∈ range N, 2 * bm n / ((bm n) ^ 2 + u ^ 2))
      - (Real.log N - (Real.log ((bm N) ^ 2 + u ^ 2) - Real.log ((bm 0) ^ 2 + u ^ 2)) / 2)|
        ≤ π / u := by
    intro N
    have tel : ∑ n ∈ range N,
          (Real.log ((bm (n+1)) ^ 2 + u ^ 2) - Real.log ((bm n) ^ 2 + u ^ 2)) / 2
        = (Real.log ((bm N) ^ 2 + u ^ 2) - Real.log ((bm 0) ^ 2 + u ^ 2)) / 2 := by
      rw [← sum_div, sum_range_sub (fun n => Real.log ((bm n) ^ 2 + u ^ 2))]
    rw [← tel]
    have e : ∀ x y z : ℝ, (x - y) - (x - z) = -(y - z) := fun x y z => by ring
    rw [e, abs_neg, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum fun n _ => cell_bound u u0 n).trans ?_)
    rw [← mul_sum, sum_range_sub (fun n => Real.arctan (bm n / u))]
    have a := Real.arctan_lt_pi_div_two (bm N / u)
    have b : 0 ≤ Real.arctan (bm 0 / u) :=
      Real.arctan_nonneg.mpr (div_nonneg (bm_pos 0).le u0.le)
    have e2 : π / u = 2 / u * (π / 2) := by
      have := u0.ne'
      field_simp
    rw [e2]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have mid : Tendsto (fun N : ℕ => Real.log N
      - (Real.log ((bm N) ^ 2 + u ^ 2) - Real.log ((bm 0) ^ 2 + u ^ 2)) / 2) atTop
        (𝓝 base) := by
    have inv : Tendsto (fun N : ℕ => (1:ℝ) / N) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 1
    have q : Tendsto (fun N : ℕ => (2 + (1/2) * ((1:ℝ) / N)) ^ 2 + u ^ 2 * ((1:ℝ) / N) ^ 2)
        atTop (𝓝 ((2:ℝ) ^ 2)) := by
      have h := (((inv.const_mul (1/2 : ℝ)).const_add 2).pow 2).add
        ((inv.pow 2).const_mul (u ^ 2))
      simpa using h
    have lq := (q.log (by norm_num)).div_const 2
    have e4 : Real.log ((2:ℝ) ^ 2) / 2 = Real.log 2 := by
      rw [Real.log_pow]
      push_cast
      ring
    rw [e4] at lq
    have h := (tendsto_const_nhds (x := Real.log ((bm 0) ^ 2 + u ^ 2) / 2)).sub lq
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have N0 : (0:ℝ) < N := by exact_mod_cast hN
    have fac : (bm N) ^ 2 + u ^ 2
        = (N:ℝ) ^ 2 * ((2 + (1/2) * ((1:ℝ) / N)) ^ 2 + u ^ 2 * ((1:ℝ) / N) ^ 2) := by
      unfold bm
      have := N0.ne'
      field_simp
    have pos : 0 < (2 + (1/2) * ((1:ℝ) / N)) ^ 2 + u ^ 2 * ((1:ℝ) / N) ^ 2 := by positivity
    rw [fac, Real.log_mul (pow_ne_zero 2 N0.ne') pos.ne', Real.log_pow]
    push_cast
    ring
  have lim := ((psi_zv_lim u).sub mid).abs
  have main : |L - base| ≤ π / u := le_of_tendsto' lim close
  have corr : |base - Real.log (u / 2)| ≤ 1 / (8 * u ^ 2) := by
    have u2 : 0 < u ^ 2 := by positivity
    have e : base - Real.log (u / 2) = Real.log (1 + 1 / (4 * u ^ 2)) / 2 := by
      have e1 : (bm 0) ^ 2 + u ^ 2 = u ^ 2 * (1 + 1 / (4 * u ^ 2)) := by
        rw [bm_zero]
        have := u0.ne'
        field_simp
        ring
      rw [hbase, e1, Real.log_mul u2.ne' (by positivity), Real.log_pow,
        Real.log_div u0.ne' two_ne_zero]
      push_cast
      ring
    have p : 0 ≤ 1 / (4 * u ^ 2) := by positivity
    have l0 : 0 ≤ Real.log (1 + 1 / (4 * u ^ 2)) := Real.log_nonneg (by linarith)
    have l1 : Real.log (1 + 1 / (4 * u ^ 2)) ≤ 1 / (4 * u ^ 2) := by
      have h := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (4 * u ^ 2) by linarith)
      linarith
    rw [e, abs_of_nonneg (div_nonneg l0 two_pos.le)]
    refine (div_le_div_of_nonneg_right l1 two_pos.le).trans (le_of_eq ?_)
    ring
  have split : gammaBracket u - Real.log (u / (2 * π))
      = (L - base) + (base - Real.log (u / 2)) := by
    have e : Real.log (u / (2 * π)) = Real.log (u / 2) - Real.log π := by
      rw [← Real.log_div (div_ne_zero u0.ne' two_ne_zero) Real.pi_ne_zero, div_div]
    rw [gammaBracket_eq, e, hL]
    ring
  rw [split]
  refine (abs_add_le _ _).trans ((add_le_add main corr).trans ?_)
  have h1 : 1 / (8 * u ^ 2) ≤ (1/8) / u := by
    rw [div_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith
  have h2 : π / u + (1/8) / u ≤ 4 / u := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith [Real.pi_lt_d4]) u0.le
  linarith

lemma g0_le : |gammaBracket 0| ≤ 7 := by
  have z : zv 0 = x0 := by
    unfold zv x0
    simp
  have h := real_gap (1/4) (by norm_num)
  have x : (((1/4 : ℝ)) : ℂ) = x0 := rfl
  rw [x] at h
  have r := (Complex.abs_re_le_norm _).trans h
  have lx : Complex.log x0 = ((Real.log (1/4) : ℝ) : ℂ) := by
    unfold x0
    rw [Complex.ofReal_log (by norm_num)]
  rw [Complex.sub_re, lx, Complex.ofReal_re] at r
  have l4 : Real.log (1/4) = -(2 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have lp1 : 0 ≤ Real.log π := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have lp2 : Real.log π ≤ 3/2 := by
    have h4 : Real.log π ≤ Real.log 4 :=
      Real.log_le_log Real.pi_pos (by linarith [Real.pi_lt_d4])
    have e : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    have := Real.log_two_lt_d9
    linarith
  have a := Real.log_two_lt_d9
  have b := Real.log_two_gt_d9
  rw [l4, abs_le] at r
  rw [gammaBracket_eq, z, abs_le]
  norm_num at r
  constructor <;> linarith [r.1, r.2]

lemma G_le (u : ℝ) (hu : 2000 ≤ u) : |gammaBracket u| ≤ u / 2 := by
  have h := gamma_log u (by linarith)
  have u0 : 0 < u := by linarith
  have y1 : 1 ≤ u / (2 * π) := by
    rw [one_le_div Real.two_pi_pos]
    linarith [Real.pi_lt_d4]
  have l0 := Real.log_nonneg y1
  have l1 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos y1)
  have l2 : u / (2 * π) ≤ u / 6 := by
    refine div_le_div_of_nonneg_left u0.le (by norm_num) ?_
    linarith [Real.pi_gt_three]
  have s : 4 / u ≤ 1 := by
    rw [div_le_one u0]
    linarith
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-! ## The pole-function series -/

noncomputable def D0c (e : Bool) : ℝ :=
  Ib e (1/2) - 2 * b0 e + b1 e * S1c + b0 e / 4 * S2c

/-- The records' `D`. -/
noncomputable def Dc (e : Bool) : ℝ := D0c e - ∑' n, ec e n

/-- The weighted exponential sum, the records' `E2`. -/
noncomputable def E2c (e : Bool) : ℝ := ∑' n, |ec e n| * bm (n+1) ^ 2

lemma E2_summable (e : Bool) : Summable (fun n => |ec e n| * bm (n+1) ^ 2) := by
  have geo : Summable (fun n : ℕ => 2 * (|b0 e| + |b1 e|) * (Real.exp (-2)) ^ n) := by
    refine (summable_geometric_of_lt_one (Real.exp_pos _).le ?_).mul_left _
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    (fun n => ?_) geo
  set β : ℝ := bm (n+1) with hβ
  have hb : 5/2 ≤ β := bm_big n
  have β0 : 0 < β := by linarith
  have q0 : 0 < β ^ 2 - 1/4 := by nlinarith
  have s : |sg e| = 1 := by cases e <;> simp [sg]
  have x0 : 0 ≤ ex β := (Real.exp_pos _).le
  have w : |β * b0 e - b1 e| ≤ β * |b0 e| + |b1 e| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos β0]
  have a1 : |ec e n| ≤ ex β * (β * |b0 e| + |b1 e|) / (β ^ 2 - 1/4) := by
    unfold ec
    rw [← hβ, abs_div, abs_of_pos q0, abs_mul, abs_mul, s, one_mul, abs_of_nonneg x0]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left w x0) q0.le
  have ratio : β ^ 2 / (β ^ 2 - 1/4) ≤ 2 := by
    rw [div_le_iff₀ q0]
    nlinarith
  have a2 : |ec e n| * β ^ 2 ≤ 2 * (ex β * (β * |b0 e| + |b1 e|)) := by
    refine (mul_le_mul_of_nonneg_right a1 (sq_nonneg _)).trans ?_
    have e1 : ex β * (β * |b0 e| + |b1 e|) / (β ^ 2 - 1/4) * β ^ 2
        = ex β * (β * |b0 e| + |b1 e|) * (β ^ 2 / (β ^ 2 - 1/4)) := by ring
    rw [e1, mul_comm 2]
    exact mul_le_mul_of_nonneg_left ratio
      (mul_nonneg x0 (add_nonneg (mul_nonneg β0.le (abs_nonneg _)) (abs_nonneg _)))
  have k1 : β * ex β ≤ Real.exp (-β) := by
    have h1 : β ≤ Real.exp (β * (6/5)) := by
      have := Real.add_one_le_exp (β * (6/5))
      linarith
    have e1 : Real.exp (-β) = Real.exp (β * (6/5)) * ex β := by
      unfold ex a
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right h1 x0
  have k2 : ex β ≤ Real.exp (-β) := by
    unfold ex a
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  have a3 : ex β * (β * |b0 e| + |b1 e|) ≤ Real.exp (-β) * (|b0 e| + |b1 e|) := by
    have e1 : ex β * (β * |b0 e| + |b1 e|) = (β * ex β) * |b0 e| + ex β * |b1 e| := by ring
    rw [e1, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right k1 (abs_nonneg _))
      (mul_le_mul_of_nonneg_right k2 (abs_nonneg _))
  have a4 : Real.exp (-β) ≤ (Real.exp (-2)) ^ n := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    rw [hβ]
    unfold bm
    push_cast
    linarith
  refine a2.trans ?_
  have c0 : 0 ≤ |b0 e| + |b1 e| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have e2 : 2 * (|b0 e| + |b1 e|) * (Real.exp (-2)) ^ n
      = 2 * ((Real.exp (-2)) ^ n * (|b0 e| + |b1 e|)) := by ring
  rw [e2]
  exact mul_le_mul_of_nonneg_left (a3.trans (mul_le_mul_of_nonneg_right a4 c0)) two_pos.le

lemma ec_sum (e : Bool) : Summable (ec e) := by
  refine Summable.of_norm_bounded (E2_summable e) fun n => ?_
  rw [Real.norm_eq_abs]
  refine le_mul_of_one_le_right (abs_nonneg _) ?_
  have := bm_big n
  nlinarith

lemma ec_diff (e : Bool) (u : ℝ) (u0 : 0 < u) :
    |(∑' n, ec e n / (bm (n+1) ^ 2 + u ^ 2)) - (∑' n, ec e n) / u ^ 2| ≤ E2c e / u ^ 4 := by
  have h := (ec_summable e u).hasSum.sub ((ec_sum e).hasSum.div_const (u ^ 2))
  have hb := (E2_summable e).hasSum.div_const (u ^ 4)
  rw [← h.tsum_eq]
  refine (le_of_eq (Real.norm_eq_abs _).symm).trans (tsum_of_norm_bounded hb fun n => ?_)
  have d := den_pos u (n+1)
  have u2 : 0 < u ^ 2 := by positivity
  have e1 : ec e n / (bm (n+1) ^ 2 + u ^ 2) - ec e n / u ^ 2
      = -(ec e n * bm (n+1) ^ 2 / (u ^ 2 * (bm (n+1) ^ 2 + u ^ 2))) := by
    have := d.ne'
    have := u2.ne'
    field_simp
    ring
  rw [Real.norm_eq_abs, e1, abs_neg, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (bm (n+1))),
    abs_of_pos (mul_pos u2 d)]
  refine div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (sq_nonneg _))
    (by positivity) ?_
  have e2 : u ^ 4 = u ^ 2 * u ^ 2 := by ring
  rw [e2]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) u2.le

lemma tri5 (x1 x2 x3 x4 x5 : ℝ) :
    |x1 + x2 + x3 + x4 + x5| ≤ |x1| + |x2| + |x3| + |x4| + |x5| := by
  have h1 := abs_add_le (x1 + x2 + x3 + x4) x5
  have h2 := abs_add_le (x1 + x2 + x3) x4
  have h3 := abs_add_le (x1 + x2) x3
  have h4 := abs_add_le x1 x2
  linarith

lemma EsP_bound (e : Bool) (j : ℕ) (hj : 2049 ≤ j) :
    |EsP e j - Dc e / v j ^ 2|
      ≤ (|b1 e| + |b0 e| / 4) / v j ^ 3
        + (|D0c e| / 4 + E2c e + |b1 e| + |b0 e| / 2) / v j ^ 4 := by
  have hv := v_big hj
  set u : ℝ := v j with hu
  have u0 : 0 < u := by linarith
  set den : ℝ := u ^ 2 + 1/4 with hden
  have d0 : 0 < den := by positivity
  have du : u ^ 2 ≤ den := by
    rw [hden]
    linarith
  have R0 : 0 ≤ Rs u := by
    have h : HasSum (fun m => 1 / ((bm m) ^ 2 + u ^ 2)) (Rs u) := R_eq u u0.ne'
    exact h.nonneg fun m => by positivity
  have R1 : Rs u ≤ 1 / u := by
    have h := res_le u u0
    have s : 1 / u ≤ 1 / 2000 := one_div_le_one_div_of_le (by norm_num) hv
    have p := Real.pi_lt_d4
    have one : u * Rs u ≤ 1 := by linarith
    rw [le_div_iff₀ u0, mul_comm]
    exact one
  have lam : |Lam j| ≤ 2 * u := by
    unfold Lam
    rw [← hu]
    have a1 := G_le u hv
    have a2 := g0_le
    have a3 := abs_sub (gammaBracket u) (gammaBracket 0)
    linarith
  have split : EsP e j - Dc e / u ^ 2
      = D0c e * (1 / den - 1 / u ^ 2) + b1 e / den ^ 2 + -(b1 e * Rs u / den)
        + (b0 e / (2 * den ^ 2) + -(b0 e * Lam j / (8 * u ^ 2 * den)))
        + -((∑' n, ec e n / (bm (n+1) ^ 2 + u ^ 2)) - (∑' n, ec e n) / u ^ 2) := by
    unfold EsP Dc D0c
    rw [← hu, ← hden]
    have := d0.ne'
    have := u0.ne'
    field_simp
    ring
  have d4 : u ^ 4 ≤ den ^ 2 := by
    have h := pow_le_pow_left₀ (sq_nonneg u) du 2
    have e4 : (u ^ 2) ^ 2 = u ^ 4 := by ring
    linarith
  have u4 : 0 < u ^ 4 := by positivity
  have t1 : |D0c e * (1 / den - 1 / u ^ 2)| ≤ |D0c e| / 4 / u ^ 4 := by
    have e1 : 1 / den - 1 / u ^ 2 = -((1/4) / (u ^ 2 * den)) := by
      rw [hden]
      have : u ^ 2 + 1/4 ≠ 0 := by positivity
      have := u0.ne'
      field_simp
      ring
    rw [abs_mul, e1, abs_neg, abs_of_nonneg (show (0:ℝ) ≤ (1/4) / (u ^ 2 * den) from
      div_nonneg (by norm_num) (mul_nonneg (sq_nonneg u) d0.le))]
    have q : (1/4) / (u ^ 2 * den) ≤ (1/4) / u ^ 4 := by
      refine div_le_div_of_nonneg_left (by norm_num) u4 ?_
      have e4 : u ^ 4 = u ^ 2 * u ^ 2 := by ring
      rw [e4]
      exact mul_le_mul_of_nonneg_left du (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left q (abs_nonneg _)).trans (le_of_eq ?_)
    ring
  have t2 : |b1 e / den ^ 2| ≤ |b1 e| / u ^ 4 := by
    rw [abs_div, abs_of_pos (pow_pos d0 2)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) u4 d4
  have t3 : |-(b1 e * Rs u / den)| ≤ |b1 e| / u ^ 3 := by
    rw [abs_neg, abs_div, abs_mul, abs_of_nonneg R0, abs_of_pos d0]
    have n1 : |b1 e| * Rs u ≤ |b1 e| * (1 / u) := mul_le_mul_of_nonneg_left R1 (abs_nonneg _)
    refine (div_le_div₀ (by positivity) n1 (by positivity) du).trans (le_of_eq ?_)
    have := u0.ne'
    field_simp
  have t4 : |b0 e / (2 * den ^ 2)| ≤ |b0 e| / 2 / u ^ 4 := by
    rw [abs_div, abs_of_pos (mul_pos two_pos (pow_pos d0 2)), div_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos two_pos u4)
      (mul_le_mul_of_nonneg_left d4 two_pos.le)
  have t5 : |-(b0 e * Lam j / (8 * u ^ 2 * den))| ≤ |b0 e| / 4 / u ^ 3 := by
    have p8 : 0 < 8 * u ^ 2 * den := by positivity
    rw [abs_neg, abs_div, abs_mul, abs_of_pos p8]
    have n1 : |b0 e| * |Lam j| ≤ |b0 e| * (2 * u) :=
      mul_le_mul_of_nonneg_left lam (abs_nonneg _)
    have low : 8 * u ^ 4 ≤ 8 * u ^ 2 * den := by
      have e4 : 8 * u ^ 4 = 8 * u ^ 2 * u ^ 2 := by ring
      rw [e4]
      exact mul_le_mul_of_nonneg_left du (by positivity)
    refine (div_le_div₀ (by positivity) n1 (by positivity) low).trans (le_of_eq ?_)
    have := u0.ne'
    field_simp
    ring
  have t6 := ec_diff e u u0
  rw [split]
  refine (tri5 _ _ _ _ _).trans ?_
  have t45 := (abs_add_le (b0 e / (2 * den ^ 2))
    (-(b0 e * Lam j / (8 * u ^ 2 * den)))).trans (add_le_add t4 t5)
  rw [abs_neg ((∑' n, ec e n / (bm (n+1) ^ 2 + u ^ 2)) - (∑' n, ec e n) / u ^ 2)]
  have total : (|b1 e| + |b0 e| / 4) / u ^ 3
        + (|D0c e| / 4 + E2c e + |b1 e| + |b0 e| / 2) / u ^ 4
      = |D0c e| / 4 / u ^ 4 + |b1 e| / u ^ 4 + |b1 e| / u ^ 3
        + (|b0 e| / 2 / u ^ 4 + |b0 e| / 4 / u ^ 3) + E2c e / u ^ 4 := by ring
  rw [total]
  exact add_le_add (add_le_add (add_le_add (add_le_add t1 t2) t3) t45) t6

/-! ## The two pole entries -/

noncomputable def gam2 (e : Bool) : ℝ :=
  (4 * |b0 e| + |b0 e| / 2 + 2 * (|b1 e| + |b0 e| / 4)) / Real.sqrt a

noncomputable def gam3 (e : Bool) : ℝ :=
  2 * (|D0c e| / 4 + E2c e + |b1 e| + |b0 e| / 2) / Real.sqrt a

noncomputable def GamLead (e : Bool) (j : ℕ) : ℝ :=
  (b0 e / Real.sqrt a * (Real.log (v j / (2 * π)) + gammaBracket 0)
    - 2 * Dc e / Real.sqrt a) / v j

lemma sqrt_a_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr a_pos'

lemma Gam_bound (e : Bool) (j : ℕ) (hj : 2049 ≤ j) :
    |Gam e j - GamLead e j| ≤ gam2 e / v j ^ 2 + gam3 e / v j ^ 3 := by
  have hv := v_big hj
  have EB := EsP_bound e j hj
  set u : ℝ := v j with hu
  have u0 : 0 < u := by linarith
  have s0 := sqrt_a_pos
  set s : ℝ := Real.sqrt a with hs
  set den : ℝ := u ^ 2 + 1/4 with hden
  have d0 : 0 < den := by positivity
  have du : u ^ 2 ≤ den := by
    rw [hden]
    linarith
  have cmb : cm e j = 2 * u * b0 e / (s * den) := rfl
  have split : Gam e j - GamLead e j
      = b0 e / s * (gammaBracket u - Real.log (u / (2 * π))) / u
        + -(b0 e / (2 * s) * (gammaBracket u / (u * den)))
        + -(2 * u / s * (EsP e j - Dc e / u ^ 2)) := by
    unfold Gam GamLead Lam
    rw [cmb, ← hu, ← hs, hden]
    have : u ^ 2 + 1/4 ≠ 0 := by positivity
    have := u0.ne'
    have := s0.ne'
    field_simp
    ring
  have t1 : |b0 e / s * (gammaBracket u - Real.log (u / (2 * π))) / u|
      ≤ 4 * |b0 e| / s / u ^ 2 := by
    have h := gamma_log u (by linarith)
    rw [abs_div, abs_mul, abs_div, abs_of_pos s0, abs_of_pos u0]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity))
      u0.le).trans (le_of_eq ?_)
    have := u0.ne'
    have := s0.ne'
    field_simp
  have t2 : |-(b0 e / (2 * s) * (gammaBracket u / (u * den)))| ≤ |b0 e| / 2 / s / u ^ 2 := by
    have h : |gammaBracket u| ≤ u := (G_le u hv).trans (by linarith)
    have q : |gammaBracket u / (u * den)| ≤ 1 / u ^ 2 := by
      rw [abs_div, abs_of_pos (mul_pos u0 d0)]
      refine (div_le_div₀ u0.le h (by positivity)
        (mul_le_mul_of_nonneg_left du u0.le)).trans (le_of_eq ?_)
      have := u0.ne'
      field_simp
    rw [abs_neg, abs_mul, abs_div, abs_of_pos (mul_pos two_pos s0)]
    refine (mul_le_mul_of_nonneg_left q (by positivity)).trans (le_of_eq ?_)
    have := u0.ne'
    have := s0.ne'
    field_simp
  have t3 : |-(2 * u / s * (EsP e j - Dc e / u ^ 2))|
      ≤ 2 * (|b1 e| + |b0 e| / 4) / s / u ^ 2
        + 2 * (|D0c e| / 4 + E2c e + |b1 e| + |b0 e| / 2) / s / u ^ 3 := by
    rw [abs_neg, abs_mul, abs_of_pos (div_pos (mul_pos two_pos u0) s0)]
    refine (mul_le_mul_of_nonneg_left EB
      (div_pos (mul_pos two_pos u0) s0).le).trans (le_of_eq ?_)
    have := u0.ne'
    have := s0.ne'
    field_simp
  rw [split]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2))
    t3).trans (le_of_eq ?_))
  unfold gam2 gam3
  rw [← hs]
  ring

noncomputable def bt (e : Bool) (n : ℕ) : ℝ := P e (Real.log n - a)

noncomputable def pr2 (e : Bool) : ℝ :=
  2 / Real.sqrt a * ∑ n ∈ PrimeNorm.S, W n * |b1 e|

noncomputable def pr3 (e : Bool) : ℝ :=
  2 / Real.sqrt a * ∑ n ∈ PrimeNorm.S, W n * ((|bt e n| + |b0 e|) / 4)

noncomputable def pMPLead (e : Bool) (j : ℕ) : ℝ :=
  2 / Real.sqrt a
    * (∑ n ∈ PrimeNorm.S, W n * (bt e n + b0 e * Real.cos (v j * Real.log n))) / v j

lemma pMP_bound (e : Bool) (j : ℕ) (hj : 2049 ≤ j) :
    |pMP e j - pMPLead e j| ≤ pr2 e / v j ^ 2 + pr3 e / v j ^ 3 := by
  have hv := v_big hj
  set u : ℝ := v j with hu
  have u0 : 0 < u := by linarith
  have s0 := sqrt_a_pos
  set s : ℝ := Real.sqrt a with hs
  set den : ℝ := u ^ 2 + 1/4 with hden
  have d0 : 0 < den := by positivity
  have du : u ^ 2 ≤ den := by
    rw [hden]
    linarith
  have u2 : 0 < u ^ 2 := by positivity
  have each : ∀ n ∈ PrimeNorm.S,
      |W n * (2 * (u * (P e (Real.log n - a) + P e (-a) * Real.cos (u * Real.log n))
            - P' e (-a) * Real.sin (u * Real.log n)) / (s * den))
          - 2 / s * (W n * (bt e n + b0 e * Real.cos (u * Real.log n))) / u|
        ≤ 2 / s * (W n * |b1 e|) / u ^ 2
          + 2 / s * (W n * ((|bt e n| + |b0 e|) / 4)) / u ^ 3 := by
    intro n _
    have w0 := W_nonneg n
    set X : ℝ := bt e n + b0 e * Real.cos (u * Real.log n) with hX
    set Y : ℝ := b1 e * Real.sin (u * Real.log n) with hY
    have e1 : W n * (2 * (u * (P e (Real.log n - a) + P e (-a) * Real.cos (u * Real.log n))
              - P' e (-a) * Real.sin (u * Real.log n)) / (s * den))
            - 2 / s * (W n * X) / u
          = 2 / s * W n * -(X / (4 * u * den) + Y / den) := by
      have m : P e (Real.log n - a) + P e (-a) * Real.cos (u * Real.log n) = X := rfl
      have m2 : P' e (-a) * Real.sin (u * Real.log n) = Y := rfl
      rw [m, m2, hden]
      have : u ^ 2 + 1/4 ≠ 0 := by positivity
      have := u0.ne'
      have := s0.ne'
      field_simp
      ring
    have bX : |X| ≤ |bt e n| + |b0 e| := by
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have bY : |Y| ≤ |b1 e| := by
      rw [hY, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    have q1 : |X / (4 * u * den)| ≤ (|bt e n| + |b0 e|) / 4 / u ^ 3 := by
      have p : 0 < 4 * u * den := by positivity
      have low : 4 * u ^ 3 ≤ 4 * u * den := by
        have e3 : 4 * u ^ 3 = 4 * u * u ^ 2 := by ring
        rw [e3]
        exact mul_le_mul_of_nonneg_left du (by positivity)
      rw [abs_div, abs_of_pos p, div_div]
      exact div_le_div₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) bX (by positivity) low
    have q2 : |Y / den| ≤ |b1 e| / u ^ 2 := by
      rw [abs_div, abs_of_pos d0]
      exact div_le_div₀ (abs_nonneg _) bY u2 du
    have p2 : 0 ≤ 2 / s * W n := mul_nonneg (div_pos two_pos s0).le w0
    rw [e1, abs_mul, abs_neg, abs_of_nonneg p2]
    refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add q1 q2))
      p2).trans (le_of_eq ?_)
    ring
  have lhs : pMP e j - pMPLead e j
      = ∑ n ∈ PrimeNorm.S,
        (W n * (2 * (u * (P e (Real.log n - a) + P e (-a) * Real.cos (u * Real.log n))
            - P' e (-a) * Real.sin (u * Real.log n)) / (s * den))
          - 2 / s * (W n * (bt e n + b0 e * Real.cos (u * Real.log n))) / u) := by
    unfold pMP pMPLead
    rw [sum_sub_distrib, ← hu, ← hs, ← hden, mul_sum, sum_div]
  rw [lhs]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum each).trans (le_of_eq ?_))
  unfold pr2 pr3
  rw [← hs, sum_add_distrib, mul_sum, mul_sum, sum_div, sum_div]

/-! ## The prime phases -/

noncomputable def thS (n : ↥PrimeNorm.S) : ℝ := π * Real.log (n:ℕ) / (2 * a)

lemma sin_pi_ne (x : ℝ) (h0 : 0 < x) (h2 : x < 2) (h1 : x ≠ 1) : Real.sin (π * x) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
  have e : (k:ℝ) = x := by
    have p := Real.pi_ne_zero
    exact mul_right_cancel₀ p (by rw [hk, mul_comm])
  have k0 : (0:ℤ) < k := by exact_mod_cast (by rw [e]; exact h0 : (0:ℝ) < k)
  have k2 : k < 2 := by exact_mod_cast (by rw [e]; exact h2 : (k:ℝ) < 2)
  have : k = 1 := by omega
  rw [this] at e
  exact h1 (by rw [← e]; norm_num)

lemma S_range : ∀ n ∈ PrimeNorm.S,
    693 ≤ PrimeNorm.lo n ∧ PrimeNorm.hi n ≤ 2198 ∧
      (PrimeNorm.hi n < 1100 ∨ 1100 < PrimeNorm.lo n) := by decide

lemma S_pairs : ∀ n ∈ PrimeNorm.S, ∀ m ∈ PrimeNorm.S, n ≠ m →
    PrimeNorm.hi n + PrimeNorm.hi m < 2200 ∨ 2200 < PrimeNorm.lo n + PrimeNorm.lo m := by
  decide

lemma log_S (n : ↥PrimeNorm.S) :
    (PrimeNorm.lo n : ℝ) / 1000 ≤ Real.log (n:ℕ) ∧
      Real.log (n:ℕ) ≤ (PrimeNorm.hi n : ℝ) / 1000 := by
  have h := PrimeNorm.log_bounds n n.2
  constructor
  · rw [div_le_iff₀ (by norm_num)]
    linarith [h.1]
  · rw [le_div_iff₀ (by norm_num)]
    linarith [h.2]

lemma log_range (n : ↥PrimeNorm.S) :
    0 < Real.log (n:ℕ) ∧ Real.log (n:ℕ) < 11/5 ∧ Real.log (n:ℕ) ≠ 11/10 := by
  have h := log_S n
  have r := S_range n n.2
  have l : (693:ℝ) ≤ PrimeNorm.lo n := by exact_mod_cast r.1
  have u : (PrimeNorm.hi n : ℝ) ≤ 2198 := by exact_mod_cast r.2.1
  refine ⟨by linarith [h.1], by linarith [h.2], ?_⟩
  intro e
  rcases r.2.2 with c | c
  · have : (PrimeNorm.hi n : ℝ) < 1100 := by exact_mod_cast c
    linarith [h.2]
  · have : (1100:ℝ) < PrimeNorm.lo n := by exact_mod_cast c
    linarith [h.1]

lemma thS_eq (n : ↥PrimeNorm.S) : thS n = π * (Real.log (n:ℕ) * (5/11)) := by
  unfold thS a
  ring

theorem regular : Regular thS := by
  refine ⟨fun n => ?_, fun n => ?_, fun n m h => ?_, fun n m h => ?_⟩
  · have r := log_range n
    rw [thS_eq]
    refine sin_pi_ne _ (by linarith [r.1]) (by linarith [r.2.1]) fun e => ?_
    linarith [r.2.1]
  · have r := log_range n
    rw [thS_eq, show 2 * (π * (Real.log (n:ℕ) * (5/11)))
        = π * (Real.log (n:ℕ) * (10/11)) by ring]
    refine sin_pi_ne _ (by linarith [r.1]) (by linarith [r.2.1]) fun e => ?_
    exact r.2.2 (by linarith)
  · have rn := log_range n
    have rm := log_range m
    have ne : (n:ℕ) ≠ (m:ℕ) := fun e => h (Subtype.ext e)
    have pos : ∀ k : ↥PrimeNorm.S, (0:ℝ) < (k:ℕ) := fun k => by
      have : 0 < (k:ℕ) := by
        rcases Nat.eq_zero_or_pos (k:ℕ) with z | z
        · have := (log_range k).1
          rw [z] at this
          simp at this
        · exact z
      exact_mod_cast this
    have lne : Real.log (n:ℕ) ≠ Real.log (m:ℕ) := fun e => by
      have := Real.log_injOn_pos (Set.mem_Ioi.mpr (pos n)) (Set.mem_Ioi.mpr (pos m)) e
      exact ne (by exact_mod_cast this)
    rw [thS_eq, thS_eq, ← mul_sub]
    intro z
    have lt : |π * (Real.log (n:ℕ) * (5/11) - Real.log (m:ℕ) * (5/11))| < π := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      refine mul_lt_of_lt_one_right Real.pi_pos (abs_lt.mpr ⟨?_, ?_⟩)
      · linarith [rn.1, rm.2.1]
      · linarith [rm.1, rn.2.1]
    have b := abs_lt.mp lt
    have z' := (Real.sin_eq_zero_iff_of_lt_of_lt b.1 b.2).mp z
    refine lne ?_
    have p := Real.pi_ne_zero
    have := (mul_eq_zero.mp z').resolve_left p
    linarith
  · have rn := log_range n
    have rm := log_range m
    have ne : (n:ℕ) ≠ (m:ℕ) := fun e => h (Subtype.ext e)
    rw [thS_eq, thS_eq, ← mul_add]
    refine sin_pi_ne _ (by linarith [rn.1, rm.1]) (by linarith [rn.2.1, rm.2.1]) fun e => ?_
    have hn := log_S n
    have hm := log_S m
    rcases S_pairs n n.2 m m.2 ne with c | c
    · have : (PrimeNorm.hi n : ℝ) + PrimeNorm.hi m < 2200 := by exact_mod_cast c
      linarith [hn.2, hm.2]
    · have : (2200:ℝ) < PrimeNorm.lo n + PrimeNorm.lo m := by exact_mod_cast c
      linarith [hn.1, hm.1]

/-! ## The pole terms of a field -/

variable (F : Frame) (x y : Gen F → ℝ) (mu : ℝ)

/-- The records' `J0`. -/
noncomputable def J0 : ℝ := 2047 + off F

noncomputable def xp : ℝ := x (Sum.inr ())

noncomputable def Tp : ℝ := x (Sum.inr ()) + y (Sum.inr ())

noncomputable def Bco : ℝ := xp F x * b0 F.even / Real.sqrt a

noncomputable def Aco : ℝ :=
  H0 F x y mu + Bco F x * (gammaBracket 0 + Real.log (J0 F / (4 * a)))
    - 2 * xp F x * Dc F.even / Real.sqrt a
    - 2 * Tp F x y / Real.sqrt a * ∑ n ∈ PrimeNorm.S, W n * bt F.even n

noncomputable def Cco (n : ↥PrimeNorm.S) : ℝ :=
  -(2 * Tp F x y / Real.sqrt a * b0 F.even * W (n:ℕ))

noncomputable def lead (j : ℕ) : ℝ :=
  (H0 F x y mu) / v j + xp F x * GamLead F.even j - Tp F x y * pMPLead F.even j

noncomputable def p2 : ℝ := |xp F x| * gam2 F.even + |Tp F x y| * pr2 F.even

noncomputable def p3 : ℝ :=
  |xp F x| * gam3 F.even + |Tp F x y| * pr3 F.even + |H0 F x y mu| / 4

/-- The bound for the square sum of the pole terms. -/
noncomputable def Pn : ℝ :=
  Real.sqrt (Qlead (J0 F) thS (Aco F x y mu) (Bco F x) (Cco F x y)) / (π / (2 * a))
    + p2 F x y * Nf 2 + p3 F x y mu * Nf 3

lemma J0_pos : 0 < J0 F := by
  unfold J0
  positivity

lemma jn_cast (n : ℕ) : ((jn F n : ℕ) : ℝ) = xs (J0 F) n := by
  unfold jn xs J0
  push_cast
  ring

lemma lead_eq (n : ℕ) :
    lead F x y mu (jn F n)
      = (Aco F x y mu + Bco F x * Real.log (xs (J0 F) n / J0 F)
          + ∑ i, Cco F x y i * Real.cos (xs (J0 F) n * thS i))
          / xs (J0 F) n / (π / (2 * a)) := by
  have X := jn_cast F n
  have J := J0_pos F
  have x0 : 0 < xs (J0 F) n := lt_of_lt_of_le J (xs_ge _ _)
  have a0 : (0:ℝ) < a := a_pos'
  have pp := Real.pi_pos
  have vj : v (jn F n) = π / (2 * a) * xs (J0 F) n := by
    unfold v
    rw [X]
    ring
  have lg : Real.log (v (jn F n) / (2 * π))
      = Real.log (xs (J0 F) n / J0 F) + Real.log (J0 F / (4 * a)) := by
    have e : v (jn F n) / (2 * π) = (xs (J0 F) n / J0 F) * (J0 F / (4 * a)) := by
      rw [vj]
      have := J.ne'
      have := pp.ne'
      have := a0.ne'
      field_simp
      ring
    rw [e, Real.log_mul (div_pos x0 J).ne' (div_pos J (by positivity)).ne']
  have cs : ∀ m : ℕ, Real.cos (v (jn F n) * Real.log m)
      = Real.cos (xs (J0 F) n * (π * Real.log m / (2 * a))) := by
    intro m
    rw [vj]
    congr 1
    ring
  have osc : ∑ i, Cco F x y i * Real.cos (xs (J0 F) n * thS i)
      = -(2 * Tp F x y / Real.sqrt a * b0 F.even
          * ∑ m ∈ PrimeNorm.S, W m * Real.cos (v (jn F n) * Real.log m)) := by
    rw [mul_sum, ← sum_neg_distrib,
      ← sum_coe_sort PrimeNorm.S (fun m => -(2 * Tp F x y / Real.sqrt a * b0 F.even
        * (W m * Real.cos (v (jn F n) * Real.log m))))]
    refine sum_congr rfl fun i _ => ?_
    rw [cs]
    unfold Cco thS
    ring
  have prime : ∑ m ∈ PrimeNorm.S, W m * (bt F.even m + b0 F.even
        * Real.cos (v (jn F n) * Real.log m))
      = (∑ m ∈ PrimeNorm.S, W m * bt F.even m)
        + b0 F.even * ∑ m ∈ PrimeNorm.S, W m * Real.cos (v (jn F n) * Real.log m) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun m _ => by ring
  unfold lead GamLead pMPLead
  rw [prime, lg, osc, vj]
  unfold Aco Bco
  have s0 := sqrt_a_pos
  have := s0.ne'
  have := x0.ne'
  have := pp.ne'
  have := a0.ne'
  field_simp
  ring

lemma rem_bound (j : ℕ) (hj : 2049 ≤ j) :
    |polePart F x y mu j - lead F x y mu j|
      ≤ p2 F x y / v j ^ 2 + p3 F x y mu / v j ^ 3 := by
  have hv := v_big hj
  have u0 : 0 < v j := by linarith
  have den : 0 < v j ^ 2 + 1/4 := by positivity
  have split : polePart F x y mu j - lead F x y mu j
      = -(H0 F x y mu / (4 * v j * (v j ^ 2 + 1/4)))
        + xp F x * (Gam F.even j - GamLead F.even j)
        + -(Tp F x y * (pMP F.even j - pMPLead F.even j)) := by
    unfold polePart lead xp Tp
    have := den.ne'
    have := u0.ne'
    field_simp
    ring
  have t1 : |-(H0 F x y mu / (4 * v j * (v j ^ 2 + 1/4)))|
      ≤ |H0 F x y mu| / 4 / v j ^ 3 := by
    have p : 0 < 4 * v j * (v j ^ 2 + 1/4) := by positivity
    have low : 4 * v j ^ 3 ≤ 4 * v j * (v j ^ 2 + 1/4) := by
      have e : 4 * v j * (v j ^ 2 + 1/4) = 4 * v j ^ 3 + v j := by ring
      linarith
    rw [abs_neg, abs_div, abs_of_pos p, div_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) low
  have t2 : |xp F x * (Gam F.even j - GamLead F.even j)|
      ≤ |xp F x| * (gam2 F.even / v j ^ 2 + gam3 F.even / v j ^ 3) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (Gam_bound _ j hj) (abs_nonneg _)
  have t3 : |-(Tp F x y * (pMP F.even j - pMPLead F.even j))|
      ≤ |Tp F x y| * (pr2 F.even / v j ^ 2 + pr3 F.even / v j ^ 3) := by
    rw [abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_left (pMP_bound _ j hj) (abs_nonneg _)
  rw [split]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2))
    t3).trans (le_of_eq ?_))
  unfold p2 p3
  ring

lemma E2_nonneg (e : Bool) : 0 ≤ E2c e :=
  tsum_nonneg fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)

lemma p2_nonneg : 0 ≤ p2 F x y := by
  have s0 := sqrt_a_pos
  unfold p2 gam2 pr2
  refine add_nonneg (mul_nonneg (abs_nonneg _) (div_nonneg (by positivity) s0.le))
    (mul_nonneg (abs_nonneg _) (mul_nonneg (div_nonneg (by norm_num) s0.le)
      (sum_nonneg fun n _ => mul_nonneg (W_nonneg n) (abs_nonneg _))))

lemma p3_nonneg : 0 ≤ p3 F x y mu := by
  have s0 := sqrt_a_pos
  have E := E2_nonneg F.even
  unfold p3 gam3 pr3
  refine add_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) (div_nonneg (by positivity) s0.le))
    (mul_nonneg (abs_nonneg _) (mul_nonneg (div_nonneg (by norm_num) s0.le)
      (sum_nonneg fun n _ => mul_nonneg (W_nonneg n) (by positivity))))) (by positivity)

lemma Pn_nonneg : 0 ≤ Pn F x y mu := by
  have a0 : (0:ℝ) < a := a_pos'
  unfold Pn
  exact add_nonneg (add_nonneg (div_nonneg (Real.sqrt_nonneg _)
    (div_nonneg Real.pi_pos.le (by positivity)))
    (mul_nonneg (p2_nonneg F x y) (Real.sqrt_nonneg _)))
    (mul_nonneg (p3_nonneg F x y mu) (Real.sqrt_nonneg _))

theorem pole_norm (N : ℕ) :
    ∑ n ∈ range N, polePart F x y mu (jn F n) ^ 2 ≤ Pn F x y mu ^ 2 := by
  have a0 : (0:ℝ) < a := a_pos'
  have k0 : 0 < π / (2 * a) := div_pos Real.pi_pos (by positivity)
  set Q : ℝ := Qlead (J0 F) thS (Aco F x y mu) (Bco F x) (Cco F x y) with hQ
  have lb : ∀ M, ∑ n ∈ range M, ((Aco F x y mu
        + Bco F x * Real.log (xs (J0 F) n / J0 F)
        + ∑ i, Cco F x y i * Real.cos (xs (J0 F) n * thS i)) / xs (J0 F) n) ^ 2 ≤ Q :=
    fun M => lead_bound (J0 F) (J0_pos F) thS regular _ _ _ M
  have Q0 : 0 ≤ Q := by
    have h := lb 0
    simpa using h
  have v0 : ∀ n, 0 < v (jn F n) := fun n => by
    have := v_big (jn_ge F n)
    linarith
  have leadsum : ∑ n ∈ range N, |lead F x y mu (jn F n)| ^ 2
      ≤ (Real.sqrt Q / (π / (2 * a))) ^ 2 := by
    rw [div_pow, Real.sq_sqrt Q0]
    have e : ∀ n, |lead F x y mu (jn F n)| ^ 2
        = ((Aco F x y mu + Bco F x * Real.log (xs (J0 F) n / J0 F)
          + ∑ i, Cco F x y i * Real.cos (xs (J0 F) n * thS i)) / xs (J0 F) n) ^ 2
            / (π / (2 * a)) ^ 2 := by
      intro n
      rw [sq_abs, lead_eq, div_pow]
    rw [sum_congr rfl fun n _ => e n, ← sum_div]
    exact div_le_div_of_nonneg_right (lb N) (sq_nonneg _)
  have powsum : ∀ (c : ℝ) (s : ℕ), 1 ≤ s →
      ∑ n ∈ range N, (c / v (jn F n) ^ s) ^ 2 ≤ (c * Nf s) ^ 2 := by
    intro c s hs
    have e : ∀ n, (c / v (jn F n) ^ s) ^ 2 = c ^ 2 * (1 / v (jn F n) ^ s) ^ 2 := by
      intro n
      rw [← mul_pow, mul_one_div]
    rw [sum_congr rfl fun n _ => e n, ← mul_sum, mul_pow]
    exact mul_le_mul_of_nonneg_left (sum_v s (off F) N hs) (sq_nonneg _)
  have h := mink (σ := Fin 3) N (fun n => polePart F x y mu (jn F n))
    (fun i n => ![|lead F x y mu (jn F n)|, p2 F x y / v (jn F n) ^ 2,
      p3 F x y mu / v (jn F n) ^ 3] i)
    ![Real.sqrt Q / (π / (2 * a)), p2 F x y * Nf 2, p3 F x y mu * Nf 3]
    (fun n => by
      rw [Fin.sum_univ_three]
      show _ ≤ |lead F x y mu (jn F n)| + p2 F x y / v (jn F n) ^ 2
        + p3 F x y mu / v (jn F n) ^ 3
      have r := rem_bound F x y mu (jn F n) (jn_ge F n)
      have t := abs_add_le (polePart F x y mu (jn F n) - lead F x y mu (jn F n))
        (lead F x y mu (jn F n))
      rw [sub_add_cancel] at t
      linarith)
    (fun i => by
      fin_cases i
      · exact div_nonneg (Real.sqrt_nonneg _) k0.le
      · exact mul_nonneg (p2_nonneg F x y) (Real.sqrt_nonneg _)
      · exact mul_nonneg (p3_nonneg F x y mu) (Real.sqrt_nonneg _))
    (fun i => by
      fin_cases i
      · exact leadsum
      · exact powsum (p2 F x y) 2 (by norm_num)
      · exact powsum (p3 F x y mu) 3 (by norm_num))
  refine h.trans (le_of_eq ?_)
  rw [Fin.sum_univ_three]
  rfl

/-! ## The two tail fields -/

theorem high_tail_final (hF : ∀ k, freq F k ≤ 850) (q : Fin F.N → ℝ) (d : Fin F.n → ℝ)
    (mu : ℝ) (p : ℕ) :
    ∑' j, ec' F q d mu (j + 2049) ^ 2
      ≤ (seriesNorm F (xf F d) (yq F q) p + Pn F (xf F d) (yq F q) mu) ^ 2 :=
  high_tail_of F hF q d mu p _ (Pn_nonneg F _ _ _) (pole_norm F _ _ _)

theorem cross_tail_final (hF : ∀ k, freq F k ≤ 850) (Q : Matrix (Fin F.N) (Fin F.n) ℝ)
    (lam z : Fin F.n → ℝ) (p : ℕ) :
    ∑' j, (∑ i, Zc F Q lam (j + 2049) i * z i) ^ 2
      ≤ (seriesNorm F (xV F z) (-(yq F (Q.mulVec z))) p
          + Pn F (xV F z) (-(yq F (Q.mulVec z))) (∑ i, lam i * z i)) ^ 2 :=
  cross_tail_of F hF Q lam z p _ (Pn_nonneg F _ _ _) (pole_norm F _ _ _)

end CRALP.FarPole

#print axioms CRALP.FarPole.gamma_log
#print axioms CRALP.FarPole.Gam_bound
#print axioms CRALP.FarPole.pMP_bound
#print axioms CRALP.FarPole.regular
#print axioms CRALP.FarPole.pole_norm
#print axioms CRALP.FarPole.high_tail_final
#print axioms CRALP.FarPole.cross_tail_final
