import DigammaBound

/-! The series identities behind the coefficient formulas of CR-ALP-046 / 122G: the resolvent sums
R and R2 through digamma and its derivative, the Gamma symbol series, the constants S1, S2, S4, and
the tail of the exponentially weighted sums after 256 terms. Nothing here depends on the shift or on
the number of frequencies used by any program. -/
namespace CRALP.Coefficients
open Filter Set Finset CRALP.Digamma
open scoped Real Topology BigOperators

/-! ### Limits along integer shifts -/

theorem log_shift (a : ℂ) :
    Tendsto (fun N : ℕ => Complex.log (a + (N:ℂ)) - ((Real.log N : ℝ) : ℂ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => 1 + a * ((N:ℂ))⁻¹) atTop (𝓝 1) := by
    have h := ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).const_mul a).const_add 1
    rwa [mul_zero, add_zero] at h
  have h2 : Tendsto (fun N : ℕ => Complex.log (1 + a * ((N:ℂ))⁻¹)) atTop (𝓝 0) := by
    have hc := (continuousAt_clog (x := (1:ℂ)) Complex.one_mem_slitPlane).tendsto
    rw [Complex.log_one] at hc
    exact hc.comp h1
  refine h2.congr' ?_
  have h3 : ∀ᶠ N : ℕ in atTop, 1 + a * ((N:ℂ))⁻¹ ≠ 0 := h1.eventually_ne one_ne_zero
  filter_upwards [h3, eventually_gt_atTop 0] with N hN h0
  have hr : (0:ℝ) < (N:ℝ) := by exact_mod_cast h0
  have hc : (N:ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have e : a + (N:ℂ) = (((N:ℝ)) : ℂ) * (1 + a * ((N:ℂ))⁻¹) := by
    rw [Complex.ofReal_natCast]
    field_simp
    ring
  rw [e, Complex.log_ofReal_mul hr hN]
  ring

theorem shift_re {a : ℂ} : Tendsto (fun N : ℕ => (a + (N:ℂ)).re) atTop atTop := by
  have e : (fun N : ℕ => (a + (N:ℂ)).re) = fun N : ℕ => a.re + (N:ℝ) := by
    funext N
    rw [Complex.add_re, Complex.natCast_re]
  rw [e]
  exact tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop

theorem inv_re_shift (a : ℂ) :
    Tendsto (fun N : ℕ => ((a + (N:ℂ)).re)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp shift_re

theorem inv_shift (a : ℂ) : Tendsto (fun N : ℕ => (a + (N:ℂ))⁻¹) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (inv_re_shift a)
  filter_upwards [(shift_re (a := a)).eventually_ge_atTop 1] with N hN
  rw [norm_inv]
  exact inv_anti₀ (lt_of_lt_of_le zero_lt_one hN) (Complex.re_le_norm _)

theorem eventually_U (a : ℂ) : ∀ᶠ N : ℕ in atTop, a + (N:ℂ) ∈ U := by
  filter_upwards [(shift_re (a := a)).eventually_gt_atTop 1] with N hN
  exact hN

theorem psi_shift (a : ℂ) :
    Tendsto (fun N : ℕ => Complex.digamma (a + (N:ℂ)) - ((Real.log N : ℝ) : ℂ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => Complex.digamma (a + (N:ℂ)) - E 1 (a + (N:ℂ)))
      atTop (𝓝 0) := by
    have hb : Tendsto (fun N : ℕ => Bm (2*(0+1)) / (((2*0+1 : ℕ) : ℝ)+1)
        * (((a + (N:ℂ)).re)⁻¹)^(2*0+1+1)) atTop (𝓝 0) := by
      have h := ((inv_re_shift a).pow (2*0+1+1)).const_mul
        (Bm (2*(0+1)) / (((2*0+1 : ℕ) : ℝ)+1))
      have e : Bm (2*(0+1)) / (((2*0+1 : ℕ) : ℝ)+1) * (0:ℝ)^(2*0+1+1) = 0 := by norm_num
      rwa [e] at h
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_U a] with N hN
    exact digamma_bound 0 hN
  have h2 : Tendsto (fun N : ℕ => (1/2 : ℂ) * (a + (N:ℂ))⁻¹
      + β 0 * ((a + (N:ℂ))⁻¹)^(2*(0+1))) atTop (𝓝 0) := by
    have h := ((inv_shift a).const_mul (1/2 : ℂ)).add
      (((inv_shift a).pow (2*(0+1))).const_mul (β 0))
    rwa [zero_pow (by omega : 2*(0+1) ≠ 0), mul_zero, mul_zero, add_zero] at h
  have h := (h1.add (log_shift a)).sub h2
  rw [add_zero, sub_zero] at h
  refine h.congr (fun N => ?_)
  unfold E
  rw [Finset.sum_range_one]
  ring

theorem psi'_shift (a : ℂ) :
    Tendsto (fun N : ℕ => deriv Complex.digamma (a + (N:ℂ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => deriv Complex.digamma (a + (N:ℂ)) - E' 1 (a + (N:ℂ)))
      atTop (𝓝 0) := by
    have hb : Tendsto (fun N : ℕ => Bm (2*(0+1)) * (((a + (N:ℂ)).re)⁻¹)^(2*(0+1)+1))
        atTop (𝓝 0) := by
      have h := ((inv_re_shift a).pow (2*(0+1)+1)).const_mul (Bm (2*(0+1)))
      rwa [zero_pow (by omega : 2*(0+1)+1 ≠ 0), mul_zero] at h
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_U a] with N hN
    exact trigamma_bound 0 hN
  have h2 : Tendsto (fun N : ℕ => E' 1 (a + (N:ℂ))) atTop (𝓝 0) := by
    have h := ((inv_shift a).add (((inv_shift a).pow 2).const_mul (1/2 : ℂ))).add
      (((inv_shift a).pow (2*(0+1)+1)).const_mul ((bernoulli (2*(0+1)) : ℚ) : ℂ))
    rw [zero_pow (by omega : 2 ≠ 0), zero_pow (by omega : 2*(0+1)+1 ≠ 0), mul_zero, mul_zero,
      add_zero, add_zero] at h
    refine h.congr (fun N => ?_)
    unfold E'
    rw [Finset.sum_range_one]
  have h := h1.add h2
  rw [add_zero] at h
  exact h.congr (fun N => by ring)

theorem partial_diff {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    Tendsto (fun N : ℕ => ∑ n ∈ range N, ((b + (n:ℂ))⁻¹ - (a + (n:ℂ))⁻¹)) atTop
      (𝓝 (Complex.digamma a - Complex.digamma b)) := by
  have h := ((psi_shift b).sub (psi_shift a)).const_add
    (Complex.digamma a - Complex.digamma b)
  rw [sub_zero, add_zero] at h
  refine h.congr (fun N => ?_)
  rw [Finset.sum_sub_distrib, Complex.digamma_apply_add_nat (notPole ha) N,
    Complex.digamma_apply_add_nat (notPole hb) N]
  ring

theorem deriv_shift {z : ℂ} (hz : 0 < z.re) (N : ℕ) (hN : z + (N:ℂ) ∈ U) :
    deriv Complex.digamma z = deriv Complex.digamma (z + (N:ℂ))
      + ∑ m ∈ range N, ((z + (m:ℂ))⁻¹)^2 := by
  have hV : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : Complex.digamma =ᶠ[𝓝 z] fun w =>
      Complex.digamma (w + (N:ℂ)) - ∑ m ∈ range N, (w + (m:ℂ))⁻¹ := by
    filter_upwards [hV.mem_nhds hz] with w hw
    rw [Complex.digamma_apply_add_nat (notPole hw) N]
    ring
  have hd1 : HasDerivAt (fun w => Complex.digamma (w + (N:ℂ)))
      (deriv Complex.digamma (z + (N:ℂ))) z :=
    (digamma_diff.differentiableAt (U_open.mem_nhds hN)).hasDerivAt.comp_add_const z _
  have hd2 : HasDerivAt (fun w => ∑ m ∈ range N, (w + (m:ℂ))⁻¹)
      (∑ m ∈ range N, -(((z + (m:ℂ))⁻¹)^2)) z := by
    refine HasDerivAt.fun_sum (fun m _ => ?_)
    have hne : z + (m:ℂ) ≠ 0 := fun h => notPole hz m (by linear_combination h)
    have h := ((hasDerivAt_id z).add_const (m:ℂ)).inv hne
    refine h.congr_deriv ?_
    simp only [id_eq]
    rw [inv_pow]
    ring
  have h := (hd1.sub hd2).deriv
  rw [hev.deriv_eq]
  refine h.trans ?_
  rw [Finset.sum_neg_distrib, sub_neg_eq_add]

theorem partial_sq {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun N : ℕ => ∑ n ∈ range N, ((z + (n:ℂ))⁻¹)^2) atTop
      (𝓝 (deriv Complex.digamma z)) := by
  have h := (psi'_shift z).const_sub (deriv Complex.digamma z)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_U z] with N hN
  rw [deriv_shift hz N hN]
  ring

theorem hasSum_of_partial {f : ℕ → ℝ} {L : ℝ} (hs : Summable f)
    (h : Tendsto (fun N => ∑ n ∈ range N, f n) atTop (𝓝 L)) : HasSum f L := by
  have e := tendsto_nhds_unique hs.hasSum.tendsto_sum_nat h
  rw [← e]
  exact hs.hasSum

/-! ### The frequencies beta_m = 2m + 1/2 -/

noncomputable def bm (m : ℕ) : ℝ := 2*(m:ℝ)+1/2

theorem bm_ge (m : ℕ) : 1/2 ≤ bm m := by
  have : (0:ℝ) ≤ m := Nat.cast_nonneg m
  unfold bm
  linarith

theorem bm_pos (m : ℕ) : 0 < bm m := lt_of_lt_of_le (by norm_num) (bm_ge m)

theorem summable_bm : Summable (fun m : ℕ => 1/(bm m)^2) := by
  have h : Summable (fun n : ℕ => 1 / (n:ℝ)^2) :=
    Real.summable_one_div_nat_pow.2 (by norm_num)
  have h' := ((summable_nat_add_iff 1).2 h).mul_left (4:ℝ)
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) h'
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hb := bm_pos m
  have h1 : ((m+1 : ℕ) : ℝ)/2 ≤ bm m := by
    unfold bm
    push_cast
    linarith
  have h2 : (((m+1 : ℕ) : ℝ)/2)^2 ≤ (bm m)^2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 := one_div_le_one_div_of_le (by positivity) h2
  refine h3.trans (le_of_eq ?_)
  have : ((m+1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- 1/4 + i v/2. -/
noncomputable def zv (v : ℝ) : ℂ := (((1/4 : ℝ)) : ℂ) + (((v/2 : ℝ)) : ℂ) * Complex.I
noncomputable def x0 : ℂ := (((1/4 : ℝ)) : ℂ)

theorem zv_pos (v : ℝ) : 0 < (zv v).re := by
  simp [zv]

theorem x0_pos : 0 < x0.re := by
  unfold x0
  rw [Complex.ofReal_re]
  norm_num

theorem zv_add (v : ℝ) (n : ℕ) :
    zv v + (n:ℂ) = (((bm n/2 : ℝ)) : ℂ) + (((v/2 : ℝ)) : ℂ) * Complex.I := by
  unfold zv bm
  push_cast
  ring

theorem x0_add (n : ℕ) : x0 + (n:ℂ) = (((bm n/2 : ℝ)) : ℂ) := by
  unfold x0 bm
  push_cast
  ring

theorem den_pos (v : ℝ) (n : ℕ) : 0 < (bm n)^2+v^2 :=
  add_pos_of_pos_of_nonneg (pow_pos (bm_pos n) 2) (sq_nonneg v)

theorem inv_re (v : ℝ) (n : ℕ) : ((zv v + (n:ℂ))⁻¹).re = 2*bm n/((bm n)^2+v^2) := by
  have h := (den_pos v n).ne'
  rw [zv_add, Complex.inv_re, Complex.normSq_add_mul_I]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have h' : (bm n/2)^2+(v/2)^2 ≠ 0 := by
    intro h0
    apply h
    linear_combination 4*h0
  rw [div_eq_div_iff h' h]
  ring

theorem inv_im (v : ℝ) (n : ℕ) : ((zv v + (n:ℂ))⁻¹).im = -(2*v/((bm n)^2+v^2)) := by
  have h := (den_pos v n).ne'
  rw [zv_add, Complex.inv_im, Complex.normSq_add_mul_I]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
  have h' : (bm n/2)^2+(v/2)^2 ≠ 0 := by
    intro h0
    apply h
    linear_combination 4*h0
  rw [← neg_div (bm n^2+v^2) (2*v), div_eq_div_iff h' h]
  ring

theorem inv_x0 (n : ℕ) : (x0 + (n:ℂ))⁻¹ = (((2/bm n : ℝ)) : ℂ) := by
  rw [x0_add, ← Complex.ofReal_inv, inv_div]

theorem psi_x0_im : (Complex.digamma x0).im = 0 := by
  unfold x0
  rw [digamma_real _ (by norm_num), Complex.ofReal_im]

/-! ### Imaginary part: the resolvent sum R -/

theorem summable_res (v : ℝ) : Summable (fun m => 1/((bm m)^2+v^2)) := by
  refine Summable.of_nonneg_of_le (fun m => (div_pos one_pos (den_pos v m)).le)
    (fun m => ?_) summable_bm
  exact one_div_le_one_div_of_le (pow_pos (bm_pos m) 2) (le_add_of_nonneg_right (sq_nonneg v))

theorem im_series (v : ℝ) :
    HasSum (fun m => 2*v/((bm m)^2+v^2)) (Complex.digamma (zv v)).im := by
  have hs : Summable (fun m => 2*v/((bm m)^2+v^2)) := by
    have h := (summable_res v).mul_left (2*v)
    exact h.congr (fun m => by ring)
  refine hasSum_of_partial hs ?_
  have h := (Complex.continuous_im.tendsto _).comp (partial_diff (zv_pos v) x0_pos)
  rw [Complex.sub_im, psi_x0_im, sub_zero] at h
  refine h.congr (fun N => ?_)
  rw [Function.comp_apply, Complex.im_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [Complex.sub_im, inv_x0, Complex.ofReal_im, inv_im, zero_sub, neg_neg]

theorem R_eq (v : ℝ) (hv : v ≠ 0) :
    HasSum (fun m => 1/((bm m)^2+v^2)) ((Complex.digamma (zv v)).im/(2*v)) := by
  have h := (im_series v).div_const (2*v)
  have h2 : (2*v) ≠ 0 := mul_ne_zero two_ne_zero hv
  have e : (fun m => 2*v/((bm m)^2+v^2)/(2*v)) = fun m => 1/((bm m)^2+v^2) := by
    funext m
    rw [div_right_comm, div_self h2]
  rwa [e] at h

/-! ### Real part: the Gamma symbol -/

theorem symbol_series (v : ℝ) :
    HasSum (fun m => 2*v^2/(bm m*((bm m)^2+v^2)))
      ((Complex.digamma (zv v)).re - (Complex.digamma x0).re) := by
  have hs : Summable (fun m => 2*v^2/(bm m*((bm m)^2+v^2))) := by
    have h := summable_bm.mul_left (4*v^2)
    refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) h
    · exact div_nonneg (by positivity) (mul_pos (bm_pos m) (den_pos v m)).le
    · have hb := bm_pos m
      have h1 : bm m*((bm m)^2+v^2) ≥ (1/2)*(bm m)^2 :=
        mul_le_mul (bm_ge m) (le_add_of_nonneg_right (sq_nonneg v)) (sq_nonneg _) hb.le
      have h2 : 0 < (1/2)*(bm m)^2 := mul_pos (by norm_num) (pow_pos hb 2)
      refine (div_le_div_of_nonneg_left (by positivity) h2 h1).trans (le_of_eq ?_)
      have := hb.ne'
      field_simp
      ring
  refine hasSum_of_partial hs ?_
  have h := (Complex.continuous_re.tendsto _).comp (partial_diff (zv_pos v) x0_pos)
  rw [Complex.sub_re] at h
  refine h.congr (fun N => ?_)
  rw [Function.comp_apply, Complex.re_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  have hb := (bm_pos n).ne'
  have hd := (den_pos v n).ne'
  rw [Complex.sub_re, inv_x0, Complex.ofReal_re, inv_re]
  field_simp
  ring

/-! ### The derivative: the squared resolvent sum R2 -/

theorem inv_sq_re (v : ℝ) (n : ℕ) :
    (((zv v + (n:ℂ))⁻¹)^2).re = 4*((bm n)^2-v^2)/((bm n)^2+v^2)^2 := by
  have hd := (den_pos v n).ne'
  rw [sq, Complex.mul_re, inv_re, inv_im]
  field_simp
  ring

theorem trigamma_series (v : ℝ) :
    HasSum (fun m => 4*((bm m)^2-v^2)/((bm m)^2+v^2)^2)
      (deriv Complex.digamma (zv v)).re := by
  have hs : Summable (fun m => 4*((bm m)^2-v^2)/((bm m)^2+v^2)^2) := by
    refine Summable.of_norm_bounded (summable_bm.mul_left 4) (fun m => ?_)
    have hd := den_pos v m
    have hb := pow_pos (bm_pos m) 2
    have h1 : |(bm m)^2-v^2| ≤ (bm m)^2+v^2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg v, hb]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4),
      abs_of_pos (pow_pos hd 2)]
    calc 4*|(bm m)^2-v^2|/((bm m)^2+v^2)^2
        ≤ 4*((bm m)^2+v^2)/((bm m)^2+v^2)^2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num))
            (sq_nonneg _)
      _ = 4/((bm m)^2+v^2) := by
          have := hd.ne'
          field_simp
      _ ≤ 4/(bm m)^2 :=
          div_le_div_of_nonneg_left (by norm_num) hb (le_add_of_nonneg_right (sq_nonneg v))
      _ = 4*(1/(bm m)^2) := by ring
  refine hasSum_of_partial hs ?_
  have h := (Complex.continuous_re.tendsto _).comp (partial_sq (zv_pos v))
  refine h.congr (fun N => ?_)
  rw [Function.comp_apply, Complex.re_sum]
  exact Finset.sum_congr rfl (fun n _ => inv_sq_re v n)

theorem R2_eq (v : ℝ) (hv : v ≠ 0) :
    HasSum (fun m => 1/((bm m)^2+v^2)^2)
      ((Complex.digamma (zv v)).im/(4*v^3) - (deriv Complex.digamma (zv v)).re/(8*v^2)) := by
  have h := (((R_eq v hv).mul_left 4).sub (trigamma_series v)).div_const (8*v^2)
  have e : (fun m => (4*(1/((bm m)^2+v^2)) - 4*((bm m)^2-v^2)/((bm m)^2+v^2)^2)/(8*v^2))
      = fun m => 1/((bm m)^2+v^2)^2 := by
    funext m
    have hd := (den_pos v m).ne'
    field_simp
    ring
  have e' : (4*((Complex.digamma (zv v)).im/(2*v)) - (deriv Complex.digamma (zv v)).re)/(8*v^2)
      = (Complex.digamma (zv v)).im/(4*v^3) - (deriv Complex.digamma (zv v)).re/(8*v^2) := by
    field_simp
    ring
  rw [e, e'] at h
  exact h

/-! ### The constants S1, S2, S4 (sums over m >= 1) -/

noncomputable def psiR (x : ℝ) : ℝ := (Complex.digamma (x:ℂ)).re

theorem partial_real {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun N : ℕ => ∑ n ∈ range N, (1/(b+(n:ℝ)) - 1/(a+(n:ℝ)))) atTop
      (𝓝 (psiR a - psiR b)) := by
  have h := (Complex.continuous_re.tendsto _).comp (partial_diff (a := (a:ℂ)) (b := (b:ℂ))
    (by rwa [Complex.ofReal_re]) (by rwa [Complex.ofReal_re]))
  rw [Complex.sub_re] at h
  refine h.congr (fun N => ?_)
  rw [Function.comp_apply, Complex.re_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  have e : ∀ x : ℝ, (((x:ℂ) + (n:ℂ))⁻¹).re = 1/(x+(n:ℝ)) := by
    intro x
    rw [show (x:ℂ) + (n:ℂ) = (((x+(n:ℝ) : ℝ)) : ℂ) by push_cast; rfl, ← Complex.ofReal_inv,
      Complex.ofReal_re, one_div]
  rw [Complex.sub_re, e, e]

noncomputable def f1 (n : ℕ) : ℝ := 1/((bm (n+1))^2-1/4)

theorem f1_eq (n : ℕ) : f1 n = 1/((2*(n:ℝ)+2)*(2*(n:ℝ)+3)) := by
  unfold f1 bm
  push_cast
  ring_nf

theorem f1_summable : Summable f1 := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) summable_bm
  · rw [f1_eq]
    positivity
  · have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    rw [f1_eq]
    refine one_div_le_one_div_of_le (pow_pos (bm_pos n) 2) ?_
    unfold bm
    nlinarith

theorem S1_eq : HasSum f1 (1 - Real.log 2) := by
  have h : HasSum f1 ((psiR (3/2) - psiR 1)/2) := by
    refine hasSum_of_partial f1_summable ?_
    have h := (partial_real (a := 3/2) (b := 1) (by norm_num) (by norm_num)).div_const 2
    refine h.congr (fun N => ?_)
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : (1:ℝ)+n ≠ 0 := by positivity
    have h2 : (3/2:ℝ)+n ≠ 0 := by positivity
    have h3 : 2*(n:ℝ)+2 ≠ 0 := by positivity
    have h4 : 2*(n:ℝ)+3 ≠ 0 := by positivity
    rw [f1_eq]
    field_simp
    ring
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
  have e : (psiR (3/2) - psiR 1)/2 = 1 - Real.log 2 := by
    unfold psiR
    rw [h32, h1, Complex.ofReal_re, Complex.ofReal_re]
    ring
  rwa [e] at h

noncomputable def f2 (n : ℕ) : ℝ := 1/(bm (n+1)*((bm (n+1))^2-1/4))

theorem S2_eq : HasSum f2 (2*psiR (5/4) - psiR 1 - psiR (3/2)) := by
  have e2 : ∀ n, f2 n = (1/bm (n+1)) * f1 n := by
    intro n
    unfold f2 f1
    rw [one_div_mul_one_div]
  have hs : Summable f2 := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (f1_summable.mul_left 2)
    · rw [e2, f1_eq]
      have := bm_pos (n+1)
      positivity
    · have h0 : 0 ≤ f1 n := by
        rw [f1_eq]
        positivity
      rw [e2]
      refine mul_le_mul_of_nonneg_right ?_ h0
      have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/2) (bm_ge (n+1))
      exact h.trans (le_of_eq (by norm_num))
  refine hasSum_of_partial hs ?_
  have h := (partial_real (a := 5/4) (b := 1) (by norm_num) (by norm_num)).add
    (partial_real (a := 5/4) (b := 3/2) (by norm_num) (by norm_num))
  have e : (psiR (5/4) - psiR 1) + (psiR (5/4) - psiR (3/2))
      = 2*psiR (5/4) - psiR 1 - psiR (3/2) := by ring
  rw [e] at h
  refine h.congr (fun N => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (1:ℝ)+n ≠ 0 := by positivity
  have h2 : (3/2:ℝ)+n ≠ 0 := by positivity
  have h5 : (5/4:ℝ)+n ≠ 0 := by positivity
  have h3 : 2*(n:ℝ)+2 ≠ 0 := by positivity
  have h4 : 2*(n:ℝ)+3 ≠ 0 := by positivity
  have h6 : bm (n+1) = 2*((5/4:ℝ)+n) := by
    unfold bm
    push_cast
    ring
  rw [e2, f1_eq, h6]
  field_simp
  ring

theorem squares_tail :
    HasSum (fun n : ℕ => 1/(2*(n:ℝ)+2)^2 + 1/(2*(n:ℝ)+3)^2) (π^2/6 - 1) := by
  have h : HasSum (fun n : ℕ => 1/(((n+2 : ℕ)) : ℝ)^2) (π^2/6 - 1) := by
    have h := (hasSum_nat_add_iff' (f := fun n : ℕ => 1/(n:ℝ)^2) 2).2 hasSum_zeta_two
    have e : (∑ i ∈ range 2, 1/(i:ℝ)^2) = 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
    rw [e] at h
    exact h
  have he : Summable (fun k : ℕ => 1/(((2*k+2 : ℕ)) : ℝ)^2) :=
    h.summable.comp_injective (i := fun k : ℕ => 2*k) (fun a b hab => by
      simp only at hab
      omega)
  have ho : Summable (fun k : ℕ => 1/(((2*k+1+2 : ℕ)) : ℝ)^2) :=
    h.summable.comp_injective (i := fun k : ℕ => 2*k+1) (fun a b hab => by
      simp only at hab
      omega)
  have hsum := tsum_even_add_odd (f := fun n : ℕ => 1/(((n+2 : ℕ)) : ℝ)^2) he ho
  rw [h.tsum_eq] at hsum
  have h2 := he.hasSum.add ho.hasSum
  rw [hsum] at h2
  have e : (fun n : ℕ => 1/(2*(n:ℝ)+2)^2 + 1/(2*(n:ℝ)+3)^2)
      = fun k : ℕ => 1/(((2*k+2 : ℕ)) : ℝ)^2 + 1/(((2*k+1+2 : ℕ)) : ℝ)^2 := by
    funext k
    push_cast
    ring
  rw [e]
  exact h2

theorem S4_eq : HasSum (fun n => (f1 n)^2) (π^2/6 - 1 - 2*(1 - Real.log 2)) := by
  have h := squares_tail.sub (S1_eq.mul_left 2)
  have e : (fun n : ℕ => 1/(2*(n:ℝ)+2)^2 + 1/(2*(n:ℝ)+3)^2 - 2*f1 n)
      = fun n => (f1 n)^2 := by
    funext n
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have h3 : 2*(n:ℝ)+2 ≠ 0 := by positivity
    have h4 : 2*(n:ℝ)+3 ≠ 0 := by positivity
    rw [f1_eq]
    field_simp
    ring
  rwa [e] at h

/-! ### Exponentially weighted sums: the tail after 256 rows -/

noncomputable def q : ℝ := Real.exp (-(11/10))

theorem exp_row (m : ℕ) : Real.exp (-((11/5) * bm m)) = q^(4*m+1) := by
  unfold q bm
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem q_le : q ≤ 2/5 := by
  have h := Real.quadratic_le_exp_of_nonneg (x := 11/10) (by norm_num)
  have h2 : (5/2:ℝ) ≤ Real.exp (11/10) := le_trans (by norm_num) h
  unfold q
  rw [Real.exp_neg]
  have h3 := inv_anti₀ (by norm_num : (0:ℝ) < 5/2) h2
  exact h3.trans (le_of_eq (by norm_num))

theorem tail_number : 100*((2/5:ℝ))^1025 / (1-(2/5)^4) ≤ 1/10^340 := by
  have key : 100 * 2^1025 * 10^340 * 625 ≤ 609 * 5^1025 := by decide +kernel
  have h : (100:ℝ) * 2^1025 * 10^340 * 625 ≤ 609 * 5^1025 := by exact_mod_cast key
  have e : (1:ℝ)-(2/5)^4 = 609/625 := by norm_num
  have gen : ∀ X Y Z : ℝ, 0 < Y → 0 < Z → 100*X*Y*625 ≤ 609*Z →
      100*(X/Z)/(609/625) ≤ 1/Y := by
    intro X Y Z hY hZ hXY
    have e2 : 100*(X/Z)/(609/625) = (100*X*625)/(609*Z) := by
      have := hZ.ne'
      field_simp
    rw [e2, div_le_div_iff₀ (mul_pos (by norm_num) hZ) hY]
    linarith
  rw [e, div_pow]
  exact gen _ _ _ (pow_pos (by norm_num) _) (pow_pos (by norm_num) _) h

theorem resolvent_tail (c : ℕ → ℝ) (hc : ∀ m, |c m| ≤ 100) :
    Summable (fun m => q^(4*(m+256)+1) * c m) ∧
      |∑' m, q^(4*(m+256)+1) * c m| ≤ 1/10^340 := by
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hr0 : (0:ℝ) ≤ (2/5)^4 := by positivity
  have hr1 : ((2/5:ℝ))^4 < 1 := by norm_num
  have hg := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (100*((2/5:ℝ))^1025)
  have hb : ∀ m, ‖q^(4*(m+256)+1) * c m‖ ≤ 100*((2/5:ℝ))^1025 * ((2/5)^4)^m := by
    intro m
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq0 _)]
    have e : 100*((2/5:ℝ))^1025 * ((2/5)^4)^m = (2/5)^(4*(m+256)+1) * 100 := by
      rw [show 4*(m+256)+1 = 1025+4*m by ring, pow_add (2/5 : ℝ) 1025, pow_mul (2/5 : ℝ) 4]
      ring
    rw [e]
    exact mul_le_mul (pow_le_pow_left₀ hq0 q_le _) (hc m) (abs_nonneg _)
      (pow_nonneg (by norm_num) _)
  refine ⟨Summable.of_norm_bounded hg.summable hb, ?_⟩
  have h := tsum_of_norm_bounded hg hb
  rw [Real.norm_eq_abs] at h
  refine h.trans (le_trans (le_of_eq ?_) tail_number)
  exact (div_eq_mul_inv _ _).symm

end CRALP.Coefficients
#print axioms CRALP.Coefficients.R_eq
#print axioms CRALP.Coefficients.symbol_series
#print axioms CRALP.Coefficients.R2_eq
#print axioms CRALP.Coefficients.S1_eq
#print axioms CRALP.Coefficients.S2_eq
#print axioms CRALP.Coefficients.S4_eq
#print axioms CRALP.Coefficients.resolvent_tail
