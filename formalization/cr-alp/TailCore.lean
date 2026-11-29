import Mathlib
import Comparator

/-! The comparison inequality and floor for every tail element, from the finite-combination
case. Plancherel and the integrability of the Gamma term for the given function are
hypotheses here; TailWire discharges them on the log form domain. -/

namespace CRALP.Tail

open MeasureTheory Real Filter Topology Finset CRALP.Assembly CRALP.Coefficients
  CRALP.GammaSine CRALP.Boundary CRALP.Comparator
open scoped Real Topology BigOperators

noncomputable def coef (f : ℝ → ℝ) (j : ℕ) : ℝ := ∫ x, f x * mode j x

lemma supp_int (g : ℝ → ℝ) (h : ∀ x, x ∉ Set.Icc (-a) a → g x = 0) :
    ∫ x, g x = ∫ x in (-a)..a, g x := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [a_pos])]

lemma mode_supp (j : ℕ) {x : ℝ} (hx : x ∉ Set.Icc (-a) a) : mode j x = 0 := by
  unfold mode
  rw [Set.indicator_of_notMem hx]

lemma mode_eq_q (j : ℕ) : mode j = q {j} (fun _ => 1) := by
  funext x
  unfold GammaSine.q
  rw [sum_singleton, one_mul]

lemma mode_memLp (j : ℕ) : MemLp (mode j) 2 volume := by
  rw [mode_eq_q]; exact q_memLp _ _

lemma pole_memLp (even : Bool) : MemLp (poleFn even) 2 volume := by
  have h : Continuous fun x : ℝ => if even then cosh (x/2) else sinh (x/2) := by
    cases even <;> simp <;> fun_prop
  unfold poleFn
  rw [memLp_indicator_iff_restrict measurableSet_Icc]
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -a) (b := a)).exists_bound_of_continuousOn
    h.continuousOn
  exact MemLp.of_bound h.aestronglyMeasurable C
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hC))

/-! ## Completeness of the sine modes -/

theorem sine_parseval {f : ℝ → ℝ} (hf : MemLp f 2 volume)
    (hs : ∀ x, x ∉ Set.Icc (-a) a → f x = 0) :
    HasSum (fun j => coef f j ^ 2) (normSq f) := by
  have ap := a_pos
  have hab : -(2*a) < 2*a := by linarith
  set G : ℝ → ℝ := fun t => if 0 ≤ t then f (t - a) else -f (-t - a) with hG
  set F : ℝ → ℂ := fun t => ((G t : ℝ) : ℂ) with hF
  have h1 : MemLp (fun t => f (t - a)) 2 volume :=
    hf.comp_measurePreserving (measurePreserving_sub_right volume a)
  have h2 : MemLp (fun t => f (-t - a)) 2 volume :=
    h1.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have hGm : MemLp G 2 volume := by
    have e : G = (Set.Ici (0:ℝ)).indicator (fun t => f (t - a))
        + (Set.Iio (0:ℝ)).indicator (fun t => -f (-t - a)) := by
      funext t
      rw [Pi.add_apply]
      by_cases h : 0 ≤ t
      · rw [Set.indicator_of_mem (Set.mem_Ici.mpr h),
          Set.indicator_of_notMem (by simpa using h), add_zero]
        simp only [hG, if_pos h]
      · rw [Set.indicator_of_notMem (by simpa using h),
          Set.indicator_of_mem (Set.mem_Iio.mpr (not_le.mp h)), zero_add]
        simp only [hG, if_neg h]
    rw [e]
    exact (h1.indicator measurableSet_Ici).add (h2.neg.indicator measurableSet_Iio)
  have FL : MemLp F 2 volume := Complex.ofRealCLM.comp_memLp' hGm
  have P := hasSum_sq_fourierCoeffOn hab (f := F) (FL.restrict _)
  set I : ℤ → ℝ := fun n => ∫ y in (-a)..a, sin (π * n * (y + a) / (2*a)) * f y with hI
  have Fi : ∀ p r : ℝ, IntervalIntegrable F volume p r := fun p r =>
    ((FL.locallyIntegrable one_le_two).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have Gpos : ∀ x : ℝ, 0 < x → F x = ((f (x - a) : ℝ) : ℂ)
      ∧ F (-x) = -((f (x - a) : ℝ) : ℂ) := by
    intro x hx
    constructor
    · simp only [hF, hG, if_pos hx.le]
    · simp only [hF, hG, if_neg (not_le.mpr (neg_lt_zero.mpr hx)), neg_neg,
        Complex.ofReal_neg]
  have coeffs : ∀ n : ℤ, ‖fourierCoeffOn hab F n‖ ^ 2 = (I n) ^ 2 / (4 * a ^ 2) := by
    intro n
    set θ : ℝ → ℝ := fun x => π * n * x / (2*a) with hθ
    set g : ℝ → ℂ := fun x => Complex.exp (-((θ x : ℝ) : ℂ) * Complex.I) * F x with hg
    have gi : ∀ p r : ℝ, IntervalIntegrable g volume p r := fun p r =>
      (Fi p r).continuousOn_mul (Continuous.continuousOn (by rw [hθ]; fun_prop))
    have gni : IntervalIntegrable (fun x => g (-x)) volume 0 (2*a) := by
      have := (gi 0 (-(2*a))).comp_sub_left 0
      simpa using this
    have e0 : fourierCoeffOn hab F n
        = (1 / (2*a - -(2*a))) • ∫ x in (-(2*a))..(2*a), g x := by
      rw [fourierCoeffOn_eq_integral]
      congr 1
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [fourier_coe_apply, smul_eq_mul]
      simp only [hg, hθ]
      congr 2
      have : (a:ℂ) ≠ 0 := by exact_mod_cast ap.ne'
      push_cast
      field_simp
      ring
    have e1 : ∫ x in (-(2*a))..(2*a), g x = ∫ x in (0:ℝ)..(2*a), (g (-x) + g x) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (gi (-(2*a)) 0) (gi 0 (2*a)),
        intervalIntegral.integral_add gni (gi 0 (2*a)), intervalIntegral.integral_comp_neg,
        neg_zero]
    have e2 : ∫ x in (0:ℝ)..(2*a), (g (-x) + g x)
        = ∫ x in (0:ℝ)..(2*a), (-2 * Complex.I) * ((sin (θ x) * f (x - a) : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
      rw [Set.uIoc_of_le (by linarith)] at hx
      obtain ⟨p1, p2⟩ := Gpos x hx.1
      have tn : θ (-x) = -θ x := by simp only [hθ]; ring
      simp only [hg]
      rw [p1, p2, tn, Complex.ofReal_neg, neg_neg, Complex.exp_mul_I, Complex.exp_mul_I,
        Complex.cos_neg, Complex.sin_neg, Complex.ofReal_mul, Complex.ofReal_sin]
      ring
    have e3 : ∫ x in (0:ℝ)..(2*a), sin (θ x) * f (x - a) = I n := by
      have h := intervalIntegral.integral_comp_sub_right (a := (0:ℝ)) (b := 2*a)
        (fun y => sin (π * n * (y + a) / (2*a)) * f y) a
      rw [show (0:ℝ) - a = -a by ring, show 2*a - a = a by ring] at h
      simp only [hI]
      rw [← h]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [hθ, sub_add_cancel]
    rw [e0, e1, e2, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      e3, norm_smul, norm_mul, norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_real,
      show ‖(2:ℂ)‖ = 2 by norm_num, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
    have := ap.ne'
    field_simp
    ring
  have In : ∀ m : ℕ, I (m:ℤ) = √a * coef f m := by
    intro m
    unfold coef
    rw [supp_int _ (fun x hx => by rw [mode_supp m hx, mul_zero]),
      ← intervalIntegral.integral_const_mul]
    simp only [hI]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by linarith)] at hy
    have s0 : √a ≠ 0 := (sqrt_pos.mpr ap).ne'
    unfold mode
    rw [Set.indicator_of_mem hy]
    have ang : π * ((m:ℤ):ℝ) * (y + a) / (2*a) = π * m / (2*a) * (y + a) := by
      push_cast; ring
    rw [ang]
    field_simp
  have Ineg : ∀ n : ℤ, I (-n) = -I n := by
    intro n
    simp only [hI]
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have ang : π * ((-n : ℤ):ℝ) * (y + a) / (2*a) = -(π * n * (y + a) / (2*a)) := by
      push_cast; ring
    try simp only
    rw [ang, sin_neg, neg_mul]
  have Isq : ∀ n : ℤ, (I n) ^ 2 = a * coef f n.natAbs ^ 2 := by
    intro n
    have h : (I n) ^ 2 = (I (n.natAbs : ℤ)) ^ 2 := by
      rcases Int.natAbs_eq n with h | h
      · rw [← h]
      · conv_lhs => rw [h]
        rw [Ineg, neg_sq]
    rw [h, In, mul_pow, sq_sqrt ap.le]
  have total : ∫ x in (-(2*a))..(2*a), ‖F x‖ ^ 2 = 2 * normSq f := by
    have ni : ∀ p r : ℝ, IntervalIntegrable (fun x => ‖F x‖ ^ 2) volume p r := by
      intro p r
      have e : (fun x => ‖F x‖ ^ 2) = fun x => G x ^ 2 := by
        funext x
        simp only [hF]
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [e]
      exact hGm.integrable_sq.intervalIntegrable
    have nn : IntervalIntegrable (fun x => ‖F (-x)‖ ^ 2) volume 0 (2*a) := by
      have := (ni 0 (-(2*a))).comp_sub_left 0
      simpa using this
    have e1 : ∫ x in (-(2*a))..(2*a), ‖F x‖ ^ 2
        = ∫ x in (0:ℝ)..(2*a), (‖F (-x)‖ ^ 2 + ‖F x‖ ^ 2) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (ni (-(2*a)) 0) (ni 0 (2*a)),
        intervalIntegral.integral_add nn (ni 0 (2*a)),
        intervalIntegral.integral_comp_neg (fun x => ‖F x‖ ^ 2), neg_zero]
    have e2 : ∫ x in (0:ℝ)..(2*a), (‖F (-x)‖ ^ 2 + ‖F x‖ ^ 2)
        = ∫ x in (0:ℝ)..(2*a), 2 * f (x - a) ^ 2 := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
      rw [Set.uIoc_of_le (by linarith)] at hx
      obtain ⟨p1, p2⟩ := Gpos x hx.1
      rw [p1, p2, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    have e3 : ∫ x in (0:ℝ)..(2*a), f (x - a) ^ 2 = normSq f := by
      have h := intervalIntegral.integral_comp_sub_right (a := (0:ℝ)) (b := 2*a)
        (fun y => f y ^ 2) a
      rw [show (0:ℝ) - a = -a by ring, show 2*a - a = a by ring] at h
      unfold normSq
      rw [h, supp_int (fun x => f x ^ 2) (fun x hx => by rw [hs x hx]; ring)]
    rw [e1, e2, intervalIntegral.integral_const_mul, e3]
  have Z : HasSum (fun n : ℤ => coef f n.natAbs ^ 2) (2 * normSq f) := by
    have h := P.mul_left (4 * a)
    have e : (fun n : ℤ => 4 * a * ‖fourierCoeffOn hab F n‖ ^ 2)
        = fun n : ℤ => coef f n.natAbs ^ 2 := by
      funext n
      rw [coeffs, Isq]
      have := ap.ne'
      field_simp
    have v : 4 * a * ((2*a - -(2*a))⁻¹ • ∫ x in (-(2*a))..(2*a), ‖F x‖ ^ 2)
        = 2 * normSq f := by
      rw [total, smul_eq_mul]
      have := ap.ne'
      field_simp
      ring
    rwa [e, v] at h
  have c0 : coef f 0 = 0 := by
    unfold coef
    have : ∀ x, f x * mode 0 x = 0 := by
      intro x
      unfold mode
      by_cases h : x ∈ Set.Icc (-a) a
      · rw [Set.indicator_of_mem h]; simp
      · rw [Set.indicator_of_notMem h, mul_zero]
    simp only [this, integral_zero]
  have N := Z.nat_add_neg
  simp only [Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_zero] at N
  rw [c0] at N
  have h := N.mul_left (1/2 : ℝ)
  have e : (fun n : ℕ => (1/2 : ℝ) * (coef f n ^ 2 + coef f n ^ 2))
      = fun n => coef f n ^ 2 := by
    funext n; ring
  rw [e] at h
  have v : (1/2 : ℝ) * (2 * normSq f + 0 ^ 2) = normSq f := by ring
  rwa [v] at h

/-! ## The Gamma weight as a series -/

noncomputable def term (m : ℕ) (r : ℝ) : ℝ := 2 / bm m - lor (bm m) r
noncomputable def c0 : ℝ := (Complex.digamma x0).re - log π
noncomputable def gM (M : ℕ) (r : ℝ) : ℝ := c0 + ∑ m ∈ range M, term m r

lemma term_eq (m : ℕ) (r : ℝ) : term m r = 2 * r ^ 2 / (bm m * (bm m ^ 2 + r ^ 2)) := by
  have h1 := (bm_pos m).ne'
  have h2 : bm m ^ 2 + r ^ 2 ≠ 0 := by have := bm_pos m; positivity
  unfold term lor
  field_simp
  ring

lemma term_nonneg (m : ℕ) (r : ℝ) : 0 ≤ term m r := by
  rw [term_eq]
  have := bm_pos m
  positivity

lemma term_le (m : ℕ) (r : ℝ) : term m r ≤ 2 / bm m := by
  unfold term
  linarith [lor_nonneg (bm_pos m) r]

lemma term_sum (r : ℝ) : HasSum (fun m => term m r) (gammaBracket r - c0) := by
  have e : gammaBracket r - c0 = (Complex.digamma (zv r)).re - (Complex.digamma x0).re := by
    rw [gammaBracket_eq]; unfold c0; ring
  rw [e]
  simp only [term_eq]
  exact symbol_series r

lemma gM_le (M : ℕ) (r : ℝ) : gM M r ≤ gammaBracket r := by
  have h := sum_le_hasSum (range M) (fun m _ => term_nonneg m r) (term_sum r)
  unfold gM
  linarith

lemma c0_le (M : ℕ) (r : ℝ) : c0 ≤ gM M r :=
  le_add_of_nonneg_right (sum_nonneg fun m _ => term_nonneg m r)

lemma gM_lim (r : ℝ) : Tendsto (fun M => gM M r) atTop (𝓝 (gammaBracket r)) := by
  have h := (term_sum r).tendsto_sum_nat.const_add c0
  rwa [add_sub_cancel] at h

/-- A truncated Gamma term on a finite combination. -/
lemma gM_finite (J : Finset ℕ) (c : ℕ → ℝ) (even : Bool) (hJ : ∀ j ∈ J, 86 ≤ j)
    (hpar : ∀ j ∈ J, j % 2 = if even then 1 else 0)
    (hpole : ∫ x, q J c x * poleFn even x = 0) (B : ℕ → ℝ) (hB : ∀ j ∈ J, 64 ≤ B j) (M : ℕ) :
    Integrable (fun r : ℝ => ‖FT (q J c) r‖ ^ 2 * gM M r) ∧
    2 * π * (∑ j ∈ J, c j ^ 2 * (gM M (v j) - tf (v j) ^ 2 * pen (v j) (B j)))
      ≤ ∫ r : ℝ, ‖FT (q J c) r‖ ^ 2 * gM M r := by
  set ε : ℝ := if even then -1 else 1 with hεd
  have hε2 : ε ^ 2 = 1 := by rw [hεd]; cases even <;> norm_num
  have hε : ∀ j ∈ J, (-1:ℝ) ^ j = ε := by
    intro j hj
    rw [hεd, neg_one_pow_eq_pow_mod_two, hpar j hj]
    cases even <;> norm_num
  have h1 : ∀ j ∈ J, 1 ≤ j := fun j hj => le_trans (by norm_num) (hJ j hj)
  obtain ⟨P1, P2⟩ := plancherel J c h1 hε hε2
  have ti : ∀ m, Integrable (fun r : ℝ => ‖FT (q J c) r‖ ^ 2 * term m r) := by
    intro m
    have e : (fun r : ℝ => ‖FT (q J c) r‖ ^ 2 * term m r)
        = fun r : ℝ => 2 / bm m * ‖FT (q J c) r‖ ^ 2
          - lor (bm m) r * ‖FT (q J c) r‖ ^ 2 := by
      funext r; unfold term; ring
    rw [e]
    exact (P1.const_mul _).sub (lor_FT_integrable J c (bm_pos m))
  have tv : ∀ m, ∫ r : ℝ, ‖FT (q J c) r‖ ^ 2 * term m r
      = 2 * π * ((∑ j ∈ J, c j ^ 2 * term m (v j)) - bdry J c ε (bm m)) := by
    intro m
    have e : (fun r : ℝ => ‖FT (q J c) r‖ ^ 2 * term m r)
        = fun r : ℝ => 2 / bm m * ‖FT (q J c) r‖ ^ 2
          - lor (bm m) r * ‖FT (q J c) r‖ ^ 2 := by
      funext r; unfold term; ring
    have s : ∑ j ∈ J, c j ^ 2 * term m (v j)
        = 2 / bm m * (∑ j ∈ J, c j ^ 2) - bulk J c (bm m) := by
      unfold term lor bulk
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [e, integral_sub (P1.const_mul _) (lor_FT_integrable J c (bm_pos m)), integral_const_mul,
      lor_FT J c (bm_pos m), res_eq J c h1 hε hε2 (bm_pos m), P2, s]
    ring
  have split : (fun r : ℝ => ‖FT (q J c) r‖ ^ 2 * gM M r)
      = fun r : ℝ => c0 * ‖FT (q J c) r‖ ^ 2
        + ∑ m ∈ range M, ‖FT (q J c) r‖ ^ 2 * term m r := by
    funext r
    unfold gM
    rw [← mul_sum]
    ring
  have si : Integrable (fun r : ℝ => ∑ m ∈ range M, ‖FT (q J c) r‖ ^ 2 * term m r) :=
    integrable_finsetSum _ fun m _ => ti m
  refine ⟨by rw [split]; exact (P1.const_mul _).add si, ?_⟩
  have val : ∫ r : ℝ, ‖FT (q J c) r‖ ^ 2 * gM M r
      = 2 * π * ((∑ j ∈ J, c j ^ 2 * gM M (v j)) - ∑ m ∈ range M, bdry J c ε (bm m)) := by
    rw [split, integral_add (P1.const_mul _) si, integral_const_mul,
      integral_finsetSum _ (fun m _ => ti m), P2]
    simp only [tv]
    rw [← mul_sum, sum_sub_distrib]
    have s : ∑ j ∈ J, c j ^ 2 * gM M (v j)
        = c0 * (∑ j ∈ J, c j ^ 2) + ∑ m ∈ range M, ∑ j ∈ J, c j ^ 2 * term m (v j) := by
      rw [sum_comm, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      unfold gM
      rw [← mul_sum]
      ring
    rw [s]
    ring
  have bd : ∑ m ∈ range M, bdry J c ε (bm m)
      ≤ ∑ j ∈ J, c j ^ 2 * (tf (v j) ^ 2 * pen (v j) (B j)) := by
    obtain ⟨_, sm, gs⟩ := gamma_sine J c h1 hε hε2
    have gl := gamma_lower J c even hJ hpar hpole B hB
    rw [gs] at gl
    have e : ∑ j ∈ J, c j ^ 2 * (gammaBracket (v j) - tf (v j) ^ 2 * pen (v j) (B j))
        = (∑ j ∈ J, c j ^ 2 * gammaBracket (v j))
          - ∑ j ∈ J, c j ^ 2 * (tf (v j) ^ 2 * pen (v j) (B j)) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [e] at gl
    have le := sm.sum_le_tsum (range M) (fun m _ => bdry_nonneg J c hε2 (bm_pos m))
    linarith
  rw [val]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have e : ∑ j ∈ J, c j ^ 2 * (gM M (v j) - tf (v j) ^ 2 * pen (v j) (B j))
      = (∑ j ∈ J, c j ^ 2 * gM M (v j))
        - ∑ j ∈ J, c j ^ 2 * (tf (v j) ^ 2 * pen (v j) (B j)) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [e]
  linarith

/-! ## A tail element -/

def par (even : Bool) : ℕ := if even then 1 else 0

/-- What a tail element of one parity sector satisfies. -/
structure TailFn (even : Bool) (f : ℝ → ℝ) : Prop where
  memLp : MemLp f 2 volume
  supp : ∀ x, x ∉ Set.Icc (-a) a → f x = 0
  parity : ∀ x, f (-x) = (if even then 1 else -1) * f x
  low : ∀ j, j < 86 → j % 2 = par even → coef f j = 0
  pole : ∫ x, f x * poleFn even x = 0
  cont : Continuous fun r : ℝ => FT f r
  plan : Integrable (fun r : ℝ => ‖FT f r‖ ^ 2) ∧ ∫ r : ℝ, ‖FT f r‖ ^ 2 = 2 * π * normSq f
  diff : ∀ (J : Finset ℕ) (c : ℕ → ℝ),
    Integrable (fun r : ℝ => ‖FT f r - FT (q J c) r‖ ^ 2) ∧
    ∫ r : ℝ, ‖FT f r - FT (q J c) r‖ ^ 2 = 2 * π * normSq (f - q J c)
  gamma : Integrable (fun r : ℝ => ‖FT f r‖ ^ 2 * gammaBracket r)

lemma mode_reflect (j : ℕ) (x : ℝ) : mode j (-x) = -((-1:ℝ) ^ j) * mode j x := by
  have ha : a ≠ 0 := a_pos.ne'
  have hmem : -x ∈ Set.Icc (-a) a ↔ x ∈ Set.Icc (-a) a := by
    constructor <;> intro h <;> exact ⟨by linarith [h.2], by linarith [h.1]⟩
  unfold mode
  by_cases h : x ∈ Set.Icc (-a) a
  · rw [Set.indicator_of_mem (hmem.mpr h), Set.indicator_of_mem h]
    have e : π * j / (2*a) * (-x + a) = (j:ℝ) * π - π * j / (2*a) * (x + a) := by
      field_simp
      ring
    rw [e, sin_nat_mul_pi_sub]
    ring
  · rw [Set.indicator_of_notMem (mt hmem.mp h), Set.indicator_of_notMem h, mul_zero]

lemma odd_integral (g : ℝ → ℝ) (h : ∀ x, g (-x) = -g x) : ∫ x, g x = 0 := by
  have e := integral_neg_eq_self g volume
  simp only [h, integral_neg] at e
  linarith

variable {even : Bool} {f : ℝ → ℝ}

lemma coef_zero (T : TailFn even f) {j : ℕ} (h : ¬ (86 ≤ j ∧ j % 2 = par even)) :
    coef f j = 0 := by
  by_cases hp : j % 2 = par even
  · exact T.low j (by by_contra h'; exact h ⟨by omega, hp⟩) hp
  · refine odd_integral _ fun x => ?_
    have sign : (if even then (1:ℝ) else -1) * -((-1:ℝ) ^ j) = -1 := by
      rw [neg_one_pow_eq_pow_mod_two]
      have : j % 2 = 0 ∨ j % 2 = 1 := by omega
      unfold par at hp
      cases even <;> rcases this with h2 | h2 <;> simp_all
    rw [T.parity, mode_reflect]
    linear_combination (f x * mode j x) * sign

noncomputable def idx (even : Bool) (N : ℕ) : Finset ℕ :=
  (range N).filter fun j => 86 ≤ j ∧ j % 2 = par even

lemma idx_mem {N j : ℕ} (h : j ∈ idx even N) : 86 ≤ j ∧ j % 2 = par even :=
  (mem_filter.mp h).2

lemma sum_idx (T : TailFn even f) (w : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ idx even N, coef f j ^ 2 * w j = ∑ j ∈ range N, coef f j ^ 2 * w j := by
  refine sum_subset (filter_subset _ _) fun j hj hn => ?_
  have : ¬ (86 ≤ j ∧ j % 2 = par even) := fun h => hn (mem_filter.mpr ⟨hj, h⟩)
  rw [coef_zero T this]
  ring

lemma sq_tendsto (T : TailFn even f) :
    Tendsto (fun N => ∑ j ∈ idx even N, coef f j ^ 2) atTop (𝓝 (normSq f)) := by
  have h := (sine_parseval T.memLp T.supp).tendsto_sum_nat
  refine h.congr fun N => ?_
  have := sum_idx T (fun _ => 1) N
  simpa using this.symm

lemma normSq_diff (T : TailFn even f) (J : Finset ℕ) (h1 : ∀ j ∈ J, 1 ≤ j) :
    normSq (f - q J (coef f)) = normSq f - ∑ j ∈ J, coef f j ^ 2 := by
  have pm := q_memLp J (coef f)
  have fp : Integrable (fun x => f x * q J (coef f) x) := T.memLp.integrable_mul pm
  have cross : ∫ x, f x * q J (coef f) x = ∑ j ∈ J, coef f j ^ 2 := by
    have e : (fun x => f x * q J (coef f) x)
        = fun x => ∑ j ∈ J, coef f j * (f x * mode j x) := by
      funext x
      unfold GammaSine.q
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    have i : ∀ j ∈ J, Integrable (fun x => coef f j * (f x * mode j x)) := fun j _ =>
      (T.memLp.integrable_mul (mode_memLp j)).const_mul _
    rw [e, integral_finsetSum _ i]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, sq]
    rfl
  have qq := normSq_q J (coef f) h1
  unfold normSq at qq ⊢
  have e : (fun x => (f - q J (coef f)) x ^ 2)
      = fun x => f x ^ 2 - 2 * (f x * q J (coef f) x) + q J (coef f) x ^ 2 := by
    funext x
    rw [Pi.sub_apply]
    ring
  have i1 := T.memLp.integrable_sq
  have i2 := pm.integrable_sq
  rw [e, integral_add (by exact i1.sub (fp.const_mul 2)) i2,
    integral_sub i1 (fp.const_mul 2), integral_const_mul, cross, qq]
  ring

lemma sq_le_of_mul {g h : ℝ → ℝ} (hg : MemLp g 2 volume) (hh : MemLp h 2 volume) :
    (∫ x, g x * h x) ^ 2 ≤ normSq g * normSq h := by
  have i1 := hg.integrable_sq
  have i2 := hh.integrable_sq
  have i3 : Integrable (fun x => g x * h x) := hg.integrable_mul hh
  have quad : ∀ t : ℝ, 0 ≤ normSq h * (t * t) + (-2 * ∫ x, g x * h x) * t + normSq g := by
    intro t
    have e : (fun x => (g x - t * h x) ^ 2)
        = fun x => g x ^ 2 - (2 * t) * (g x * h x) + t ^ 2 * h x ^ 2 := by
      funext x; ring
    have n : 0 ≤ ∫ x, (g x - t * h x) ^ 2 := integral_nonneg fun x => sq_nonneg _
    rw [e, integral_add (by exact i1.sub (i3.const_mul _)) (i2.const_mul _),
      integral_sub i1 (i3.const_mul _), integral_const_mul, integral_const_mul] at n
    unfold normSq
    linarith
  have d := discrim_le_zero quad
  unfold discrim at d
  nlinarith

/-- Pole-null finite combinations approximating a tail element. -/
lemma approx (T : TailFn even f) :
    ∃ c : ℕ → ℕ → ℝ,
      (∀ᶠ N in atTop, ∫ x, q (idx even N) (c N) x * poleFn even x = 0) ∧
      (∀ j, Tendsto (fun N => c N j) atTop (𝓝 (coef f j))) ∧
      Tendsto (fun N => ∑ j ∈ idx even N, c N j ^ 2) atTop (𝓝 (normSq f)) ∧
      Tendsto (fun N => normSq (f - q (idx even N) (c N))) atTop (𝓝 0) := by
  set j0 : ℕ := if even then 87 else 86 with hj0
  have j086 : 86 ≤ j0 := by rw [hj0]; cases even <;> norm_num
  have j0par : j0 % 2 = par even := by rw [hj0]; unfold par; cases even <;> rfl
  set ε : ℝ := if even then -1 else 1 with hεd
  set α : ℝ := ∫ x, mode j0 x * poleFn even x with hα
  have α0 : α ≠ 0 := by
    have hε : ∀ j ∈ ({j0} : Finset ℕ), (-1:ℝ) ^ j = ε := by
      intro j hj
      rw [mem_singleton] at hj
      rw [hj, hεd, hj0]
      cases even <;> norm_num
    have h := pole_value {j0} (fun _ => 1) even hε
    rw [← mode_eq_q] at h
    rw [hα, h]
    have row : rowSum {j0} (fun _ => 1) (1/2) ≠ 0 := by
      unfold rowSum
      rw [sum_singleton, one_mul]
      have vp : 0 < v j0 := lt_of_lt_of_le (by norm_num) (v_ge j086)
      exact (div_pos vp (by positivity)).ne'
    have k : poleK even ε ≠ 0 := by
      have ex : exp (-(1/2) * (2 * a)) < 1 := by
        rw [exp_lt_one_iff]; linarith [a_pos]
      have e0 := exp_pos (-(1/2) * (2 * a))
      unfold poleK
      refine mul_ne_zero (div_ne_zero (exp_pos _).ne' two_ne_zero) ?_
      rw [hεd]
      cases even
      · simp only [Bool.false_eq_true, if_false]
        exact mul_ne_zero (by norm_num) (by linarith)
      · simp only [if_true]
        exact mul_ne_zero (by norm_num) (by linarith)
    exact div_ne_zero (mul_ne_zero k row) (sqrt_pos.mpr a_pos).ne'
  set t : ℕ → ℝ := fun N => (∫ x, q (idx even N) (coef f) x * poleFn even x) / α with ht
  set c : ℕ → ℕ → ℝ := fun N j => coef f j - if j = j0 then t N else 0 with hc
  have one : ∀ N, ∀ j ∈ idx even N, 1 ≤ j := fun N j hj =>
    le_trans (by norm_num) (idx_mem hj).1
  have has : ∀ᶠ N in atTop, j0 ∈ idx even N := by
    filter_upwards [eventually_gt_atTop j0] with N hN
    exact mem_filter.mpr ⟨mem_range.mpr hN, j086, j0par⟩
  have shape : ∀ N, j0 ∈ idx even N → ∀ x,
      q (idx even N) (c N) x = q (idx even N) (coef f) x - t N * mode j0 x := by
    intro N hN x
    unfold GammaSine.q
    have e : ∑ j ∈ idx even N, c N j * mode j x
        = (∑ j ∈ idx even N, coef f j * mode j x)
          - ∑ j ∈ idx even N, if j = j0 then t N * mode j x else 0 := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      simp only [hc]
      split_ifs <;> ring
    rw [e, sum_ite_eq', if_pos hN]
  have d0 : Tendsto (fun N => normSq (f - q (idx even N) (coef f))) atTop (𝓝 0) := by
    have h := (sq_tendsto T).const_sub (normSq f)
    rw [sub_self] at h
    exact h.congr fun N => (normSq_diff T _ (one N)).symm
  have t0 : Tendsto t atTop (𝓝 0) := by
    have num : Tendsto (fun N => ∫ x, q (idx even N) (coef f) x * poleFn even x)
        atTop (𝓝 0) := by
      have bound : ∀ N, ‖∫ x, q (idx even N) (coef f) x * poleFn even x‖
          ≤ √(normSq (f - q (idx even N) (coef f)) * normSq (poleFn even)) := by
        intro N
        have pm := q_memLp (idx even N) (coef f)
        have h := sq_le_of_mul (T.memLp.sub pm) (pole_memLp even)
        have e : ∫ x, (f - q (idx even N) (coef f)) x * poleFn even x
            = -∫ x, q (idx even N) (coef f) x * poleFn even x := by
          have i1 : Integrable (fun x => f x * poleFn even x) :=
            T.memLp.integrable_mul (pole_memLp even)
          have i2 : Integrable (fun x => q (idx even N) (coef f) x * poleFn even x) :=
            pm.integrable_mul (pole_memLp even)
          have e' : (fun x => (f - q (idx even N) (coef f)) x * poleFn even x)
              = fun x => f x * poleFn even x - q (idx even N) (coef f) x * poleFn even x := by
            funext x; rw [Pi.sub_apply]; ring
          rw [e', integral_sub i1 i2, T.pole, zero_sub]
        rw [e, neg_sq] at h
        rw [Real.norm_eq_abs, ← sqrt_sq_eq_abs]
        exact sqrt_le_sqrt h
      refine squeeze_zero_norm bound ?_
      have h := (d0.mul_const (normSq (poleFn even))).sqrt
      rwa [zero_mul, sqrt_zero] at h
    have h := num.div_const α
    rwa [zero_div] at h
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · filter_upwards [has] with N hN
    have i1 : Integrable (fun x => q (idx even N) (coef f) x * poleFn even x) :=
      (q_memLp _ _).integrable_mul (pole_memLp even)
    have i2 : Integrable (fun x => mode j0 x * poleFn even x) :=
      (mode_memLp j0).integrable_mul (pole_memLp even)
    have e : (fun x => q (idx even N) (c N) x * poleFn even x)
        = fun x => q (idx even N) (coef f) x * poleFn even x
          - t N * (mode j0 x * poleFn even x) := by
      funext x; rw [shape N hN]; ring
    rw [e, integral_sub i1 (i2.const_mul _), integral_const_mul, ← hα]
    simp only [ht]
    rw [div_mul_cancel₀ _ α0, sub_self]
  · intro j
    have h : Tendsto (fun N => if j = j0 then t N else 0) atTop (𝓝 0) := by
      by_cases hj : j = j0
      · simpa only [if_pos hj] using t0
      · simp only [if_neg hj]; exact tendsto_const_nhds
    have h' := h.const_sub (coef f j)
    rwa [sub_zero] at h'
  · have lim : Tendsto (fun N => (∑ j ∈ idx even N, coef f j ^ 2)
        - 2 * t N * coef f j0 + t N ^ 2) atTop (𝓝 (normSq f)) := by
      have h := ((sq_tendsto T).sub ((t0.const_mul 2).mul_const (coef f j0))).add (t0.pow 2)
      have e : normSq f - 2 * 0 * coef f j0 + 0 ^ 2 = normSq f := by ring
      rwa [e] at h
    refine lim.congr' ?_
    filter_upwards [has] with N hN
    have e : ∑ j ∈ idx even N, c N j ^ 2
        = (∑ j ∈ idx even N, coef f j ^ 2)
          + ∑ j ∈ idx even N, if j = j0 then t N ^ 2 - 2 * t N * coef f j else 0 := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      simp only [hc]
      split_ifs <;> ring
    rw [e, sum_ite_eq', if_pos hN]
    ring
  · have up : Tendsto (fun N => 2 * normSq (f - q (idx even N) (coef f))
        + 2 * (t N ^ 2 * normSq (mode j0))) atTop (𝓝 0) := by
      have h := (d0.const_mul 2).add (((t0.pow 2).mul_const (normSq (mode j0))).const_mul 2)
      have e : (2:ℝ) * 0 + 2 * (0 ^ 2 * normSq (mode j0)) = 0 := by ring
      rwa [e] at h
    refine squeeze_zero' (Eventually.of_forall fun N => normSq_nonneg _) ?_ up
    filter_upwards [has] with N hN
    have e : f - q (idx even N) (c N)
        = (f - q (idx even N) (coef f)) + t N • mode j0 := by
      funext x
      rw [Pi.add_apply, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, shape N hN]
      ring
    rw [e, ← normSq_smul]
    exact normSq_add (T.memLp.sub (q_memLp _ _)) ((mode_memLp j0).const_smul _)

/-! ## Passage to the whole tail -/

lemma sq_split {z w : ℂ} {τ : ℝ} (hτ : 0 < τ) :
    ‖w‖ ^ 2 ≤ (1 + τ) * ‖z‖ ^ 2 + (1 + 1/τ) * ‖z - w‖ ^ 2 := by
  have tri : ‖w‖ ≤ ‖z‖ + ‖z - w‖ := by
    have h := norm_sub_le z (z - w)
    rwa [sub_sub_cancel] at h
  have amgm : 2 * ‖z‖ * ‖z - w‖ ≤ τ * ‖z‖ ^ 2 + (1/τ) * ‖z - w‖ ^ 2 := by
    have e : τ * ‖z‖ ^ 2 + (1/τ) * ‖z - w‖ ^ 2 - 2 * ‖z‖ * ‖z - w‖
        = (τ * ‖z‖ - ‖z - w‖) ^ 2 / τ := by
      have := hτ.ne'
      field_simp
      ring
    have : 0 ≤ (τ * ‖z‖ - ‖z - w‖) ^ 2 / τ := div_nonneg (sq_nonneg _) hτ.le
    linarith
  have h := pow_le_pow_left₀ (norm_nonneg w) tri 2
  nlinarith

lemma gM_cont (M : ℕ) : Continuous (gM M) := by
  have h : ∀ m, Continuous (term m) := by
    intro m
    have e : term m = fun r => 2 * r ^ 2 / (bm m * (bm m ^ 2 + r ^ 2)) := funext (term_eq m)
    rw [e]
    refine Continuous.div (by fun_prop) (by fun_prop) fun r => ?_
    have := bm_pos m
    positivity
  unfold gM
  exact continuous_const.add (continuous_finsetSum _ fun m _ => h m)

/-- Truncated lower bound for a tail element. -/
lemma gM_tail (T : TailFn even f) (M : ℕ) (F : Finset ℕ)
    (hF : ∀ j ∈ F, 86 ≤ j ∧ j % 2 = par even) (B : ℕ → ℝ) (hB : ∀ j, 64 ≤ B j) :
    Integrable (fun r : ℝ => ‖FT f r‖ ^ 2 * gM M r) ∧
    2 * π * ((∑ j ∈ F, coef f j ^ 2 * (gM M (v j) - tf (v j) ^ 2 * pen (v j) (B j)))
        - (S0 + CB * Imax - c0) * (normSq f - ∑ j ∈ F, coef f j ^ 2))
      ≤ ∫ r : ℝ, ‖FT f r‖ ^ 2 * gM M r := by
  set G : ℝ := ∑ m ∈ range M, 2 / bm m with hG
  set h : ℝ → ℝ := fun r => gM M r - c0 with hh
  have h0 : ∀ r, 0 ≤ h r := fun r => by simp only [hh]; linarith [c0_le M r]
  have hG' : ∀ r, h r ≤ G := fun r => by
    have e : h r = ∑ m ∈ range M, term m r := by simp only [hh]; unfold gM; ring
    rw [e, hG]
    exact sum_le_sum fun m _ => term_le m r
  have G0 : 0 ≤ G := le_trans (h0 0) (hG' 0)
  have hcont : Continuous h := (gM_cont M).sub continuous_const
  have bounded : ∀ u : ℝ → ℝ, Integrable u → (∀ r, 0 ≤ u r) →
      Integrable (fun r => u r * h r) := by
    intro u ui u0
    refine Integrable.mono' (ui.mul_const G)
      (ui.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
      (Eventually.of_forall fun r => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (u0 r) (h0 r))]
    exact mul_le_mul_of_nonneg_left (hG' r) (u0 r)
  have fi : Integrable (fun r : ℝ => ‖FT f r‖ ^ 2 * h r) :=
    bounded _ T.plan.1 fun r => sq_nonneg _
  have whole : (fun r : ℝ => ‖FT f r‖ ^ 2 * gM M r)
      = fun r : ℝ => ‖FT f r‖ ^ 2 * h r + c0 * ‖FT f r‖ ^ 2 := by
    funext r; simp only [hh]; ring
  have gi : Integrable (fun r : ℝ => ‖FT f r‖ ^ 2 * gM M r) := by
    rw [whole]; exact fi.add (T.plan.1.const_mul _)
  refine ⟨gi, ?_⟩
  set A : ℝ := ∫ r : ℝ, ‖FT f r‖ ^ 2 * h r with hA
  have val : ∫ r : ℝ, ‖FT f r‖ ^ 2 * gM M r = A + c0 * (2 * π * normSq f) := by
    rw [whole, integral_add fi (T.plan.1.const_mul _), integral_const_mul, T.plan.2]
  obtain ⟨c, hpole, hcj, hsq, hd⟩ := approx T
  set w : ℕ → ℝ := fun j => tf (v j) ^ 2 * pen (v j) (B j) with hw
  set K : ℝ := S0 + CB * Imax - c0 with hK
  set Low : ℝ := (∑ j ∈ F, coef f j ^ 2 * (gM M (v j) - w j))
      - K * (normSq f - ∑ j ∈ F, coef f j ^ 2) with hLow
  have key : ∀ τ : ℝ, 0 < τ → 2 * π * Low ≤ (1 + τ) * A + c0 * (2 * π * normSq f) := by
    intro τ τ0
    set L : ℕ → ℝ := fun N => (∑ j ∈ F, c N j ^ 2 * (gM M (v j) - w j))
        - K * ((∑ j ∈ idx even N, c N j ^ 2) - ∑ j ∈ F, c N j ^ 2) with hL
    set R : ℕ → ℝ := fun N => (1 + τ) * A
        + (1 + 1/τ) * G * (2 * π * normSq (f - q (idx even N) (c N)))
        + c0 * (2 * π * ∑ j ∈ idx even N, c N j ^ 2) with hR
    have Llim : Tendsto L atTop (𝓝 Low) := by
      have a1 : Tendsto (fun N => ∑ j ∈ F, c N j ^ 2 * (gM M (v j) - w j)) atTop
          (𝓝 (∑ j ∈ F, coef f j ^ 2 * (gM M (v j) - w j))) :=
        tendsto_finsetSum _ fun j _ => ((hcj j).pow 2).mul_const _
      have a2 : Tendsto (fun N => ∑ j ∈ F, c N j ^ 2) atTop (𝓝 (∑ j ∈ F, coef f j ^ 2)) :=
        tendsto_finsetSum _ fun j _ => (hcj j).pow 2
      exact a1.sub ((hsq.sub a2).const_mul K)
    have Rlim : Tendsto R atTop (𝓝 ((1 + τ) * A + c0 * (2 * π * normSq f))) := by
      have h1 := ((hd.const_mul (2 * π)).const_mul ((1 + 1/τ) * G)).const_add ((1 + τ) * A)
      have h2 := (hsq.const_mul (2 * π)).const_mul c0
      have h3 := h1.add h2
      have e : (1 + τ) * A + (1 + 1/τ) * G * (2 * π * 0) + c0 * (2 * π * normSq f)
          = (1 + τ) * A + c0 * (2 * π * normSq f) := by ring
      rwa [e] at h3
    refine le_of_tendsto_of_tendsto (Llim.const_mul (2 * π)) Rlim ?_
    have big : ∀ᶠ N in atTop, F ⊆ idx even N := by
      filter_upwards [eventually_gt_atTop (F.sup id)] with N hN
      intro j hj
      have : j ≤ F.sup id := Finset.le_sup (f := id) hj
      exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt this hN), hF j hj⟩
    filter_upwards [hpole, big] with N hp hsub
    have one : ∀ j ∈ idx even N, 1 ≤ j := fun j hj => le_trans (by norm_num) (idx_mem hj).1
    obtain ⟨pi, plow⟩ := gM_finite (idx even N) (c N) even (fun j hj => (idx_mem hj).1)
      (fun j hj => (idx_mem hj).2) hp B (fun j _ => hB j) M
    set ε : ℝ := if even then -1 else 1 with hεd
    have hε2 : ε ^ 2 = 1 := by rw [hεd]; cases even <;> norm_num
    have hε : ∀ j ∈ idx even N, (-1:ℝ) ^ j = ε := by
      intro j hj
      rw [hεd, neg_one_pow_eq_pow_mod_two, (idx_mem hj).2]
      unfold par
      cases even <;> norm_num
    obtain ⟨P1, P2⟩ := plancherel (idx even N) (c N) one hε hε2
    have low : 2 * π * L N
        ≤ 2 * π * ∑ j ∈ idx even N, c N j ^ 2 * (gM M (v j) - w j) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have rest : -K * (∑ j ∈ idx even N \ F, c N j ^ 2)
          ≤ ∑ j ∈ idx even N \ F, c N j ^ 2 * (gM M (v j) - w j) := by
        rw [mul_sum]
        refine sum_le_sum fun j hj => ?_
        have hj' := (mem_sdiff.mp hj).1
        have v120 := v_ge (idx_mem hj').1
        have v0 : 0 ≤ v j := le_trans (by norm_num) v120
        have tf0 := tf_range v120
        have tf1 : tf (v j) ≤ 1 := by
          unfold tf
          rw [div_le_one (by positivity)]
          linarith
        have pb : pen (v j) (B j) ≤ S0 + CB * Imax := by
          obtain ⟨α0, α1⟩ := alpha_range (B j) (hB j)
          unfold pen
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ CB_nonneg)
          have := mul_le_mul_of_nonneg_left
            (min_le_left Imax (v j * √(v j) / (3 * ((B j - 2) * √(B j - 2)))))
            (by linarith : 0 ≤ 1 - alpha (B j))
          nlinarith
        have wle : w j ≤ S0 + CB * Imax := by
          have h := mul_le_mul (pow_le_one₀ tf0 tf1 : tf (v j) ^ 2 ≤ 1) pb
            (pen_nonneg v0 (hB j)) zero_le_one
          rwa [one_mul] at h
        have : -K ≤ gM M (v j) - w j := by
          have := c0_le M (v j)
          rw [hK]; linarith
        rw [mul_comm (-K)]
        exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
      have s1 := sum_sdiff (f := fun j => c N j ^ 2 * (gM M (v j) - w j)) hsub
      have s2 := sum_sdiff (f := fun j => c N j ^ 2) hsub
      simp only [hL]
      rw [← s1, ← s2, add_sub_cancel_right]
      linarith
    have up : ∫ r : ℝ, ‖FT (q (idx even N) (c N)) r‖ ^ 2 * gM M r ≤ R N := by
      set p := q (idx even N) (c N) with hpd
      have pih : Integrable (fun r : ℝ => ‖FT p r‖ ^ 2 * h r) :=
        bounded _ P1 fun r => sq_nonneg _
      have e : (fun r : ℝ => ‖FT p r‖ ^ 2 * gM M r)
          = fun r : ℝ => ‖FT p r‖ ^ 2 * h r + c0 * ‖FT p r‖ ^ 2 := by
        funext r; simp only [hh]; ring
      obtain ⟨di, dv⟩ := T.diff (idx even N) (c N)
      rw [← hpd] at di dv
      have rhs : Integrable (fun r : ℝ => (1 + τ) * (‖FT f r‖ ^ 2 * h r)
          + (1 + 1/τ) * G * ‖FT f r - FT p r‖ ^ 2) :=
        (fi.const_mul _).add (di.const_mul _)
      have mono : ∫ r : ℝ, ‖FT p r‖ ^ 2 * h r
          ≤ (1 + τ) * A + (1 + 1/τ) * G * (2 * π * normSq (f - p)) := by
        have m := integral_mono pih rhs fun r => by
          have s := mul_le_mul_of_nonneg_right
            (sq_split (z := FT f r) (w := FT p r) τ0) (h0 r)
          have g := mul_le_mul_of_nonneg_left (hG' r) (sq_nonneg ‖FT f r - FT p r‖)
          have g' := mul_le_mul_of_nonneg_left g (by positivity : (0:ℝ) ≤ 1 + 1/τ)
          nlinarith
        rwa [integral_add (fi.const_mul _) (di.const_mul _), integral_const_mul,
          integral_const_mul, dv, ← hA] at m
      rw [e, integral_add pih (P1.const_mul _), integral_const_mul, P2]
      simp only [hR, ← hpd]
      linarith
    exact le_trans low (le_trans plow up)
  rw [val]
  have lim : Tendsto (fun n : ℕ => (1 + 1 / ((n:ℝ) + 1)) * A + c0 * (2 * π * normSq f))
      atTop (𝓝 (A + c0 * (2 * π * normSq f))) := by
    have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1).mul_const A
    rw [add_zero, one_mul] at h
    exact h.add_const _
  exact ge_of_tendsto' lim fun n => key _ (by positivity)

lemma ite_up {P : Prop} [Decidable P] {x y z : ℝ} (h1 : x ≤ z) (h2 : y ≤ z) :
    (if P then x else y) ≤ z := by
  by_cases h : P
  · rwa [if_pos h]
  · rwa [if_neg h]

set_option maxRecDepth 100000 in
lemma dcap_up (j : ℕ) : Dcap j ≤ 5 := by
  unfold Dcap
  repeat' refine ite_up ?_ ?_
  all_goals norm_num

/-- The Gamma term of a tail element dominates its comparison weights. -/
theorem gamma_tail (T : TailFn even f) :
    Summable (fun j => Dcap j * coef f j ^ 2) ∧
    2 * π * (∑' j, Dcap j * coef f j ^ 2)
      ≤ ∫ r : ℝ, ‖FT f r‖ ^ 2 * gammaBracket r := by
  have par' := sine_parseval T.memLp T.supp
  have summ : Summable (fun j => Dcap j * coef f j ^ 2) := by
    refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) (par'.summable.mul_left 5)
    · exact mul_nonneg (le_trans (by norm_num) (dcap_floor j)) (sq_nonneg _)
    · exact mul_le_mul_of_nonneg_right (dcap_up j) (sq_nonneg _)
  refine ⟨summ, ?_⟩
  have pick : ∀ j : ℕ, ∃ B : ℝ, 64 ≤ B ∧
      (86 ≤ j → Dcap j ≤ gammaBracket (v j) - tf (v j) ^ 2 * pen (v j) B) := by
    intro j
    by_cases h : 86 ≤ j
    · obtain ⟨B, b1, b2⟩ := dcap_le j h
      exact ⟨B, b1, fun _ => b2⟩
    · exact ⟨64, le_rfl, fun h' => absurd h' h⟩
  choose B hB hD using pick
  set K : ℝ := S0 + CB * Imax - c0 with hK
  set Γ : ℝ := ∫ r : ℝ, ‖FT f r‖ ^ 2 * gammaBracket r with hΓ
  have finite : ∀ N, 2 * π * ((∑ j ∈ idx even N, Dcap j * coef f j ^ 2)
      - K * (normSq f - ∑ j ∈ idx even N, coef f j ^ 2)) ≤ Γ := by
    intro N
    set F := idx even N with hFd
    have step : ∀ M, 2 * π * ((∑ j ∈ F, coef f j ^ 2
          * (gM M (v j) - tf (v j) ^ 2 * pen (v j) (B j)))
        - K * (normSq f - ∑ j ∈ F, coef f j ^ 2)) ≤ Γ := by
      intro M
      obtain ⟨gi, low⟩ := gM_tail T M F (fun j hj => idx_mem hj) B hB
      refine low.trans (integral_mono gi T.gamma fun r => ?_)
      exact mul_le_mul_of_nonneg_left (gM_le M r) (sq_nonneg _)
    have lim : Tendsto (fun M => 2 * π * ((∑ j ∈ F, coef f j ^ 2
          * (gM M (v j) - tf (v j) ^ 2 * pen (v j) (B j)))
        - K * (normSq f - ∑ j ∈ F, coef f j ^ 2))) atTop
        (𝓝 (2 * π * ((∑ j ∈ F, coef f j ^ 2
          * (gammaBracket (v j) - tf (v j) ^ 2 * pen (v j) (B j)))
        - K * (normSq f - ∑ j ∈ F, coef f j ^ 2)))) :=
      ((tendsto_finsetSum _ fun j _ =>
        ((gM_lim (v j)).sub_const _).const_mul _).sub_const _).const_mul _
    have all := le_of_tendsto' lim step
    refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) (by positivity)) all
    refine sum_le_sum fun j hj => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hD j (idx_mem hj).1) (sq_nonneg _)
  have s1 : Tendsto (fun N => ∑ j ∈ idx even N, Dcap j * coef f j ^ 2) atTop
      (𝓝 (∑' j, Dcap j * coef f j ^ 2)) := by
    refine summ.hasSum.tendsto_sum_nat.congr fun N => ?_
    have h := sum_idx T Dcap N
    simp only [mul_comm (Dcap _)]
    exact h.symm
  have lim : Tendsto (fun N => 2 * π * ((∑ j ∈ idx even N, Dcap j * coef f j ^ 2)
      - K * (normSq f - ∑ j ∈ idx even N, coef f j ^ 2))) atTop
      (𝓝 (2 * π * (∑' j, Dcap j * coef f j ^ 2))) := by
    have h := (s1.sub (((sq_tendsto T).const_sub (normSq f)).const_mul K)).const_mul (2 * π)
    rwa [sub_self, mul_zero, sub_zero] at h
  exact le_of_tendsto' lim finite

lemma FT_pole (T : TailFn even f) : FT f (Complex.I / 2) = 0 := by
  have fc : MemLp (poleFn true) 2 volume := pole_memLp true
  have fs : MemLp (poleFn false) 2 volume := pole_memLp false
  have i1 : Integrable (fun x => f x * poleFn true x) := T.memLp.integrable_mul fc
  have i2 : Integrable (fun x => f x * poleFn false x) := T.memLp.integrable_mul fs
  have refl : ∀ (e : Bool) x, poleFn e (-x) = (if e then 1 else -1) * poleFn e x := by
    intro e x
    have hmem : -x ∈ Set.Icc (-a) a ↔ x ∈ Set.Icc (-a) a := by
      constructor <;> intro h <;> exact ⟨by linarith [h.2], by linarith [h.1]⟩
    unfold poleFn
    by_cases h : x ∈ Set.Icc (-a) a
    · rw [Set.indicator_of_mem (hmem.mpr h), Set.indicator_of_mem h]
      cases e
      · simp [neg_div, sinh_neg]
      · simp [neg_div, cosh_neg]
    · rw [Set.indicator_of_notMem (mt hmem.mp h), Set.indicator_of_notMem h, mul_zero]
  have z : ∀ e : Bool, ∫ x, f x * poleFn e x = 0 := by
    intro e
    by_cases he : e = even
    · rw [he]; exact T.pole
    · refine odd_integral _ fun x => ?_
      rw [T.parity, refl]
      have : (if even then (1:ℝ) else -1) * (if e then 1 else -1) = -1 := by
        revert he; cases e <;> cases even <;> simp
      linear_combination (f x * poleFn e x) * this
  have key : (fun u => (f u : ℂ) * Complex.exp (Complex.I * (Complex.I / 2) * (u:ℂ)))
      = fun u => (((f u * poleFn true u - f u * poleFn false u) : ℝ) : ℂ) := by
    funext u
    have ex : Complex.exp (Complex.I * (Complex.I / 2) * (u:ℂ)) = ((exp (-(u/2)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      linear_combination ((u:ℂ)/2) * Complex.I_sq
    rw [ex, ← Complex.ofReal_mul]
    congr 1
    by_cases hu : u ∈ Set.Icc (-a) a
    · unfold poleFn
      simp only [Set.indicator_of_mem hu, if_true, Bool.false_eq_true, if_false]
      rw [← mul_sub, cosh_sub_sinh]
    · rw [T.supp u hu]
      ring
  unfold FT
  rw [key, integral_complex_ofReal, integral_sub i1 i2, z, z, sub_zero, Complex.ofReal_zero]

/-- **Comparison inequality and floor on the whole tail.** -/
theorem tail_comparison (T : TailFn even f) :
    (∑' j, Dcap j * coef f j ^ 2)
        - (∑' n : ℕ, ArithmeticFunction.vonMangoldt n / √n * (2 * corr f (log n)))
      ≤ Wlit f ∧
    (51/200) * normSq f
      ≤ (∑' j, Dcap j * coef f j ^ 2)
        - (∑' n : ℕ, ArithmeticFunction.vonMangoldt n / √n * (2 * corr f (log n))) := by
  obtain ⟨summ, g⟩ := gamma_tail T
  constructor
  · unfold Wlit
    rw [FT_pole T, zero_mul, Complex.zero_re, mul_zero, zero_sub]
    have h : (∑' j, Dcap j * coef f j ^ 2)
        ≤ (1 / (2 * π)) * ∫ r : ℝ, ‖FT f r‖ ^ 2 * gammaBracket r := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), mul_comm]
      exact g
    linarith
  · have prime := (abs_le.mp (PrimeNorm.prime_term_bound T.memLp T.supp)).2
    have floor : (72/25) * normSq f ≤ ∑' j, Dcap j * coef f j ^ 2 :=
      hasSum_le (fun j => mul_le_mul_of_nonneg_right (dcap_floor j) (sq_nonneg _))
        ((sine_parseval T.memLp T.supp).mul_left _) summ.hasSum
    linarith

end CRALP.Tail

#print axioms CRALP.Tail.sine_parseval
#print axioms CRALP.Tail.gamma_tail
#print axioms CRALP.Tail.tail_comparison
