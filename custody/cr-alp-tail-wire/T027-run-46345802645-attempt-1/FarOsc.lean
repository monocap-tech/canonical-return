import FarSeries

/-! The square sum, over one parity past the cutoff, of
`(A + B log(j/J) + sum C_i cos(j theta_i)) / j`. The constant and logarithmic parts are summed
with their signs kept; the oscillating parts are bounded by summation by parts. The result is a
quadratic expression in `A`, `B`, `C` (record 123Y). -/

namespace CRALP.FarOsc

open Finset Filter Topology
open scoped Real BigOperators

/-! ## Summation by parts -/

lemma abel (g h c : ℕ → ℝ) (M : ℝ) (hP : ∀ n, |∑ k ∈ range n, c k| ≤ M)
    (hd : ∀ n, |g (n+1) - g n| ≤ h n - h (n+1)) (hg : ∀ n, |g n| ≤ h n) (N : ℕ) :
    |∑ n ∈ range N, g n * c n| ≤ M * h 0 := by
  have M0 : 0 ≤ M := le_trans (abs_nonneg _) (hP 0)
  have h0 : ∀ n, 0 ≤ h n := fun n => (abs_nonneg _).trans (hg n)
  have key : ∀ n, |∑ k ∈ range (n+1), g k * c k - g n * ∑ k ∈ range (n+1), c k|
      ≤ M * (h 0 - h n) := by
    intro n
    induction n with
    | zero => simp [Finset.sum_range_one]
    | succ n ih =>
      have e : ∑ k ∈ range (n+2), g k * c k - g (n+1) * ∑ k ∈ range (n+2), c k
          = (∑ k ∈ range (n+1), g k * c k - g n * ∑ k ∈ range (n+1), c k)
            - (g (n+1) - g n) * ∑ k ∈ range (n+1), c k := by
        rw [sum_range_succ (fun k => g k * c k) (n+1), sum_range_succ c (n+1)]
        ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      have s : |(g (n+1) - g n) * ∑ k ∈ range (n+1), c k| ≤ (h n - h (n+1)) * M := by
        rw [abs_mul]
        exact mul_le_mul (hd n) (hP _) (abs_nonneg _) ((abs_nonneg _).trans (hd n))
      have t : M * (h 0 - h n) + (h n - h (n+1)) * M = M * (h 0 - h (n+1)) := by ring
      linarith
  rcases N with _ | n
  · simp only [range_zero, sum_empty, abs_zero]
    exact mul_nonneg M0 (h0 0)
  have t := abs_add_le (∑ k ∈ range (n+1), g k * c k - g n * ∑ k ∈ range (n+1), c k)
    (g n * ∑ k ∈ range (n+1), c k)
  rw [sub_add_cancel] at t
  have u : |g n * ∑ k ∈ range (n+1), c k| ≤ h n * M := by
    rw [abs_mul]
    exact mul_le_mul (hg n) (hP _) (abs_nonneg _) (h0 n)
  have k := key n
  have e : M * (h 0 - h n) + h n * M = M * h 0 := by ring
  linarith

lemma cos_partial (x0 θ : ℝ) (hs : Real.sin θ ≠ 0) (N : ℕ) :
    |∑ n ∈ range N, Real.cos ((x0 + 2 * (n:ℝ)) * θ)| ≤ 1 / |Real.sin θ| := by
  have tel : ∀ M : ℕ, 2 * Real.sin θ * ∑ n ∈ range M, Real.cos ((x0 + 2 * (n:ℝ)) * θ)
      = Real.sin ((x0 + 2 * (M:ℝ) - 1) * θ) - Real.sin ((x0 - 1) * θ) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_range_succ, mul_add, ih]
      have e1 : (x0 + 2 * ((M+1 : ℕ):ℝ) - 1) * θ = (x0 + 2 * (M:ℝ)) * θ + θ := by
        push_cast
        ring
      have e2 : (x0 + 2 * (M:ℝ) - 1) * θ = (x0 + 2 * (M:ℝ)) * θ - θ := by ring
      rw [e1, e2, Real.sin_add, Real.sin_sub]
      ring
  have h := congrArg (fun z : ℝ => |z|) (tel N)
  simp only [abs_mul, abs_two] at h
  have b : |Real.sin ((x0 + 2 * (N:ℝ) - 1) * θ) - Real.sin ((x0 - 1) * θ)| ≤ 2 := by
    refine (abs_sub _ _).trans ?_
    have a := Real.abs_sin_le_one ((x0 + 2 * (N:ℝ) - 1) * θ)
    have c := Real.abs_sin_le_one ((x0 - 1) * θ)
    linarith
  rw [le_div_iff₀ (abs_pos.mpr hs)]
  nlinarith

/-! ## The three radial weights -/

variable (J : ℝ)

noncomputable def lg (t : ℝ) : ℝ := Real.log (t / J)

noncomputable def g1 (t : ℝ) : ℝ := 1 / t ^ 2
noncomputable def g2 (t : ℝ) : ℝ := lg J t / t ^ 2
noncomputable def g3 (t : ℝ) : ℝ := lg J t ^ 2 / t ^ 2
noncomputable def h2 (t : ℝ) : ℝ := (lg J t + 1) / t ^ 2
noncomputable def h3 (t : ℝ) : ℝ := (lg J t + 1) ^ 2 / t ^ 2
noncomputable def G1 (t : ℝ) : ℝ := -(1 / t)
noncomputable def G2 (t : ℝ) : ℝ := -((lg J t + 1) / t)
noncomputable def G3 (t : ℝ) : ℝ := -((lg J t ^ 2 + 2 * lg J t + 2) / t)

variable (J0 : 0 < J)
include J0

lemma lg_deriv (t : ℝ) (ht : 0 < t) : HasDerivAt (lg J) (1 / t) t := by
  have h := ((hasDerivAt_id t).div_const J).log (div_ne_zero ht.ne' J0.ne')
  refine h.congr_deriv ?_
  simp only [id_eq]
  have := ht.ne'
  have := J0.ne'
  field_simp

lemma lg_nonneg (t : ℝ) (ht : J ≤ t) : 0 ≤ lg J t :=
  Real.log_nonneg ((one_le_div J0).mpr ht)

lemma G1_deriv (t : ℝ) (ht : 0 < t) : HasDerivAt G1 (g1 t) t := by
  have h := ((hasDerivAt_id t).inv ht.ne').neg
  have e : (G1 : ℝ → ℝ) = fun u => -((id u)⁻¹) := by
    funext u
    simp [G1]
  rw [e]
  refine h.congr_deriv ?_
  unfold g1
  simp only [id_eq]
  have := ht.ne'
  field_simp

lemma G2_deriv (t : ℝ) (ht : 0 < t) : HasDerivAt (G2 J) (g2 J t) t := by
  have h := (((lg_deriv J J0 t ht).add_const 1).div (hasDerivAt_id t) ht.ne').neg
  refine h.congr_deriv ?_
  unfold g2
  simp only [id_eq]
  have := ht.ne'
  field_simp
  ring

lemma G3_deriv (t : ℝ) (ht : 0 < t) : HasDerivAt (G3 J) (g3 J t) t := by
  have l := lg_deriv J J0 t ht
  have h := ((((l.pow 2).add (l.const_mul 2)).add_const 2).div (hasDerivAt_id t) ht.ne').neg
  refine h.congr_deriv ?_
  unfold g3
  simp only [id_eq, Pi.add_apply, Pi.pow_apply]
  have := ht.ne'
  field_simp
  push_cast
  ring

/-- A function with nonpositive derivative at every point past `J` is antitone there. -/
lemma anti_of (f f' : ℝ → ℝ) (hf : ∀ t, J ≤ t → HasDerivAt f (f' t) t)
    (h : ∀ t, J ≤ t → f' t ≤ 0) : AntitoneOn f (Set.Ici J) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici J) ?_ ?_ ?_
  · exact fun t ht => (hf t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    exact (hf t (le_of_lt ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    rw [(hf t (le_of_lt ht)).deriv]
    exact h t (le_of_lt ht)

lemma frac_anti (N N' : ℝ → ℝ) (hN : ∀ t, J ≤ t → HasDerivAt N (N' t / t) t)
    (h : ∀ t, J ≤ t → N' t ≤ 2 * N t) :
    AntitoneOn (fun t => N t / t ^ 2) (Set.Ici J) := by
  refine anti_of J J0 _ (fun t => (N' t - 2 * N t) / t ^ 3) (fun t ht => ?_) (fun t ht => ?_)
  · have t0 : 0 < t := lt_of_lt_of_le J0 ht
    have d := (hN t ht).div (hasDerivAt_pow 2 t) (pow_ne_zero 2 t0.ne')
    refine d.congr_deriv ?_
    have := t0.ne'
    push_cast
    field_simp
  · have t0 : 0 < t := lt_of_lt_of_le J0 ht
    refine div_nonpos_of_nonpos_of_nonneg ?_ (pow_pos t0 3).le
    have := h t ht
    linarith

/-- `h - g` and `h + g` antitone: `h` dominates the variation of `g`. -/
def Dom2 (g h : ℝ → ℝ) : Prop :=
  AntitoneOn (fun t => h t - g t) (Set.Ici J) ∧ AntitoneOn (fun t => h t + g t) (Set.Ici J)

lemma dom1 : Dom2 J g1 g1 := by
  refine ⟨?_, ?_⟩
  · intro x _ y _ _
    simp
  · have h := frac_anti J J0 (fun _ => 2) (fun _ => 0)
      (fun t _ => by
        rw [zero_div]
        exact hasDerivAt_const t (2:ℝ))
      (fun _ _ => by norm_num)
    refine h.congr fun t _ => ?_
    unfold g1
    ring

lemma dom2 : Dom2 J (g2 J) (h2 J) := by
  have tp : ∀ t, J ≤ t → 0 < t := fun t ht => lt_of_lt_of_le J0 ht
  refine ⟨?_, ?_⟩
  · have h := frac_anti J J0 (fun _ => 1) (fun _ => 0)
      (fun t _ => by
        rw [zero_div]
        exact hasDerivAt_const t (1:ℝ))
      (fun _ _ => by norm_num)
    refine h.congr fun t _ => ?_
    unfold g2 h2
    ring
  · have h := frac_anti J J0 (fun t => 2 * lg J t + 1) (fun _ => 2)
      (fun t ht => by
        refine (((lg_deriv J J0 t (tp t ht)).const_mul 2).add_const 1).congr_deriv ?_
        ring)
      (fun t ht => by
        have := lg_nonneg J J0 t ht
        linarith)
    refine h.congr fun t _ => ?_
    unfold g2 h2
    ring

lemma dom3 : Dom2 J (g3 J) (h3 J) := by
  have tp : ∀ t, J ≤ t → 0 < t := fun t ht => lt_of_lt_of_le J0 ht
  refine ⟨?_, ?_⟩
  · have h := frac_anti J J0 (fun t => 2 * lg J t + 1) (fun _ => 2)
      (fun t ht => by
        refine (((lg_deriv J J0 t (tp t ht)).const_mul 2).add_const 1).congr_deriv ?_
        ring)
      (fun t ht => by
        have := lg_nonneg J J0 t ht
        linarith)
    refine h.congr fun t _ => ?_
    unfold g3 h3
    ring
  · have h := frac_anti J J0 (fun t => 2 * lg J t ^ 2 + 2 * lg J t + 1)
      (fun t => 4 * lg J t + 2)
      (fun t ht => by
        have l := lg_deriv J J0 t (tp t ht)
        refine ((((l.pow 2).const_mul 2).add (l.const_mul 2)).add_const 1).congr_deriv ?_
        push_cast
        ring)
      (fun t ht => by
        have := sq_nonneg (lg J t)
        linarith)
    refine h.congr fun t _ => ?_
    unfold g3 h3
    ring

omit J0

/-! ## Sampling at `J + 2, J + 4, ...` -/

noncomputable def xs (n : ℕ) : ℝ := J + 2 + 2 * (n:ℝ)

lemma xs_ge (n : ℕ) : J ≤ xs J n := by
  unfold xs
  have : (0:ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma xs_succ (n : ℕ) : xs J (n+1) = xs J n + 2 := by
  unfold xs
  push_cast
  ring

lemma step_bounds (g h : ℝ → ℝ) (hd : Dom2 J g h) {x y : ℝ} (hx : J ≤ x) (hxy : x ≤ y) :
    |g y - g x| ≤ h x - h y := by
  have hy : J ≤ y := le_trans hx hxy
  have a := hd.1 hx hy hxy
  have b := hd.2 hx hy hxy
  simp only at a b
  rw [abs_le]
  constructor <;> linarith

include J0

/-- The sample sum differs from half the integral by at most the variation. -/
lemma sample (g h G : ℝ → ℝ) (hd : Dom2 J g h) (hG : ∀ t, 0 < t → HasDerivAt G (g t) t)
    (h0 : ∀ t, J ≤ t → 0 ≤ h t) (M : ℕ) :
    |∑ n ∈ range M, g (xs J n) - (G (J + 2 * (M:ℝ)) - G J) / 2| ≤ h J := by
  have cell : ∀ n : ℕ, |g (xs J n) - (G (J + 2 * ((n+1 : ℕ):ℝ)) - G (J + 2 * (n:ℝ))) / 2|
      ≤ h (J + 2 * (n:ℝ)) - h (J + 2 * ((n+1 : ℕ):ℝ)) := by
    intro n
    set s : ℝ := J + 2 * (n:ℝ) with hs
    have e1 : J + 2 * ((n+1 : ℕ):ℝ) = s + 2 := by
      rw [hs]
      push_cast
      ring
    have e2 : xs J n = s + 2 := by
      rw [hs]
      unfold xs
      ring
    have sJ : J ≤ s := by
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      rw [hs]
      linarith
    have lt : s < s + 2 := by linarith
    have hc : ContinuousOn G (Set.Icc s (s+2)) := fun u hu =>
      (hG u (lt_of_lt_of_le J0 (le_trans sJ hu.1))).continuousAt.continuousWithinAt
    obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope G g lt hc
      (fun u hu => hG u (lt_of_lt_of_le J0 (le_trans sJ hu.1.le)))
    have two : s + 2 - s = 2 := by ring
    rw [two] at hc2
    rw [e1, e2, ← hc2]
    have cJ : J ≤ c := le_trans sJ hc1.1.le
    have a := step_bounds J g h hd cJ hc1.2.le
    have mono : h c ≤ h s := by
      have p := hd.1 sJ cJ hc1.1.le
      have q := hd.2 sJ cJ hc1.1.le
      simp only at p q
      linarith
    linarith
  have tel : ∑ n ∈ range M, (G (J + 2 * ((n+1 : ℕ):ℝ)) - G (J + 2 * (n:ℝ))) / 2
      = (G (J + 2 * (M:ℝ)) - G J) / 2 := by
    rw [← sum_div, sum_range_sub (fun n : ℕ => G (J + 2 * (n:ℝ)))]
    simp
  have tel2 : ∑ n ∈ range M, (h (J + 2 * (n:ℝ)) - h (J + 2 * ((n+1 : ℕ):ℝ)))
      = h J - h (J + 2 * (M:ℝ)) := by
    rw [sum_range_sub' (fun n : ℕ => h (J + 2 * (n:ℝ)))]
    simp
  rw [← tel, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun n _ => cell n).trans ?_)
  rw [tel2]
  have : (0:ℝ) ≤ M := Nat.cast_nonneg M
  have := h0 (J + 2 * (M:ℝ)) (by linarith)
  linarith

/-- The constant and logarithmic part. -/
lemma radial (A B : ℝ) (N : ℕ) :
    ∑ n ∈ range N, ((A + B * lg J (xs J n)) / xs J n) ^ 2
      ≤ (A ^ 2 + 2 * A * B + 2 * B ^ 2) / (2 * J) + (|A| + |B|) ^ 2 / J ^ 2 := by
  have tp : ∀ t, J ≤ t → 0 < t := fun t ht => lt_of_lt_of_le J0 ht
  have h1J : g1 J = 1 / J ^ 2 := rfl
  have lJ : lg J J = 0 := by
    unfold lg
    rw [div_self J0.ne', Real.log_one]
  have h2J : h2 J J = 1 / J ^ 2 := by
    unfold h2
    rw [lJ, zero_add]
  have h3J : h3 J J = 1 / J ^ 2 := by
    unfold h3
    rw [lJ, zero_add, one_pow]
  set Y : ℕ → ℝ := fun M => J + 2 * (M:ℝ) with hY
  set err : ℕ → ℝ := fun M => A ^ 2 * (G1 (Y M) / 2) + 2 * A * B * (G2 J (Y M) / 2)
    + B ^ 2 * (G3 J (Y M) / 2) with herr
  have each : ∀ M, N ≤ M → ∑ n ∈ range N, ((A + B * lg J (xs J n)) / xs J n) ^ 2
      ≤ (A ^ 2 + 2 * A * B + 2 * B ^ 2) / (2 * J) + (|A| + |B|) ^ 2 / J ^ 2 + err M := by
    intro M hM
    refine (sum_le_sum_of_subset_of_nonneg (range_mono hM) (fun _ _ _ => sq_nonneg _)).trans ?_
    have split : ∑ n ∈ range M, ((A + B * lg J (xs J n)) / xs J n) ^ 2
        = A ^ 2 * (∑ n ∈ range M, g1 (xs J n)) + 2 * A * B * (∑ n ∈ range M, g2 J (xs J n))
          + B ^ 2 * (∑ n ∈ range M, g3 J (xs J n)) := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun n _ => ?_
      unfold g1 g2 g3
      ring
    have s1 := sample J J0 g1 g1 G1 (dom1 J J0) (G1_deriv J J0)
      (fun t _ => by unfold g1; positivity) M
    have s2 := sample J J0 (g2 J) (h2 J) (G2 J) (dom2 J J0) (G2_deriv J J0)
      (fun t ht => by
        unfold h2
        exact div_nonneg (by linarith [lg_nonneg J J0 t ht]) (sq_nonneg _)) M
    have s3 := sample J J0 (g3 J) (h3 J) (G3 J) (dom3 J J0) (G3_deriv J J0)
      (fun t _ => by unfold h3; positivity) M
    rw [h1J] at s1
    rw [h2J] at s2
    rw [h3J] at s3
    have v1 : G1 J = -(1 / J) := rfl
    have v2 : G2 J J = -(1 / J) := by
      unfold G2
      rw [lJ, zero_add]
    have v3 : G3 J J = -(2 / J) := by
      unfold G3
      rw [lJ]
      ring
    rw [v1] at s1
    rw [v2] at s2
    rw [v3] at s3
    set S1 := ∑ n ∈ range M, g1 (xs J n)
    set S2 := ∑ n ∈ range M, g2 J (xs J n)
    set S3 := ∑ n ∈ range M, g3 J (xs J n)
    set d1 := S1 - (G1 (Y M) - -(1 / J)) / 2 with hd1
    set d2 := S2 - (G2 J (Y M) - -(1 / J)) / 2 with hd2
    set d3 := S3 - (G3 J (Y M) - -(2 / J)) / 2 with hd3
    have total : A ^ 2 * S1 + 2 * A * B * S2 + B ^ 2 * S3
        = (A ^ 2 + 2 * A * B + 2 * B ^ 2) / (2 * J)
          + (A ^ 2 * d1 + 2 * A * B * d2 + B ^ 2 * d3) + err M := by
      rw [hd1, hd2, hd3, herr]
      have := J0.ne'
      field_simp
      ring
    have b1 : A ^ 2 * d1 ≤ |A| ^ 2 * (1 / J ^ 2) := by
      rw [sq_abs]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans s1) (sq_nonneg _)
    have b2 : 2 * A * B * d2 ≤ 2 * |A| * |B| * (1 / J ^ 2) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left s2 (by positivity)
    have b3 : B ^ 2 * d3 ≤ |B| ^ 2 * (1 / J ^ 2) := by
      rw [sq_abs]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans s3) (sq_nonneg _)
    have sum3 : (|A| + |B|) ^ 2 / J ^ 2
        = |A| ^ 2 * (1 / J ^ 2) + 2 * |A| * |B| * (1 / J ^ 2) + |B| ^ 2 * (1 / J ^ 2) := by
      ring
    rw [split, total, sum3]
    linarith
  have lim : Tendsto err atTop (𝓝 0) := by
    have Ytop : Tendsto (fun M => Y M / J) atTop atTop := by
      refine Tendsto.atTop_div_const J0 (tendsto_atTop_add_const_left _ J ?_)
      exact tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
    have base : ∀ k : ℕ, Tendsto (fun M => lg J (Y M) ^ k / Y M) atTop (𝓝 0) := by
      intro k
      have h := (Real.tendsto_pow_log_div_mul_add_atTop J 0 k J0.ne').comp Ytop
      refine h.congr fun M => ?_
      simp only [Function.comp_apply, add_zero]
      unfold lg
      rw [mul_div_cancel₀ _ J0.ne']
    have t1 : Tendsto (fun M => G1 (Y M)) atTop (𝓝 0) := by
      have h := (base 0).neg
      rw [neg_zero] at h
      refine h.congr fun M => ?_
      unfold G1
      rw [pow_zero]
    have t2 : Tendsto (fun M => G2 J (Y M)) atTop (𝓝 0) := by
      have h := ((base 1).add (base 0)).neg
      rw [add_zero, neg_zero] at h
      refine h.congr fun M => ?_
      unfold G2
      ring
    have t3 : Tendsto (fun M => G3 J (Y M)) atTop (𝓝 0) := by
      have h := (((base 2).add ((base 1).const_mul 2)).add ((base 0).const_mul 2)).neg
      rw [mul_zero, add_zero, add_zero, neg_zero] at h
      refine h.congr fun M => ?_
      unfold G3
      ring
    have h := (((t1.div_const 2).const_mul (A ^ 2)).add
      ((t2.div_const 2).const_mul (2 * A * B))).add ((t3.div_const 2).const_mul (B ^ 2))
    simpa using h
  have h := lim.const_add
    ((A ^ 2 + 2 * A * B + 2 * B ^ 2) / (2 * J) + (|A| + |B|) ^ 2 / J ^ 2)
  rw [add_zero] at h
  exact ge_of_tendsto h (eventually_atTop.mpr ⟨N, each⟩)

/-- A weight dominated by its variation, against a cosine. -/
lemma osc (g h : ℝ → ℝ) (hd : Dom2 J g h) (hg : ∀ t, J ≤ t → |g t| ≤ h t)
    (hJ : h (xs J 0) ≤ 1 / J ^ 2) (θ : ℝ) (hs : Real.sin θ ≠ 0) (N : ℕ) :
    |∑ n ∈ range N, g (xs J n) * Real.cos (xs J n * θ)| ≤ 1 / (J ^ 2 * |Real.sin θ|) := by
  have h' := abel (fun n => g (xs J n)) (fun n => h (xs J n))
    (fun n => Real.cos (xs J n * θ)) (1 / |Real.sin θ|)
    (fun n => cos_partial (J+2) θ hs n)
    (fun n => step_bounds J g h hd (xs_ge J n) (by rw [xs_succ]; linarith))
    (fun n => hg _ (xs_ge J n)) N
  refine h'.trans ((mul_le_mul_of_nonneg_left hJ
    (one_div_nonneg.mpr (abs_nonneg _))).trans (le_of_eq ?_))
  rw [one_div_mul_one_div, mul_comm]

lemma osc1 (θ : ℝ) (hs : Real.sin θ ≠ 0) (N : ℕ) :
    |∑ n ∈ range N, g1 (xs J n) * Real.cos (xs J n * θ)| ≤ 1 / (J ^ 2 * |Real.sin θ|) := by
  refine osc J J0 g1 g1 (dom1 J J0) (fun t _ => ?_) ?_ θ hs N
  · unfold g1
    rw [abs_of_nonneg (by positivity)]
  · unfold g1
    exact one_div_le_one_div_of_le (pow_pos J0 2)
      (pow_le_pow_left₀ J0.le (xs_ge J 0) 2)

lemma osc2 (θ : ℝ) (hs : Real.sin θ ≠ 0) (N : ℕ) :
    |∑ n ∈ range N, g2 J (xs J n) * Real.cos (xs J n * θ)| ≤ 1 / (J ^ 2 * |Real.sin θ|) := by
  refine osc J J0 (g2 J) (h2 J) (dom2 J J0) (fun t ht => ?_) ?_ θ hs N
  · have l := lg_nonneg J J0 t ht
    unfold g2 h2
    rw [abs_of_nonneg (div_nonneg l (sq_nonneg _))]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  · have x0 := xs_ge J 0
    have mono : h2 J (xs J 0) ≤ h2 J J := by
      have d := dom2 J J0
      have p := d.1 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr x0) x0
      have q := d.2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr x0) x0
      simp only at p q
      linarith
    refine mono.trans (le_of_eq ?_)
    unfold h2 lg
    rw [div_self J0.ne', Real.log_one, zero_add]

lemma inv_sq_sum (N : ℕ) : ∑ n ∈ range N, g1 (xs J n) ≤ 1 / (2 * J) := by
  have each : ∀ n : ℕ, g1 (xs J n)
      ≤ (1 / (J + 2 * (n:ℝ)) - 1 / (J + 2 * ((n+1 : ℕ):ℝ))) / 2 := by
    intro n
    have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    set s : ℝ := J + 2 * (n:ℝ) with hs
    have s0 : 0 < s := by
      rw [hs]
      linarith
    have e1 : J + 2 * ((n+1 : ℕ):ℝ) = s + 2 := by
      rw [hs]
      push_cast
      ring
    have e2 : xs J n = s + 2 := by
      rw [hs]
      unfold xs
      ring
    rw [e1, e2]
    have e : (1 / s - 1 / (s+2)) / 2 = 1 / (s * (s+2)) := by
      have := s0.ne'
      have : s + 2 ≠ 0 := by linarith
      field_simp
      ring
    rw [e]
    unfold g1
    refine one_div_le_one_div_of_le (mul_pos s0 (by linarith)) ?_
    nlinarith
  refine (sum_le_sum fun n _ => each n).trans ?_
  rw [← sum_div, sum_range_sub' (fun n : ℕ => 1 / (J + 2 * (n:ℝ)))]
  have : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have p : 0 ≤ 1 / (J + 2 * (N:ℝ)) := one_div_nonneg.mpr (by linarith)
  have e : 1 / (2 * J) = (1 / J) / 2 := by
    have := J0.ne'
    field_simp
  rw [e]
  refine div_le_div_of_nonneg_right ?_ two_pos.le
  simp only [Nat.cast_zero, mul_zero, add_zero]
  linarith

omit J0

/-! ## The quadratic expression -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The cosine-cosine kernel. -/
noncomputable def kern (θ : ι → ℝ) (i k : ι) : ℝ :=
  if i = k then (1 / (2 * J) + 1 / (J ^ 2 * |Real.sin (2 * θ i)|)) / 2
  else (1 / (J ^ 2 * |Real.sin (θ i - θ k)|) + 1 / (J ^ 2 * |Real.sin (θ i + θ k)|)) / 2

noncomputable def Qlead (θ : ι → ℝ) (A B : ℝ) (C : ι → ℝ) : ℝ :=
  (A ^ 2 + 2 * A * B + 2 * B ^ 2) / (2 * J) + (|A| + |B|) ^ 2 / J ^ 2
    + (∑ i, 2 * |C i| * (|A| + |B|) / (J ^ 2 * |Real.sin (θ i)|))
    + ∑ i, ∑ k, |C i| * |C k| * kern J θ i k

structure Regular (θ : ι → ℝ) : Prop where
  one : ∀ i, Real.sin (θ i) ≠ 0
  two : ∀ i, Real.sin (2 * θ i) ≠ 0
  dif : ∀ i k, i ≠ k → Real.sin (θ i - θ k) ≠ 0
  add : ∀ i k, i ≠ k → Real.sin (θ i + θ k) ≠ 0

include J0

lemma pair (θ : ι → ℝ) (hθ : Regular θ) (i k : ι) (N : ℕ) :
    |∑ n ∈ range N, g1 (xs J n) * (Real.cos (xs J n * θ i) * Real.cos (xs J n * θ k))|
      ≤ kern J θ i k := by
  unfold kern
  split_ifs with h
  · subst h
    have e : ∑ n ∈ range N, g1 (xs J n)
          * (Real.cos (xs J n * θ i) * Real.cos (xs J n * θ i))
        = ((∑ n ∈ range N, g1 (xs J n))
            + ∑ n ∈ range N, g1 (xs J n) * Real.cos (xs J n * (2 * θ i))) / 2 := by
      rw [← sum_add_distrib, sum_div]
      refine sum_congr rfl fun n _ => ?_
      have c := Real.cos_two_mul (xs J n * θ i)
      rw [show xs J n * (2 * θ i) = 2 * (xs J n * θ i) by ring, c]
      ring
    have s0 : 0 ≤ ∑ n ∈ range N, g1 (xs J n) :=
      sum_nonneg fun n _ => by unfold g1; positivity
    have s1 := inv_sq_sum J J0 N
    have s2 := osc1 J J0 (2 * θ i) (hθ.two i) N
    rw [e, abs_div, abs_two]
    refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ?_ s2)) two_pos.le
    rw [abs_of_nonneg s0]
    exact s1
  · have e : ∑ n ∈ range N, g1 (xs J n)
          * (Real.cos (xs J n * θ i) * Real.cos (xs J n * θ k))
        = ((∑ n ∈ range N, g1 (xs J n) * Real.cos (xs J n * (θ i - θ k)))
            + ∑ n ∈ range N, g1 (xs J n) * Real.cos (xs J n * (θ i + θ k))) / 2 := by
      rw [← sum_add_distrib, sum_div]
      refine sum_congr rfl fun n _ => ?_
      rw [mul_sub, mul_add, Real.cos_sub, Real.cos_add]
      ring
    rw [e, abs_div, abs_two]
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans
      (add_le_add (osc1 J J0 _ (hθ.dif i k h) N) (osc1 J J0 _ (hθ.add i k h) N))) two_pos.le

theorem lead_bound (θ : ι → ℝ) (hθ : Regular θ) (A B : ℝ) (C : ι → ℝ) (N : ℕ) :
    ∑ n ∈ range N, ((A + B * Real.log (xs J n / J) + ∑ i, C i * Real.cos (xs J n * θ i))
        / xs J n) ^ 2 ≤ Qlead J θ A B C := by
  have split : ∀ n, ((A + B * Real.log (xs J n / J) + ∑ i, C i * Real.cos (xs J n * θ i))
        / xs J n) ^ 2
      = ((A + B * lg J (xs J n)) / xs J n) ^ 2
        + (∑ i, 2 * C i * (A * (g1 (xs J n) * Real.cos (xs J n * θ i))
              + B * (g2 J (xs J n) * Real.cos (xs J n * θ i))))
        + ∑ i, ∑ k, C i * C k
            * (g1 (xs J n) * (Real.cos (xs J n * θ i) * Real.cos (xs J n * θ k))) := by
    intro n
    set x := xs J n with hx
    set S := ∑ i, C i * Real.cos (x * θ i) with hS
    have lin : ∑ i, 2 * C i * (A * (g1 x * Real.cos (x * θ i))
          + B * (g2 J x * Real.cos (x * θ i)))
        = 2 * (A * g1 x + B * g2 J x) * S := by
      rw [hS, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    have quad : ∑ i, ∑ k, C i * C k * (g1 x * (Real.cos (x * θ i) * Real.cos (x * θ k)))
        = g1 x * (S * S) := by
      rw [hS, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by ring
    rw [lin, quad]
    unfold g1 g2 lg
    ring
  rw [sum_congr rfl fun n _ => split n, sum_add_distrib, sum_add_distrib]
  unfold Qlead
  refine add_le_add (add_le_add (radial J J0 A B N) ?_) ?_
  · rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_two]
    have a1 := osc1 J J0 (θ i) (hθ.one i) N
    have a2 := osc2 J J0 (θ i) (hθ.one i) N
    have b : |A * (∑ n ∈ range N, g1 (xs J n) * Real.cos (xs J n * θ i))
          + B * ∑ n ∈ range N, g2 J (xs J n) * Real.cos (xs J n * θ i)|
        ≤ (|A| + |B|) * (1 / (J ^ 2 * |Real.sin (θ i)|)) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left a1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left a2 (abs_nonneg _))
    refine (mul_le_mul_of_nonneg_left b (by positivity)).trans (le_of_eq ?_)
    ring
  · rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun k _ => ?_
    rw [← mul_sum]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (pair J J0 θ hθ i k N)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))

end CRALP.FarOsc

#print axioms CRALP.FarOsc.abel
#print axioms CRALP.FarOsc.radial
#print axioms CRALP.FarOsc.lead_bound
