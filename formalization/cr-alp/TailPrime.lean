import PrimeNorm

/-!
# The prime term as a bounded bilinear form

`PrimeNorm.prime_term_bound` bounds the prime term of the literal form, a quadratic form in a
window function, by `21/8` times the squared norm. Here the same bound is proved for the
symmetric bilinear form behind it:

  `|primeB f g| ≤ 21/8 · √(normSq f) · √(normSq g)`

for every pair of square-integrable functions on the window `[-11/10, 11/10]`. In any
orthonormal sine basis this is the operator bound `‖P x‖ ≤ 21/8 ‖x‖` that the tail estimates of
CR-ALP-049 and its successors use for the prime part outside the trial band.
-/

namespace CRALP.TailPrime

open MeasureTheory CRALP.Assembly CRALP.PrimeNorm

/-- The cross correlation of two functions. -/
noncomputable def corr2 (f g : ℝ → ℝ) (u : ℝ) : ℝ := ∫ x : ℝ, f x * g (x - u)

/-- The prime weight `Λ(n)/√n`. -/
noncomputable def wn (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n / Real.sqrt n

/-- The prime term of the literal form as a symmetric bilinear form. -/
noncomputable def primeB (f g : ℝ → ℝ) : ℝ :=
  ∑' n : ℕ, wn n * (corr2 f g (Real.log n) + corr2 g f (Real.log n))

/-- A square-integrable function supported in the window. -/
def Win (f : ℝ → ℝ) : Prop := MemLp f 2 volume ∧ ∀ x, x ∉ Set.Icc (-a) a → f x = 0

lemma Win.add {f g : ℝ → ℝ} (hf : Win f) (hg : Win g) : Win (fun x => f x + g x) :=
  ⟨hf.1.add hg.1, fun x hx => by show f x + g x = 0; rw [hf.2 x hx, hg.2 x hx, add_zero]⟩

lemma Win.sub {f g : ℝ → ℝ} (hf : Win f) (hg : Win g) : Win (fun x => f x - g x) :=
  ⟨hf.1.sub hg.1, fun x hx => by show f x - g x = 0; rw [hf.2 x hx, hg.2 x hx, sub_zero]⟩

lemma Win.smul {f : ℝ → ℝ} (hf : Win f) (t : ℝ) : Win (fun x => t * f x) :=
  ⟨hf.1.const_mul t, fun x hx => by show t * f x = 0; rw [hf.2 x hx, mul_zero]⟩

/-! ## Integrability -/

lemma prod_integrable {f g : ℝ → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (u : ℝ) :
    Integrable (fun x => f x * g (x - u)) := by
  have hgu : MemLp (fun x => g (x - u)) 2 volume :=
    hg.comp_measurePreserving (measurePreserving_sub_right volume u)
  refine Integrable.mono' ((hf.integrable_sq.add hgu.integrable_sq).div_const 2)
    (hf.aestronglyMeasurable.mul hgu.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  show ‖f x * g (x - u)‖ ≤ (f x ^ 2 + g (x - u) ^ 2) / 2
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_abs (f x), sq_abs (g (x - u)), sq_nonneg (|f x| - |g (x - u)|)]

lemma sq_integrable {f : ℝ → ℝ} (hf : MemLp f 2 volume) : Integrable (fun x => f x ^ 2) :=
  hf.integrable_sq

/-! ## Polarization of the correlation -/

lemma corr_add_sub {f g : ℝ → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (u : ℝ) :
    corr (fun x => f x + g x) u - corr (fun x => f x - g x) u
      = 2 * (corr2 f g u + corr2 g f u) := by
  have i1 := prod_integrable hf hg u
  have i2 := prod_integrable hg hf u
  have i12 : Integrable (fun x => f x * g (x - u) + g x * f (x - u)) := i1.add i2
  have j2 : Integrable (fun x => 2 * (f x * g (x - u) + g x * f (x - u))) := i12.const_mul 2
  have jA : Integrable (fun x => (f x - g x) * (f (x - u) - g (x - u))) :=
    prod_integrable (hf.sub hg) (hf.sub hg) u
  show (∫ x, (f x + g x) * (f (x - u) + g (x - u))) - (∫ x, (f x - g x) * (f (x - u) - g (x - u)))
    = 2 * ((∫ x, f x * g (x - u)) + ∫ x, g x * f (x - u))
  have e : (fun x => (f x + g x) * (f (x - u) + g (x - u)))
      = fun x => (f x - g x) * (f (x - u) - g (x - u)) + 2 * (f x * g (x - u) + g x * f (x - u)) := by
    funext x
    ring
  rw [e, integral_add jA j2, integral_const_mul, integral_add i1 i2]
  ring

lemma corr2_far {f g : ℝ → ℝ} (hf : ∀ x, x ∉ Set.Icc (-a) a → f x = 0)
    (hg : ∀ x, x ∉ Set.Icc (-a) a → g x = 0) {n : ℕ} (hn : 10 ≤ n) :
    corr2 f g (Real.log n) = 0 := by
  have h10 : (2.2 : ℝ) < Real.log n := by
    have h1 : Real.log 10 ≤ Real.log n :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have h2 : Real.log 10 = Real.log 2 + Real.log 5 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have := Real.log_two_gt_d9
    have := log5.1
    norm_num at this ⊢
    linarith
  have z : ∀ x, f x * g (x - Real.log n) = 0 := by
    intro x
    by_cases h1 : x ∈ Set.Icc (-a) a
    · have h2 : x - Real.log n ∉ Set.Icc (-a) a := by
        intro h2
        have u := h1.2
        have v := h2.1
        unfold a at u v
        linarith
      rw [hg _ h2, mul_zero]
    · rw [hf _ h1, zero_mul]
  unfold corr2
  simp only [z, integral_zero]

lemma wn_zero_low {n : ℕ} (hn : n ∉ S) (h : n < 10) : wn n = 0 := by
  have hv : ArithmeticFunction.vonMangoldt n = 0 := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hn
    have : n = 0 ∨ n = 1 ∨ n = 6 := by omega
    rcases this with rfl | rfl | rfl
    · simp
    · simp
    · exact vonMangoldt_six
  unfold wn
  rw [hv, zero_div]

lemma primeB_eq {f g : ℝ → ℝ} (hf : Win f) (hg : Win g) :
    primeB f g = ∑ n ∈ S, wn n * (corr2 f g (Real.log n) + corr2 g f (Real.log n)) := by
  unfold primeB
  refine tsum_eq_sum fun n hn => ?_
  rcases lt_or_ge n 10 with h | h
  · rw [wn_zero_low hn h, zero_mul]
  · rw [corr2_far hf.2 hg.2 h, corr2_far hg.2 hf.2 h, add_zero, mul_zero]

lemma quad_eq {f : ℝ → ℝ} (hf : Win f) :
    ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / Real.sqrt n * (2 * corr f (Real.log n))
      = ∑ n ∈ S, wn n * (2 * corr f (Real.log n)) := by
  refine tsum_eq_sum fun n hn => ?_
  rcases lt_or_ge n 10 with h | h
  · have := wn_zero_low hn h
    unfold wn at this
    rw [this, zero_mul]
  · rw [corr_far hf.2 h, mul_zero, mul_zero]

/-! ## The bilinear bound -/

lemma normSq_parallel {f g : ℝ → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    normSq (fun x => f x + g x) + normSq (fun x => f x - g x) = 2 * normSq f + 2 * normSq g := by
  have i1 := sq_integrable hf
  have i2 := sq_integrable hg
  have i3 : Integrable (fun x => f x * g x) := by
    have := prod_integrable hf hg 0
    simpa using this
  have j12 : Integrable (fun x => f x ^ 2 + g x ^ 2) := i1.add i2
  have j3 : Integrable (fun x => 2 * (f x * g x)) := i3.const_mul 2
  show (∫ x, (f x + g x) ^ 2) + (∫ x, (f x - g x) ^ 2) = 2 * (∫ x, f x ^ 2) + 2 * ∫ x, g x ^ 2
  have e1 : (fun x => (f x + g x) ^ 2) = fun x => (f x ^ 2 + g x ^ 2) + 2 * (f x * g x) := by
    funext x; ring
  have e2 : (fun x => (f x - g x) ^ 2) = fun x => (f x ^ 2 + g x ^ 2) - 2 * (f x * g x) := by
    funext x; ring
  rw [e1, e2, integral_add j12 j3, integral_sub j12 j3, integral_add i1 i2, integral_const_mul]
  ring

lemma normSq_nonneg (f : ℝ → ℝ) : 0 ≤ normSq f := integral_nonneg fun x => sq_nonneg _

lemma primeB_le_sum {f g : ℝ → ℝ} (hf : Win f) (hg : Win g) :
    |primeB f g| ≤ 21 / 16 * (normSq f + normSq g) := by
  have hp := Win.add hf hg
  have hm := Win.sub hf hg
  have bp := prime_term_bound hp.1 hp.2
  have bm := prime_term_bound hm.1 hm.2
  rw [quad_eq hp] at bp
  rw [quad_eq hm] at bm
  have pol : ∑ n ∈ S, wn n * (2 * corr (fun x => f x + g x) (Real.log n))
      - ∑ n ∈ S, wn n * (2 * corr (fun x => f x - g x) (Real.log n)) = 4 * primeB f g := by
    rw [primeB_eq hf hg, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have := corr_add_sub hf.1 hg.1 (Real.log n)
    linear_combination 2 * wn n * this
  have par := normSq_parallel hf.1 hg.1
  have t := abs_sub (∑ n ∈ S, wn n * (2 * corr (fun x => f x + g x) (Real.log n)))
    (∑ n ∈ S, wn n * (2 * corr (fun x => f x - g x) (Real.log n)))
  rw [pol, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at t
  linarith

lemma corr2_smul (f g : ℝ → ℝ) (s t u : ℝ) :
    corr2 (fun x => s * f x) (fun x => t * g x) u = s * t * corr2 f g u := by
  show (∫ x, s * f x * (t * g (x - u))) = s * t * ∫ x, f x * g (x - u)
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

lemma primeB_smul (f g : ℝ → ℝ) (s t : ℝ) :
    primeB (fun x => s * f x) (fun x => t * g x) = s * t * primeB f g := by
  unfold primeB
  rw [← tsum_mul_left]
  congr 1
  funext n
  rw [corr2_smul, corr2_smul]
  ring

lemma normSq_smul (f : ℝ → ℝ) (s : ℝ) : normSq (fun x => s * f x) = s ^ 2 * normSq f := by
  show (∫ x, (s * f x) ^ 2) = s ^ 2 * ∫ x, f x ^ 2
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

/-- An elementary step: a bound by `s A + C / s` for every `s > 0` gives `2 √A √C`. -/
lemma le_of_forall_scale {X A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h : ∀ s : ℝ, 0 < s → X ≤ s * A + C / s) : X ≤ 2 * Real.sqrt A * Real.sqrt C := by
  rcases hA.lt_or_eq with hA | hA
  · rcases hC.lt_or_eq with hC | hC
    · have sA := Real.sqrt_pos.mpr hA
      have sC := Real.sqrt_pos.mpr hC
      have k := h (Real.sqrt C / Real.sqrt A) (div_pos sC sA)
      have e1 : Real.sqrt C / Real.sqrt A * A = Real.sqrt A * Real.sqrt C := by
        rw [div_mul_eq_mul_div, mul_div_assoc, Real.div_sqrt, mul_comm]
      have e2 : C / (Real.sqrt C / Real.sqrt A) = Real.sqrt A * Real.sqrt C := by
        rw [div_div_eq_mul_div, mul_comm C, mul_div_assoc, Real.div_sqrt]
      rw [e1, e2] at k
      linarith
    · subst hC
      rw [Real.sqrt_zero, mul_zero]
      by_contra hX
      push_neg at hX
      have k := h (X / (2 * (A + 1))) (div_pos hX (by positivity))
      rw [zero_div, add_zero] at k
      have : X / (2 * (A + 1)) * A < X := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
  · subst hA
    rw [Real.sqrt_zero, mul_zero, zero_mul]
    by_contra hX
    push_neg at hX
    have k := h (2 * (C + 1) / X) (div_pos (by positivity) hX)
    rw [mul_zero, zero_add] at k
    have : C / (2 * (C + 1) / X) < X := by
      rw [div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith

/-- **The prime term is a bilinear form of norm at most 21/8 on the window.** -/
theorem primeB_le {f g : ℝ → ℝ} (hf : Win f) (hg : Win g) :
    |primeB f g| ≤ 21 / 8 * Real.sqrt (normSq f) * Real.sqrt (normSq g) := by
  have nf := normSq_nonneg f
  have ng := normSq_nonneg g
  have key : ∀ s : ℝ, 0 < s → 16 / 21 * |primeB f g| ≤ s * normSq f + normSq g / s := by
    intro s hs
    have r := Real.sqrt_pos.mpr hs
    have r' := r.ne'
    have b := primeB_le_sum (hf.smul (Real.sqrt s)) (hg.smul (1 / Real.sqrt s))
    rw [primeB_smul, normSq_smul, normSq_smul, Real.sq_sqrt hs.le] at b
    have e1 : Real.sqrt s * (1 / Real.sqrt s) = 1 := by field_simp
    have e2 : (1 / Real.sqrt s) ^ 2 = 1 / s := by
      rw [div_pow, one_pow, Real.sq_sqrt hs.le]
    rw [e1, one_mul, e2] at b
    have e3 : 1 / s * normSq g = normSq g / s := by ring
    rw [e3] at b
    linarith
  have := le_of_forall_scale nf ng key
  linarith

#print axioms CRALP.TailPrime.primeB_le
#print axioms CRALP.TailPrime.primeB_le_sum
#print axioms CRALP.TailPrime.corr_add_sub

end CRALP.TailPrime
