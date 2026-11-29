import Mathlib
import Assembly

/-! The prime term of the literal form on the window [-11/10, 11/10] is at most 21/8 times the
squared Hilbert norm. The proof is a weighted Schur test with a step weight on 44 cells of
width 1/20. The only finite computation is `row_certificate`, checked by the kernel. -/

namespace CRALP.PrimeNorm

open MeasureTheory CRALP.Assembly

/-! ## The finite certificate -/

/-- The step weight, one integer per cell. -/
def table : List ℕ :=
  [10000, 8352, 7844, 7000, 7275, 8430, 5579, 5518, 5660, 5782, 6398, 6398, 3426, 5508,
   5546, 5356, 5961, 4502, 4606, 4746, 4329, 7092, 7092, 4329, 4746, 4606, 4502, 5961,
   5356, 5546, 5508, 3426, 6398, 6398, 5782, 5660, 5518, 5579, 8430, 7275, 7000, 7844,
   8352, 10000]

def hN (i : ℕ) : ℕ := table.getD i 1

/-- The largest weight on the cells A, ..., B. -/
def rmax (A B : ℕ) : ℕ := (List.range' A (B + 1 - A)).foldr (fun j m => max (hN j) m) 0

/-- Largest weight reachable from cell i by a forward shift in [lo, hi] thousandths. -/
def up (i lo hi : ℕ) : ℕ := rmax ((50 * i + lo) / 50) (min 43 ((50 * (i + 1) + hi) / 50))

/-- Largest weight reachable from cell i by a backward shift in [lo, hi] thousandths. -/
def down (i lo hi : ℕ) : ℕ :=
  if 50 * (i + 1) < lo then 0
  else rmax ((50 * i - hi) / 50) (min 43 ((50 * (i + 1) - lo) / 50))

/-- Upper bounds, in millionths, for Λ(n)/√n. -/
def wt : ℕ → ℕ
  | 2 => 490733 | 3 => 634508 | 4 => 347000 | 5 => 720014
  | 7 => 735519 | 8 => 245367 | 9 => 366334 | _ => 0

/-- Lower bounds, in thousandths, for log n. -/
def lo : ℕ → ℕ
  | 2 => 693 | 3 => 1098 | 4 => 1386 | 5 => 1609 | 7 => 1945 | 8 => 2079 | 9 => 2197 | _ => 1

/-- Upper bounds, in thousandths, for log n. -/
def hi : ℕ → ℕ
  | 2 => 694 | 3 => 1099 | 4 => 1387 | 5 => 1610 | 7 => 1946 | 8 => 2080 | 9 => 2198 | _ => 1

def term (i n : ℕ) : ℕ := wt n * (up i (lo n) (hi n) + down i (lo n) (hi n))

def S : Finset ℕ := {2, 3, 4, 5, 7, 8, 9}

set_option maxRecDepth 100000 in
theorem row_certificate : ∀ i < 44,
    8 * (term i 2 + term i 3 + term i 4 + term i 5 + term i 7 + term i 8 + term i 9)
      ≤ 21000000 * hN i := by
  decide

set_option maxRecDepth 100000 in
theorem table_range : ∀ i < 44, 3426 ≤ hN i ∧ hN i ≤ 10000 := by
  decide

lemma le_rmax {A B j : ℕ} (h1 : A ≤ j) (h2 : j ≤ B) : hN j ≤ rmax A B := by
  have key : ∀ l : List ℕ, j ∈ l → hN j ≤ l.foldr (fun j m => max (hN j) m) 0 := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons b t ih =>
      intro h
      rw [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | h
      · exact le_max_left _ _
      · exact le_trans (ih h) (le_max_right _ _)
  exact key _ (List.mem_range'_1.mpr ⟨h1, by omega⟩)

/-! ## The step weight -/

noncomputable def cell (x : ℝ) : ℕ := min 43 ⌊(x + a) * 20⌋₊

noncomputable def H (x : ℝ) : ℝ := (hN (cell x) : ℝ)

lemma cell_lt (x : ℝ) : cell x < 44 := by
  unfold cell; omega

lemma H_ge (x : ℝ) : 3426 ≤ H x := by
  have h := (table_range _ (cell_lt x)).1
  unfold H; exact_mod_cast h

lemma H_le (x : ℝ) : H x ≤ 10000 := by
  have h := (table_range _ (cell_lt x)).2
  unfold H; exact_mod_cast h

lemma H_pos (x : ℝ) : 0 < H x := lt_of_lt_of_le (by norm_num) (H_ge x)

lemma H_measurable : Measurable H := by
  have h1 : Measurable fun x : ℝ => ⌊(x + a) * 20⌋₊ :=
    Nat.measurable_floor.comp ((measurable_id.add_const a).mul_const 20)
  have h2 : Measurable fun n : ℕ => (hN (min 43 n) : ℝ) := measurable_of_countable _
  exact h2.comp h1

/-- Position of a window point inside its cell, in thousandths. -/
lemma cell_spec {x : ℝ} (hx : x ∈ Set.Icc (-a) a) :
    (50 * cell x : ℝ) ≤ 1000 * (x + a) ∧ 1000 * (x + a) ≤ 50 * (cell x + 1) := by
  have h0 : 0 ≤ (x + a) * 20 := by
    have := hx.1; nlinarith
  have h44 : (x + a) * 20 ≤ 44 := by
    have h2 := hx.2
    unfold a at h2 ⊢; linarith
  have hf := Nat.floor_le h0
  have hlt := Nat.lt_floor_add_one ((x + a) * 20)
  have hc : cell x = min 43 ⌊(x + a) * 20⌋₊ := rfl
  rcases le_or_gt ⌊(x + a) * 20⌋₊ 43 with h | h
  · rw [hc, min_eq_right h]
    constructor <;> linarith
  · rw [hc, min_eq_left h.le]
    have h' : (44 : ℝ) ≤ (⌊(x + a) * 20⌋₊ : ℝ) := by exact_mod_cast h
    push_cast
    constructor <;> linarith

lemma H_up {x t : ℝ} {l u : ℕ} (hx : x ∈ Set.Icc (-a) a) (hy : x + t ∈ Set.Icc (-a) a)
    (hl : (l : ℝ) ≤ 1000 * t) (hu : 1000 * t ≤ (u : ℝ)) (hl50 : l % 50 ≠ 0) :
    H (x + t) ≤ (up (cell x) l u : ℝ) := by
  obtain ⟨x1, x2⟩ := cell_spec hx
  obtain ⟨y1, y2⟩ := cell_spec hy
  have A : 50 * cell x + l ≤ 50 * (cell (x + t) + 1) := by
    have : (50 * cell x + l : ℝ) ≤ 50 * (cell (x + t) + 1) := by linarith
    exact_mod_cast this
  have B : 50 * cell (x + t) ≤ 50 * (cell x + 1) + u := by
    have : (50 * cell (x + t) : ℝ) ≤ 50 * (cell x + 1) + u := by linarith
    exact_mod_cast this
  have h43 := cell_lt (x + t)
  unfold H up
  exact_mod_cast le_rmax (by omega) (by omega)

lemma H_down {x t : ℝ} {l u : ℕ} (hx : x ∈ Set.Icc (-a) a) (hy : x - t ∈ Set.Icc (-a) a)
    (hl : (l : ℝ) ≤ 1000 * t) (hu : 1000 * t ≤ (u : ℝ)) (hu50 : u % 50 ≠ 0) :
    H (x - t) ≤ (down (cell x) l u : ℝ) := by
  obtain ⟨x1, x2⟩ := cell_spec hx
  obtain ⟨y1, y2⟩ := cell_spec hy
  have h0 : 0 ≤ 1000 * (x - t + a) := by
    have := hy.1; nlinarith
  have C : l ≤ 50 * (cell x + 1) := by
    have : (l : ℝ) ≤ 50 * (cell x + 1) := by linarith
    exact_mod_cast this
  have A : 50 * cell x ≤ 50 * (cell (x - t) + 1) + u := by
    have : (50 * cell x : ℝ) ≤ 50 * (cell (x - t) + 1) + u := by linarith
    exact_mod_cast this
  have B : 50 * cell (x - t) + l ≤ 50 * (cell x + 1) := by
    have : (50 * cell (x - t) + l : ℝ) ≤ 50 * (cell x + 1) := by linarith
    exact_mod_cast this
  have h43 := cell_lt (x - t)
  have hif : ¬ 50 * (cell x + 1) < l := by omega
  unfold H down
  rw [if_neg hif]
  exact_mod_cast le_rmax (by omega) (by omega)

/-! ## The integral inequality -/

/-- The weight at y, cut off outside the window. -/
noncomputable def ind (y : ℝ) : ℝ := (Set.Icc (-a) a).indicator H y

lemma ind_nonneg (y : ℝ) : 0 ≤ ind y :=
  Set.indicator_nonneg (fun z _ => (H_pos z).le) y

lemma ind_le (y : ℝ) : ind y ≤ 10000 := by
  unfold ind
  by_cases h : y ∈ Set.Icc (-a) a
  · rw [Set.indicator_of_mem h]; exact H_le y
  · rw [Set.indicator_of_notMem h]; norm_num

lemma ind_measurable : Measurable ind := H_measurable.indicator measurableSet_Icc

noncomputable def G (f : ℝ → ℝ) (s x : ℝ) : ℝ := f x ^ 2 * (ind (x + s) / H x)

lemma G_nonneg (f : ℝ → ℝ) (s x : ℝ) : 0 ≤ G f s x :=
  mul_nonneg (sq_nonneg _) (div_nonneg (ind_nonneg _) (H_pos _).le)

lemma G_integrable {f : ℝ → ℝ} (hf : MemLp f 2 volume) (s : ℝ) : Integrable (G f s) := by
  have h2 : Integrable fun x => f x ^ 2 := hf.integrable_sq
  have hm : Measurable fun x => ind (x + s) / H x :=
    (ind_measurable.comp (measurable_id.add_const s)).div H_measurable
  refine Integrable.mono' (h2.const_mul 3)
    (h2.aestronglyMeasurable.mul hm.aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
  have hb : ind (x + s) / H x ≤ 3 := by
    rw [div_le_iff₀ (H_pos x)]
    linarith [ind_le (x + s), H_ge x]
  have e : ‖f x ^ 2 * (ind (x + s) / H x)‖ = G f s x :=
    Real.norm_of_nonneg (G_nonneg f s x)
  show ‖f x ^ 2 * (ind (x + s) / H x)‖ ≤ 3 * f x ^ 2
  rw [e, mul_comm 3]
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

lemma am_gm {p q P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) :
    |p * q| ≤ (p ^ 2 * (Q / P) + q ^ 2 * (P / Q)) / 2 := by
  have e : (p ^ 2 * (Q / P) + q ^ 2 * (P / Q)) / 2
      = (p ^ 2 * Q ^ 2 + q ^ 2 * P ^ 2) / (2 * (P * Q)) := by
    field_simp
  rw [e, le_div_iff₀ (by positivity), abs_mul, ← sq_abs p, ← sq_abs q]
  nlinarith [sq_nonneg (|p| * Q - |q| * P)]

theorem two_corr_le {f : ℝ → ℝ} (hf : MemLp f 2 volume)
    (hsupp : ∀ x, x ∉ Set.Icc (-a) a → f x = 0) (t : ℝ) :
    2 * |corr f t| ≤ (∫ x, G f (-t) x) + ∫ x, G f t x := by
  have i1 := G_integrable hf (-t)
  have i2 : Integrable fun x => G f t (x - t) := (G_integrable hf t).comp_sub_right t
  have hg : Integrable fun x => (G f (-t) x + G f t (x - t)) / 2 := (i1.add i2).div_const 2
  have hpt : ∀ x, ‖f x * f (x - t)‖ ≤ (G f (-t) x + G f t (x - t)) / 2 := by
    intro x
    rw [Real.norm_eq_abs]
    by_cases h : x ∈ Set.Icc (-a) a ∧ x - t ∈ Set.Icc (-a) a
    · have e1 : ind (x + -t) = H (x - t) := by
        rw [← sub_eq_add_neg]; exact Set.indicator_of_mem h.2 H
      have e2 : ind (x - t + t) = H x := by
        rw [sub_add_cancel]; exact Set.indicator_of_mem h.1 H
      unfold G
      rw [e1, e2]
      exact am_gm (H_pos x) (H_pos (x - t))
    · have z : f x * f (x - t) = 0 := by
        rcases not_and_or.mp h with h | h
        · rw [hsupp _ h, zero_mul]
        · rw [hsupp _ h, mul_zero]
      rw [z, abs_zero]
      exact div_nonneg (add_nonneg (G_nonneg _ _ _) (G_nonneg _ _ _)) (by norm_num)
  have h := norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall hpt)
  rw [integral_div, integral_add i1 i2, integral_sub_right_eq_self (G f t) t,
    Real.norm_eq_abs] at h
  unfold corr
  linarith

/-! ## The arithmetic data -/

lemma exp_lower {x c : ℝ} (hx : 0 ≤ x) (n : ℕ)
    (h : c ≤ 2.7182818283 * ∑ i ∈ Finset.range n, x ^ i / i.factorial) :
    c ≤ Real.exp (1 + x) := by
  rw [Real.exp_add]
  refine le_trans h (mul_le_mul Real.exp_one_gt_d9.le (Real.sum_le_exp_of_nonneg hx n)
    (Finset.sum_nonneg fun i _ => by positivity) (Real.exp_pos 1).le)

lemma exp_upper {x c : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) {n : ℕ} (hn : 0 < n)
    (h : 2.7182818286 * ((∑ m ∈ Finset.range n, x ^ m / m.factorial)
        + x ^ n * (n + 1) / (n.factorial * n)) ≤ c) :
    Real.exp (1 + x) ≤ c := by
  rw [Real.exp_add]
  exact le_trans (mul_le_mul Real.exp_one_lt_d9.le (Real.exp_bound' hx hx1 hn)
    (Real.exp_pos x).le (by norm_num)) h

lemma log5 : (1.609 : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ 1.610 := by
  constructor
  · rw [Real.le_log_iff_exp_le (by norm_num), show (1.609 : ℝ) = 1 + 0.609 by norm_num]
    refine exp_upper (by norm_num) (by norm_num) (n := 9) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · rw [Real.log_le_iff_le_exp (by norm_num), show (1.610 : ℝ) = 1 + 0.610 by norm_num]
    refine exp_lower (by norm_num) 9 ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma log7 : (1.945 : ℝ) ≤ Real.log 7 ∧ Real.log 7 ≤ 1.946 := by
  constructor
  · rw [Real.le_log_iff_exp_le (by norm_num), show (1.945 : ℝ) = 1 + 0.945 by norm_num]
    refine exp_upper (by norm_num) (by norm_num) (n := 10) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · rw [Real.log_le_iff_le_exp (by norm_num), show (1.946 : ℝ) = 1 + 0.946 by norm_num]
    refine exp_lower (by norm_num) 10 ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma log_bounds : ∀ n ∈ S, (lo n : ℝ) ≤ 1000 * Real.log n ∧ 1000 * Real.log n ≤ (hi n : ℝ) := by
  have a2 := Real.log_two_gt_d9
  have b2 := Real.log_two_lt_d9
  have a3 := Real.log_three_gt_d9
  have b3 := Real.log_three_lt_d9
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have h9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
  have c5 := log5
  have c7 := log7
  intro n hn
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [lo, hi, Nat.cast_ofNat] <;>
    constructor <;> norm_num [h4, h8, h9] at c5 c7 ⊢ <;> linarith [c5.1, c5.2, c7.1, c7.2]

lemma mod_ne : ∀ n ∈ S, lo n % 50 ≠ 0 ∧ hi n % 50 ≠ 0 := by decide

lemma weight_bound {n : ℕ} (hn : n ∈ S) {p : ℕ} (hp : ArithmeticFunction.vonMangoldt n = Real.log p)
    (hlog : Real.log p ≤ (wt n : ℝ) / 1000000 * Real.sqrt n) :
    ArithmeticFunction.vonMangoldt n / Real.sqrt n ≤ (wt n : ℝ) / 1000000 := by
  have hpos : 0 < n := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hn; omega
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hpos)
  rw [div_le_iff₀ hs, hp]
  exact hlog

lemma weight_of {n : ℕ} {u w r : ℝ} {p : ℕ} (hu : Real.log p ≤ u) (hw : 0 ≤ w)
    (hr : r ^ 2 ≤ (n : ℝ)) (h : u ≤ w * r) : Real.log p ≤ w * Real.sqrt n :=
  le_trans hu (le_trans h (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hr) hw))

lemma weights : ∀ n ∈ S, ArithmeticFunction.vonMangoldt n / Real.sqrt n ≤ (wt n : ℝ) / 1000000 := by
  have b2 := Real.log_two_lt_d9
  have b3 := Real.log_three_lt_d9
  have u2 : Real.log ((2 : ℕ) : ℝ) ≤ 0.694 := by norm_num; linarith
  have u3 : Real.log ((3 : ℕ) : ℝ) ≤ 1.099 := by norm_num; linarith
  have u5 : Real.log ((5 : ℕ) : ℝ) ≤ 1.610 := by
    have := log5.2; norm_num at this ⊢; linarith
  have u7 : Real.log ((7 : ℕ) : ℝ) ≤ 1.946 := by
    have := log7.2; norm_num at this ⊢; linarith
  have v2 : ArithmeticFunction.vonMangoldt 2 = Real.log ((2 : ℕ) : ℝ) :=
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two
  have v3 : ArithmeticFunction.vonMangoldt 3 = Real.log ((3 : ℕ) : ℝ) :=
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three
  have v4 : ArithmeticFunction.vonMangoldt 4 = Real.log ((2 : ℕ) : ℝ) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num,
      ArithmeticFunction.vonMangoldt_apply_pow (by norm_num), v2]
  have v5 : ArithmeticFunction.vonMangoldt 5 = Real.log ((5 : ℕ) : ℝ) :=
    ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)
  have v7 : ArithmeticFunction.vonMangoldt 7 = Real.log ((7 : ℕ) : ℝ) :=
    ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)
  have v8 : ArithmeticFunction.vonMangoldt 8 = Real.log ((2 : ℕ) : ℝ) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num,
      ArithmeticFunction.vonMangoldt_apply_pow (by norm_num), v2]
  have v9 : ArithmeticFunction.vonMangoldt 9 = Real.log ((3 : ℕ) : ℝ) := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num,
      ArithmeticFunction.vonMangoldt_apply_pow (by norm_num), v3]
  intro n hn
  have hn' := hn
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hn'
  rcases hn' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact weight_bound hn v2 (weight_of (r := 1.414213562) u2 (by positivity)
      (by norm_num) (by norm_num [wt]))
  · exact weight_bound hn v3 (weight_of (r := 1.732050807) u3 (by positivity)
      (by norm_num) (by norm_num [wt]))
  · exact weight_bound hn v4 (weight_of (r := 2) u2 (by positivity)
      (by norm_num) (by norm_num [wt]))
  · exact weight_bound hn v5 (weight_of (r := 2.236067977) u5 (by positivity)
      (by norm_num) (by norm_num [wt]))
  · exact weight_bound hn v7 (weight_of (r := 2.645751311) u7 (by positivity)
      (by norm_num) (by norm_num [wt]))
  · exact weight_bound hn v8 (weight_of (r := 2.828427124) u2 (by positivity)
      (by norm_num) (by norm_num [wt]))
  · exact weight_bound hn v9 (weight_of (r := 3) u3 (by positivity)
      (by norm_num) (by norm_num [wt]))

lemma vonMangoldt_six : ArithmeticFunction.vonMangoldt 6 = 0 := by
  rw [ArithmeticFunction.vonMangoldt_eq_zero_iff]
  intro h
  obtain ⟨p, k, hp, _, h6⟩ := (isPrimePow_nat_iff 6).mp h
  have d2 : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow (n := k) (by rw [h6]; norm_num)
  have d3 : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow (n := k) (by rw [h6]; norm_num)
  have e2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp d2
  have e3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp d3
  omega

/-- Translations by at least log 10 do not meet the window. -/
lemma corr_far {f : ℝ → ℝ} (hsupp : ∀ x, x ∉ Set.Icc (-a) a → f x = 0) {n : ℕ} (hn : 10 ≤ n) :
    corr f (Real.log n) = 0 := by
  have h10 : (2.2 : ℝ) < Real.log n := by
    have h1 : Real.log 10 ≤ Real.log n :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have h2 : Real.log 10 = Real.log 2 + Real.log 5 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have := Real.log_two_gt_d9
    have := log5.1
    norm_num at this ⊢
    linarith
  have z : ∀ x, f x * f (x - Real.log n) = 0 := by
    intro x
    by_cases h1 : x ∈ Set.Icc (-a) a
    · have h2 : x - Real.log n ∉ Set.Icc (-a) a := by
        intro h2
        have u := h1.2
        have v := h2.1
        unfold a at u v
        linarith
      rw [hsupp _ h2, mul_zero]
    · rw [hsupp _ h1, zero_mul]
  unfold corr
  simp only [z, integral_zero]

/-! ## The bound -/

lemma pointwise {f : ℝ → ℝ} (hsupp : ∀ x, x ∉ Set.Icc (-a) a → f x = 0) (x : ℝ) :
    ∑ n ∈ S, (wt n : ℝ) / 1000000 * (G f (-Real.log n) x + G f (Real.log n) x)
      ≤ 21 / 8 * f x ^ 2 := by
  by_cases hx : x ∈ Set.Icc (-a) a
  swap
  · have z : f x = 0 := hsupp x hx
    simp [G, z]
  have hb : ∀ n ∈ S, (wt n : ℝ) / 1000000 * (G f (-Real.log n) x + G f (Real.log n) x)
      ≤ f x ^ 2 / H x / 1000000 * (term (cell x) n : ℝ) := by
    intro n hn
    obtain ⟨l1, l2⟩ := log_bounds n hn
    obtain ⟨m1, m2⟩ := mod_ne n hn
    have hu : ind (x + Real.log n) ≤ (up (cell x) (lo n) (hi n) : ℝ) := by
      unfold ind
      by_cases hy : x + Real.log n ∈ Set.Icc (-a) a
      · rw [Set.indicator_of_mem hy]; exact H_up hx hy l1 l2 m1
      · rw [Set.indicator_of_notMem hy]; positivity
    have hd : ind (x + -Real.log n) ≤ (down (cell x) (lo n) (hi n) : ℝ) := by
      rw [← sub_eq_add_neg]
      unfold ind
      by_cases hy : x - Real.log n ∈ Set.Icc (-a) a
      · rw [Set.indicator_of_mem hy]; exact H_down hx hy l1 l2 m2
      · rw [Set.indicator_of_notMem hy]; positivity
    have e : (wt n : ℝ) / 1000000 * (G f (-Real.log n) x + G f (Real.log n) x)
        = f x ^ 2 / H x / 1000000
          * ((wt n : ℝ) * (ind (x + Real.log n) + ind (x + -Real.log n))) := by
      unfold G
      ring
    rw [e]
    have hc : 0 ≤ f x ^ 2 / H x / 1000000 :=
      div_nonneg (div_nonneg (sq_nonneg _) (H_pos x).le) (by norm_num)
    refine mul_le_mul_of_nonneg_left ?_ hc
    unfold term
    push_cast
    exact mul_le_mul_of_nonneg_left (add_le_add hu hd) (Nat.cast_nonneg _)
  refine le_trans (Finset.sum_le_sum hb) ?_
  rw [← Finset.mul_sum]
  have hsum : ∑ n ∈ S, (term (cell x) n : ℝ) ≤ 21000000 / 8 * H x := by
    have h := row_certificate _ (cell_lt x)
    have h' : (8 : ℝ) * (term (cell x) 2 + term (cell x) 3 + term (cell x) 4 + term (cell x) 5
        + term (cell x) 7 + term (cell x) 8 + term (cell x) 9) ≤ 21000000 * H x := by
      unfold H; exact_mod_cast h
    have e : ∑ n ∈ S, (term (cell x) n : ℝ) = term (cell x) 2 + term (cell x) 3
        + term (cell x) 4 + term (cell x) 5 + term (cell x) 7 + term (cell x) 8
        + term (cell x) 9 := by
      simp [S, Finset.sum_insert, add_assoc]
    rw [e]; linarith
  have hc : 0 ≤ f x ^ 2 / H x / 1000000 :=
    div_nonneg (div_nonneg (sq_nonneg _) (H_pos x).le) (by norm_num)
  refine le_trans (mul_le_mul_of_nonneg_left hsum hc) (le_of_eq ?_)
  have := (H_pos x).ne'
  field_simp
  ring

/-- **The prime term of the literal form is bounded by 21/8 on the window.** -/
theorem prime_term_bound {f : ℝ → ℝ} (hf : MemLp f 2 volume)
    (hsupp : ∀ x, x ∉ Set.Icc (-a) a → f x = 0) :
    |∑' n : ℕ, ArithmeticFunction.vonMangoldt n / Real.sqrt n * (2 * corr f (Real.log n))|
      ≤ 21 / 8 * normSq f := by
  have hzero : ∀ n ∉ S,
      ArithmeticFunction.vonMangoldt n / Real.sqrt n * (2 * corr f (Real.log n)) = 0 := by
    intro n hn
    rcases lt_or_ge n 10 with h | h
    · have hv : ArithmeticFunction.vonMangoldt n = 0 := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hn
        have : n = 0 ∨ n = 1 ∨ n = 6 := by omega
        rcases this with rfl | rfl | rfl
        · simp
        · simp
        · exact vonMangoldt_six
      rw [hv]; simp
    · rw [corr_far hsupp h]; simp
  rw [tsum_eq_sum hzero]
  have hint : ∀ n : ℕ, Integrable fun x =>
      (wt n : ℝ) / 1000000 * (G f (-Real.log n) x + G f (Real.log n) x) :=
    fun n => ((G_integrable hf _).add (G_integrable hf _)).const_mul _
  have hterm : ∀ n ∈ S,
      |ArithmeticFunction.vonMangoldt n / Real.sqrt n * (2 * corr f (Real.log n))|
        ≤ ∫ x, (wt n : ℝ) / 1000000 * (G f (-Real.log n) x + G f (Real.log n) x) := by
    intro n hn
    have h0 : 0 ≤ ArithmeticFunction.vonMangoldt n / Real.sqrt n :=
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
    rw [integral_const_mul, integral_add (G_integrable hf _) (G_integrable hf _), abs_mul,
      abs_of_nonneg h0, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul (weights n hn) (two_corr_le hf hsupp _)
      (mul_nonneg (by norm_num) (abs_nonneg _)) (by positivity)
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum hterm) ?_)
  rw [← integral_finsetSum _ (fun n _ => hint n)]
  unfold normSq
  rw [← integral_const_mul]
  exact integral_mono (integrable_finsetSum _ fun n _ => hint n)
    (hf.integrable_sq.const_mul _) (pointwise hsupp)

end CRALP.PrimeNorm

#print axioms CRALP.PrimeNorm.row_certificate
#print axioms CRALP.PrimeNorm.two_corr_le
#print axioms CRALP.PrimeNorm.prime_term_bound
