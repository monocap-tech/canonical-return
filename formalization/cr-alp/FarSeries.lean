import FarCoeff

/-! The three mode sums past the cutoff, expanded in finitely many moments with a proved
remainder, and the passage to square sums. The low part of the leading sum is centred at the
denominator of the pole coefficient, so it joins the pole terms exactly. What remains of each
tail bound is one square-sum bound for the pole-function terms. -/

namespace CRALP.FarSeries

open Finset CRALP.Assembly CRALP.Attachment CRALP.Tail CRALP.Comparator CRALP.Short
  CRALP.Reduce CRALP.Entries CRALP.GammaSine CRALP.GammaEntries CRALP.PoleGamma
  CRALP.Assemble CRALP.Represent CRALP.FarCoeff
open scoped Real BigOperators Classical

/-! ## The geometric expansion -/

lemma geo_id (X Y : ℝ) (hY : Y ≠ 0) (h : Y - X ≠ 0) (p : ℕ) :
    1 / (Y - X) = (∑ l ∈ range p, X ^ l / Y ^ (l+1)) + X ^ p / (Y ^ p * (Y - X)) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have step : X ^ p / (Y ^ p * (Y - X))
        = X ^ p / Y ^ (p+1) + X ^ (p+1) / (Y ^ (p+1) * (Y - X)) := by
      have := pow_ne_zero p hY
      rw [pow_succ Y p, pow_succ X p]
      field_simp
      ring
    rw [sum_range_succ, add_assoc, ← step]
    exact ih

lemma geo_exp {ι : Type*} [Fintype ι] (w X : ι → ℝ) (Y r : ℝ) (hY : 0 < Y)
    (hX : ∀ k, 0 ≤ X k) (hr : ∀ k, X k ≤ r * Y) (r1 : r < 1) (p : ℕ) :
    |∑ k, w k / (Y - X k)|
      ≤ (∑ l ∈ range p, |∑ k, w k * X k ^ l| / Y ^ (l+1))
        + (∑ k, |w k| * X k ^ p) / (Y ^ (p+1) * (1 - r)) := by
  have gap : ∀ k, (1 - r) * Y ≤ Y - X k := fun k => by
    have := hr k
    linarith
  have gp : 0 < (1 - r) * Y := mul_pos (by linarith) hY
  have pos : ∀ k, 0 < Y - X k := fun k => lt_of_lt_of_le gp (gap k)
  have split : ∑ k, w k / (Y - X k)
      = (∑ l ∈ range p, (∑ k, w k * X k ^ l) / Y ^ (l+1))
        + ∑ k, w k * (X k ^ p / (Y ^ p * (Y - X k))) := by
    have each : ∀ k, w k / (Y - X k)
        = (∑ l ∈ range p, w k * X k ^ l / Y ^ (l+1))
          + w k * (X k ^ p / (Y ^ p * (Y - X k))) := by
      intro k
      rw [div_eq_mul_one_div, geo_id (X k) Y hY.ne' (pos k).ne' p, mul_add, mul_sum]
      congr 1
      exact sum_congr rfl fun l _ => by rw [mul_div_assoc]
    rw [sum_congr rfl fun k _ => each k, sum_add_distrib, sum_comm]
    congr 1
    exact sum_congr rfl fun l _ => by rw [sum_div]
  rw [split]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun l _ => ?_))
    rw [abs_div, abs_of_pos (pow_pos hY _)]
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_div]
    refine sum_le_sum fun k _ => ?_
    have Xp : 0 ≤ X k ^ p := pow_nonneg (hX k) p
    have den : 0 < Y ^ p * (Y - X k) := mul_pos (pow_pos hY _) (pos k)
    rw [abs_mul, abs_of_nonneg (div_nonneg Xp den.le), mul_div_assoc', pow_succ]
    refine div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) Xp) ?_ ?_
    · rw [mul_assoc]
      exact mul_pos (pow_pos hY _) (by rw [mul_comm]; exact gp)
    · rw [mul_assoc, mul_comm Y (1 - r)]
      exact mul_le_mul_of_nonneg_left (gap k) (pow_nonneg hY.le _)

/-! ## The moments of a sector -/

variable (F : Frame)

noncomputable def nu (k : Fin F.n ⊕ Fin F.N) : ℝ := v (freq F k)

/-- The even moment of a weight vector. -/
noncomputable def mom (w : Fin F.n ⊕ Fin F.N → ℝ) (l : ℕ) : ℝ := ∑ k, w k * (nu F k ^ 2) ^ l

/-- The absolute moment carried by the remainder. -/
noncomputable def amom (w : Fin F.n ⊕ Fin F.N → ℝ) (p : ℕ) : ℝ :=
  ∑ k, |w k| * (nu F k ^ 2) ^ p

/-- The squared ratio of the largest mode frequency to the first tail frequency. -/
noncomputable def rr : ℝ := (850/2049) ^ 2

noncomputable def bnd (w : Fin F.n ⊕ Fin F.N → ℝ) (p j : ℕ) : ℝ :=
  (∑ l ∈ range p, |mom F w l| / (v j ^ 2) ^ (l+1))
    + amom F w p / ((v j ^ 2) ^ (p+1) * (1 - rr))

lemma v_nonneg (j : ℕ) : 0 ≤ v j := by
  unfold v a
  positivity

lemma nu_le (hF : ∀ k, freq F k ≤ 850) (k : Fin F.n ⊕ Fin F.N) (j : ℕ) (hj : 2049 ≤ j) :
    nu F k ^ 2 ≤ rr * v j ^ 2 := by
  have h1 : (freq F k : ℝ) ≤ 850 := by exact_mod_cast hF k
  have h2 : (2049 : ℝ) ≤ j := by exact_mod_cast hj
  have key : nu F k ≤ 850/2049 * v j := by
    have e : 850/2049 * v j - nu F k
        = π / (2 * a) * (850/2049 * (j:ℝ) - freq F k) := by
      unfold nu v
      ring
    have p : 0 ≤ π / (2 * a) := by
      unfold a
      positivity
    have q : 0 ≤ 850/2049 * (j:ℝ) - freq F k := by linarith
    linarith [mul_nonneg p q]
  unfold rr
  rw [← mul_pow]
  exact pow_le_pow_left₀ (v_nonneg _) key 2

lemma mode_sum_le (hF : ∀ k, freq F k ≤ 850) (w : Fin F.n ⊕ Fin F.N → ℝ) (p j : ℕ)
    (hj : 2049 ≤ j) :
    |∑ k, w k / (v j ^ 2 - v (freq F k) ^ 2)| ≤ bnd F w p j := by
  have hv := v_big hj
  have Y : 0 < v j ^ 2 := pow_pos (by linarith) 2
  exact geo_exp w (fun k => nu F k ^ 2) (v j ^ 2) rr Y (fun k => sq_nonneg _)
    (fun k => nu_le F hF k j hj) (by unfold rr; norm_num) p

/-! ## The combined coefficient, split into pole terms and series -/

variable (x y : Gen F → ℝ) (mu : ℝ)

noncomputable def E (j : ℕ) : ℝ :=
  RD (comb F x : D) (md j) + TailWire.CD (comb F y : D) (md j) - mu * c F j

/-- The records' `L_i`. -/
noncomputable def Lw (k : Fin F.n ⊕ Fin F.N) : ℝ :=
  x (Sum.inl k) * AG F.even (freq F k)
    + (x (Sum.inl k) + y (Sum.inl k)) * th (freq F k)

noncomputable def cw (k : Fin F.n ⊕ Fin F.N) : ℝ := Lw F x y k * (nu F k ^ 2 + 1/4)

noncomputable def dw (k : Fin F.n ⊕ Fin F.N) : ℝ := x (Sum.inl k) * nu F k

noncomputable def tw (k : Fin F.n ⊕ Fin F.N) : ℝ :=
  (x (Sum.inl k) + y (Sum.inl k)) * nu F k

/-- The records' `H0`. -/
noncomputable def H0 : ℝ :=
  -(2 / a) * (∑ k, Lw F x y k)
    + (y (Sum.inr ()) * (21/8 + dc) - mu) * (2 * b0 F.even / Real.sqrt a)

/-- The pole-function terms. -/
noncomputable def polePart (j : ℕ) : ℝ :=
  v j / (v j ^ 2 + 1/4) * H0 F x y mu + x (Sum.inr ()) * Gam F.even j
    - (x (Sum.inr ()) + y (Sum.inr ())) * pMP F.even j

lemma Dcap_far (j : ℕ) (hj : 2049 ≤ j) : Dcap j = 21/8 + dc := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2049 := ⟨j - 2049, by omega⟩
  have h := wt_tail k
  unfold wt at h
  linarith

lemma centre (j : ℕ) (hj : 2049 ≤ j) (hF : ∀ k, freq F k ≤ 850) :
    ∑ k, Lw F x y k / (v j ^ 2 - v (freq F k) ^ 2)
      = ((∑ k, Lw F x y k) + ∑ k, cw F x y k / (v j ^ 2 - v (freq F k) ^ 2))
          / (v j ^ 2 + 1/4) := by
  have hv := v_big hj
  have Y : 0 < v j ^ 2 := pow_pos (by linarith) 2
  have den : v j ^ 2 + 1/4 ≠ 0 := by positivity
  rw [eq_div_iff den, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have h := nu_le F hF k j hj
  have r1 : rr < 1 := by
    unfold rr
    norm_num
  have lt : rr * v j ^ 2 < v j ^ 2 := mul_lt_of_lt_one_left Y r1
  have d : v j ^ 2 - v (freq F k) ^ 2 ≠ 0 := by
    have : v (freq F k) ^ 2 < v j ^ 2 := lt_of_le_of_lt h lt
    exact (sub_pos.mpr this).ne'
  unfold cw nu
  field_simp
  ring

/-- The majorant of the series part. -/
noncomputable def maj (p j : ℕ) : ℝ :=
  2 / a * (bnd F (cw F x y) p j / v j + 4/5 * bnd F (dw F x) p j
    + 4 * bnd F (tw F x y) p j)

theorem coef_split (hF : ∀ k, freq F k ≤ 850) (p j : ℕ) (hj : 2049 ≤ j)
    (hej : -((-1 : ℝ) ^ j) = sg F.even) :
    |E F x y mu j - polePart F x y mu j| ≤ maj F x y p j := by
  have hv := v_big hj
  have v0 : 0 < v j := by linarith
  have a0 : 0 < 2 / a := by
    unfold a
    norm_num
  have h := coef_far F x y mu j (by omega) hej (fun k => by
    have := hF k
    omega)
  have e1 : ∑ k, x (Sum.inl k) * v (freq F k) / (v j ^ 2 - v (freq F k) ^ 2)
      = ∑ k, dw F x k / (v j ^ 2 - v (freq F k) ^ 2) := rfl
  have e2 : ∑ k, (x (Sum.inl k) + y (Sum.inl k)) * v (freq F k)
        / (v j ^ 2 - v (freq F k) ^ 2)
      = ∑ k, tw F x y k / (v j ^ 2 - v (freq F k) ^ 2) := rfl
  have e0 : ∑ k, (x (Sum.inl k) * AG F.even (freq F k)
        + (x (Sum.inl k) + y (Sum.inl k)) * th (freq F k))
          / (v j ^ 2 - v (freq F k) ^ 2)
      = ∑ k, Lw F x y k / (v j ^ 2 - v (freq F k) ^ 2) := rfl
  rw [e0, e1, e2, centre F x y j hj hF, Dcap_far j hj] at h
  set Sc : ℝ := ∑ k, cw F x y k / (v j ^ 2 - v (freq F k) ^ 2) with hSc
  set Sd : ℝ := ∑ k, dw F x k / (v j ^ 2 - v (freq F k) ^ 2) with hSd
  set St : ℝ := ∑ k, tw F x y k / (v j ^ 2 - v (freq F k) ^ 2) with hSt
  have split : E F x y mu j - polePart F x y mu j
      = -(2 / a) * (v j / (v j ^ 2 + 1/4) * Sc) + 2 / a * (AG F.even j * Sd)
        + 2 / a * (th j * St) := by
    unfold E polePart H0
    rw [h]
    unfold cm b0
    have den : v j ^ 2 + 1/4 ≠ 0 := by positivity
    have s : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr a_pos').ne'
    field_simp
    ring
  have bc : |Sc| ≤ bnd F (cw F x y) p j := mode_sum_le F hF _ p j hj
  have bd : |Sd| ≤ bnd F (dw F x) p j := mode_sum_le F hF _ p j hj
  have bt : |St| ≤ bnd F (tw F x y) p j := mode_sum_le F hF _ p j hj
  have k1 : |v j / (v j ^ 2 + 1/4) * Sc| ≤ bnd F (cw F x y) p j / v j := by
    have q : v j / (v j ^ 2 + 1/4) ≤ 1 / v j := by
      rw [div_le_div_iff₀ (by positivity) v0]
      nlinarith
    rw [abs_mul, abs_of_nonneg (div_nonneg v0.le (by positivity))]
    refine (mul_le_mul q bc (abs_nonneg _) (one_div_nonneg.mpr v0.le)).trans (le_of_eq ?_)
    rw [one_div_mul_eq_div]
  have k2 : |AG F.even j * Sd| ≤ 4/5 * bnd F (dw F x) p j := by
    rw [abs_mul]
    exact mul_le_mul (abs_AG_le _ j hj) bd (abs_nonneg _) (by norm_num)
  have k3 : |th j * St| ≤ 4 * bnd F (tw F x y) p j := by
    rw [abs_mul]
    exact mul_le_mul (abs_th_le j) bt (abs_nonneg _) (by norm_num)
  rw [split]
  unfold maj
  rw [mul_add, mul_add]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul, abs_neg, abs_of_pos a0]
    exact mul_le_mul_of_nonneg_left k1 a0.le
  · rw [abs_mul, abs_of_pos a0]
    exact mul_le_mul_of_nonneg_left k2 a0.le
  · rw [abs_mul, abs_of_pos a0]
    exact mul_le_mul_of_nonneg_left k3 a0.le

/-! ## The majorant as a finite sum of inverse powers -/

/-- Series label (centred, Gamma, prime) and term; the last term is the remainder. -/
abbrev Ix (p : ℕ) := Fin 3 × Fin (p+1)

noncomputable def pw {p : ℕ} (s : Ix p) : ℕ := 2 * (s.2 : ℕ) + 2 + (if s.1 = 0 then 1 else 0)

noncomputable def wv (i : Fin 3) : Fin F.n ⊕ Fin F.N → ℝ :=
  ![cw F x y, dw F x, tw F x y] i

noncomputable def fac (i : Fin 3) : ℝ := ![1, 4/5, 4] i

noncomputable def qc {p : ℕ} (s : Ix p) : ℝ :=
  2 / a * fac s.1 *
    (if (s.2 : ℕ) < p then |mom F (wv F x y s.1) s.2|
      else amom F (wv F x y s.1) p / (1 - rr))

lemma bnd_fin (w : Fin F.n ⊕ Fin F.N → ℝ) (p j : ℕ) :
    bnd F w p j = ∑ l : Fin (p+1),
      (if (l : ℕ) < p then |mom F w l| else amom F w p / (1 - rr))
        / v j ^ (2 * (l : ℕ) + 2) := by
  have pe : ∀ l : ℕ, v j ^ (2 * l + 2) = (v j ^ 2) ^ (l+1) := by
    intro l
    rw [← pow_mul]
    congr 1
  rw [Fin.sum_univ_eq_sum_range (fun l =>
    (if l < p then |mom F w l| else amom F w p / (1 - rr)) / v j ^ (2 * l + 2)),
    sum_range_succ]
  unfold bnd
  congr 1
  · refine sum_congr rfl fun l hl => ?_
    rw [if_pos (mem_range.mp hl), pe]
  · rw [if_neg (lt_irrefl p), pe, div_div, mul_comm (1 - rr)]

lemma maj_eq (p j : ℕ) : maj F x y p j = ∑ s : Ix p, qc F x y s / v j ^ pw s := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  have c0 : ∑ l : Fin (p+1), qc F x y ((0 : Fin 3), l) / v j ^ pw ((0 : Fin 3), l)
      = 2 / a * (bnd F (cw F x y) p j / v j) := by
    rw [bnd_fin, sum_div, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    have e : pw ((0 : Fin 3), l) = (2 * (l : ℕ) + 2) + 1 := by simp [pw]
    rw [e, pow_succ]
    simp [qc, fac, wv]
    split_ifs <;> ring
  have c1 : ∑ l : Fin (p+1), qc F x y ((1 : Fin 3), l) / v j ^ pw ((1 : Fin 3), l)
      = 2 / a * (4/5 * bnd F (dw F x) p j) := by
    rw [bnd_fin, mul_sum, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    have e : pw ((1 : Fin 3), l) = 2 * (l : ℕ) + 2 := by simp [pw]
    rw [e]
    simp [qc, fac, wv]
    split_ifs <;> ring
  have c2 : ∑ l : Fin (p+1), qc F x y ((2 : Fin 3), l) / v j ^ pw ((2 : Fin 3), l)
      = 2 / a * (4 * bnd F (tw F x y) p j) := by
    rw [bnd_fin, mul_sum, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    have e : pw ((2 : Fin 3), l) = 2 * (l : ℕ) + 2 := by
      have n : (2 : Fin 3) ≠ 0 := by decide
      simp [pw, n]
    rw [e]
    simp [qc, fac, wv]
    split_ifs <;> ring
  rw [c0, c1, c2]
  unfold maj
  ring

/-! ## Sums of inverse powers over one parity -/

lemma step_pow (m : ℕ) (t : ℝ) (ht : 2 < t) :
    1 / t ^ (m+2)
      ≤ (((t - 2) ^ (m+1))⁻¹ - (t ^ (m+1))⁻¹) / (2 * ((m:ℝ)+1)) := by
  have m1 : (0:ℝ) < (m:ℝ) + 1 := by positivity
  have lt : t - 2 < t := by linarith
  have hd : ∀ u : ℝ, 0 < u → HasDerivAt (fun z : ℝ => -((z ^ (m+1))⁻¹) / ((m:ℝ)+1))
      (1 / u ^ (m+2)) u := by
    intro u hu
    have h0 : u ^ (m+1) ≠ 0 := pow_ne_zero _ hu.ne'
    have h := (((hasDerivAt_pow (m+1) u).inv h0).neg).div_const ((m:ℝ)+1)
    refine h.congr_deriv ?_
    have u0 : u ≠ 0 := hu.ne'
    have um : u ^ m ≠ 0 := pow_ne_zero _ u0
    rw [Nat.add_sub_cancel]
    push_cast
    rw [pow_succ u m, show u ^ (m+2) = u ^ m * u ^ 2 by rw [pow_add]]
    field_simp
  have pos : ∀ u ∈ Set.Icc (t-2) t, 0 < u := fun u hu => by
    have := hu.1
    linarith
  have hc : ContinuousOn (fun z : ℝ => -((z ^ (m+1))⁻¹) / ((m:ℝ)+1)) (Set.Icc (t-2) t) :=
    fun u hu => (hd u (pos u hu)).continuousAt.continuousWithinAt
  obtain ⟨c0, hc1, hc2⟩ := exists_hasDerivAt_eq_slope
    (fun z : ℝ => -((z ^ (m+1))⁻¹) / ((m:ℝ)+1)) (fun u => 1 / u ^ (m+2)) lt hc
    (fun u hu => hd u (pos u (Set.Ioo_subset_Icc_self hu)))
  have cp : 0 < c0 := pos c0 (Set.Ioo_subset_Icc_self hc1)
  have mono : 1 / t ^ (m+2) ≤ 1 / c0 ^ (m+2) :=
    one_div_le_one_div_of_le (pow_pos cp _) (pow_le_pow_left₀ cp.le hc1.2.le _)
  refine mono.trans (le_of_eq ?_)
  rw [hc2]
  have two : t - (t - 2) = 2 := by ring
  rw [two]
  field_simp
  ring

lemma sum_pow (m off N : ℕ) :
    ∑ n ∈ range N, 1 / ((2049 + off + 2 * n : ℕ) : ℝ) ^ (m+2)
      ≤ 1 / (2 * ((m:ℝ)+1) * 2047 ^ (m+1)) := by
  have m1 : (0:ℝ) < 2 * ((m:ℝ)+1) := by positivity
  set g : ℕ → ℝ := fun n => (((2047 + off + 2 * n : ℕ) : ℝ) ^ (m+1))⁻¹ with hg
  have each : ∀ n, 1 / ((2049 + off + 2 * n : ℕ) : ℝ) ^ (m+2)
      ≤ (g n - g (n+1)) / (2 * ((m:ℝ)+1)) := by
    intro n
    set t : ℝ := ((2049 + off + 2 * n : ℕ) : ℝ) with ht
    have t2 : 2 < t := by
      have : (2049 : ℝ) ≤ t := by
        rw [ht]
        exact_mod_cast (by omega : 2049 ≤ 2049 + off + 2 * n)
      linarith
    have a1 : ((2047 + off + 2 * n : ℕ) : ℝ) = t - 2 := by
      rw [ht]
      push_cast
      ring
    have a2 : ((2047 + off + 2 * (n+1) : ℕ) : ℝ) = t := by
      rw [ht]
      push_cast
      ring
    have h := step_pow m t t2
    simp only [hg]
    rw [a1, a2]
    exact h
  refine (sum_le_sum fun n _ => each n).trans ?_
  rw [← sum_div, sum_range_sub']
  have gN : 0 ≤ g N := by
    simp only [hg]
    positivity
  have g0 : g 0 ≤ (2047 ^ (m+1) : ℝ)⁻¹ := by
    simp only [hg, mul_zero, add_zero]
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) ?_ _)
    exact_mod_cast (by omega : 2047 ≤ 2047 + off)
  refine (div_le_div_of_nonneg_right (by linarith : g 0 - g N ≤ (2047 ^ (m+1) : ℝ)⁻¹)
    m1.le).trans (le_of_eq ?_)
  field_simp

/-- The norm bound of `v ^ (-s)` over one parity past the cutoff. -/
noncomputable def Nf (s : ℕ) : ℝ :=
  Real.sqrt ((11/15) ^ (2*s) / (2 * ((2*s-1 : ℕ) : ℝ) * 2047 ^ (2*s-1)))

lemma v_low (j : ℕ) : 15 * (j:ℝ) / 11 ≤ v j := by
  have e : v j - 15 * (j:ℝ) / 11 = (π - 3) * (j:ℝ) * (5/11) := by
    unfold v a
    ring
  have : 0 ≤ (π - 3) * (j:ℝ) * (5/11) :=
    mul_nonneg (mul_nonneg (by linarith [Real.pi_gt_three]) (Nat.cast_nonneg _)) (by norm_num)
  linarith

lemma sum_v (s off N : ℕ) (hs : 1 ≤ s) :
    ∑ n ∈ range N, (1 / v (2049 + off + 2 * n) ^ s) ^ 2 ≤ Nf s ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * s = m + 2 := ⟨2 * s - 2, by omega⟩
  have hm1 : 2 * s - 1 = m + 1 := by omega
  have each : ∀ n, (1 / v (2049 + off + 2 * n) ^ s) ^ 2
      ≤ (11/15) ^ (2*s) * (1 / ((2049 + off + 2 * n : ℕ) : ℝ) ^ (m+2)) := by
    intro n
    set j := 2049 + off + 2 * n with hj
    have j0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have low := v_low j
    have l0 : (0:ℝ) < 15 * (j:ℝ) / 11 := by positivity
    rw [div_pow, one_pow, ← pow_mul, mul_comm s 2]
    refine (one_div_le_one_div_of_le (pow_pos l0 _)
      (pow_le_pow_left₀ l0.le low _)).trans (le_of_eq ?_)
    rw [← hm]
    have e : 15 * (j:ℝ) / 11 = (j:ℝ) / (11/15) := by ring
    rw [e, div_pow, one_div_div, mul_one_div]
  refine (sum_le_sum fun n _ => each n).trans ?_
  rw [← mul_sum]
  unfold Nf
  rw [Real.sq_sqrt (by positivity), hm1]
  have c : (((m+1 : ℕ)) : ℝ) = (m:ℝ) + 1 := by push_cast; ring
  rw [c, div_eq_mul_one_div ((11/15 : ℝ) ^ (2*s))]
  exact mul_le_mul_of_nonneg_left (sum_pow m off N) (by positivity)

/-! ## Adding the norms -/

lemma mink {σ : Type*} [Fintype σ] (N : ℕ) (u : ℕ → ℝ) (g : σ → ℕ → ℝ) (B : σ → ℝ)
    (hu : ∀ n, |u n| ≤ ∑ s, g s n) (hB : ∀ s, 0 ≤ B s)
    (hg : ∀ s, ∑ n ∈ range N, g s n ^ 2 ≤ B s ^ 2) :
    ∑ n ∈ range N, u n ^ 2 ≤ (∑ s, B s) ^ 2 := by
  have cross : ∀ s t, ∑ n ∈ range N, g s n * g t n ≤ B s * B t := by
    intro s t
    have cs := sum_mul_sq_le_sq_mul_sq (range N) (g s) (g t)
    have h : (∑ n ∈ range N, g s n * g t n) ^ 2 ≤ (B s * B t) ^ 2 := by
      rw [mul_pow]
      exact cs.trans (mul_le_mul (hg s) (hg t) (sum_nonneg fun _ _ => sq_nonneg _)
        (sq_nonneg _))
    exact (abs_le_of_sq_le_sq' h (mul_nonneg (hB s) (hB t))).2
  have each : ∀ n, u n ^ 2 ≤ ∑ s, ∑ t, g s n * g t n := by
    intro n
    have h := pow_le_pow_left₀ (abs_nonneg _) (hu n) 2
    rw [sq_abs] at h
    rwa [sq (∑ s, g s n), sum_mul_sum] at h
  refine (sum_le_sum fun n _ => each n).trans ?_
  rw [sum_comm, sq, sum_mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [sum_comm]
  exact sum_le_sum fun t _ => cross s t

/-! ## The tail bound from the moments and the pole terms -/

noncomputable def off : ℕ := if F.even then 0 else 1

noncomputable def jn (n : ℕ) : ℕ := 2049 + off F + 2 * n

noncomputable def seriesNorm (p : ℕ) : ℝ := ∑ s : Ix p, qc F x y s * Nf (pw s)

lemma jn_ge (n : ℕ) : 2049 ≤ jn F n := by
  unfold jn
  omega

lemma jn_par (n : ℕ) : -((-1 : ℝ) ^ jn F n) = sg F.even := by
  unfold jn off sg
  cases F.even
  · have e : 2049 + 1 + 2 * n = 2 * (1025 + n) := by ring
    simp [e, pow_mul]
  · have e : 2049 + 0 + 2 * n = 2 * (1024 + n) + 1 := by ring
    simp only [if_true]
    rw [e, pow_succ, pow_mul]
    norm_num

lemma qc_nonneg {p : ℕ} (s : Ix p) : 0 ≤ qc F x y s := by
  have r1 : (0:ℝ) ≤ 1 - rr := by
    unfold rr
    norm_num
  have f0 : 0 ≤ fac s.1 := by
    have h : ∀ i : Fin 3, 0 ≤ fac i := by
      intro i
      fin_cases i <;> norm_num [fac]
    exact h _
  have a0 : (0:ℝ) ≤ 2 / a := by
    unfold a
    norm_num
  unfold qc
  refine mul_nonneg (mul_nonneg a0 f0) ?_
  split_ifs
  · exact abs_nonneg _
  · exact div_nonneg (sum_nonneg fun k _ =>
      mul_nonneg (abs_nonneg _) (pow_nonneg (sq_nonneg _) _)) r1

theorem parity_bound (hF : ∀ k, freq F k ≤ 850) (p N : ℕ) (P : ℝ) (P0 : 0 ≤ P)
    (hP : ∑ n ∈ range N, polePart F x y mu (jn F n) ^ 2 ≤ P ^ 2) :
    ∑ n ∈ range N, E F x y mu (jn F n) ^ 2 ≤ (seriesNorm F x y p + P) ^ 2 := by
  have v0 : ∀ n, 0 < v (jn F n) := fun n => by
    have := v_big (jn_ge F n)
    linarith
  have h := mink (σ := Option (Ix p)) N (fun n => E F x y mu (jn F n))
    (fun o n => Option.elim o |polePart F x y mu (jn F n)|
      (fun s => qc F x y s / v (jn F n) ^ pw s))
    (fun o => Option.elim o P (fun s => qc F x y s * Nf (pw s)))
    (fun n => by
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some]
      rw [← maj_eq]
      have s := coef_split F x y mu hF p (jn F n) (jn_ge F n) (jn_par F n)
      have t := abs_add_le (E F x y mu (jn F n) - polePart F x y mu (jn F n))
        (polePart F x y mu (jn F n))
      rw [sub_add_cancel] at t
      linarith)
    (fun o => by
      cases o with
      | none => exact P0
      | some s => exact mul_nonneg (qc_nonneg F x y s) (Real.sqrt_nonneg _))
    (fun o => by
      cases o with
      | none =>
        simp only [Option.elim_none, sq_abs]
        exact hP
      | some s =>
        simp only [Option.elim_some]
        have e : ∀ n, (qc F x y s / v (jn F n) ^ pw s) ^ 2
            = qc F x y s ^ 2 * (1 / v (jn F n) ^ pw s) ^ 2 := by
          intro n
          rw [← mul_pow, mul_one_div]
        rw [sum_congr rfl fun n _ => e n, ← mul_sum, mul_pow]
        have s1 : 1 ≤ pw s := by
          unfold pw
          omega
        exact mul_le_mul_of_nonneg_left (sum_v (pw s) (off F) N s1) (sq_nonneg _))
  refine h.trans (le_of_eq ?_)
  rw [Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some]
  unfold seriesNorm
  rw [add_comm]

/-! ## The two fields of `Bounds` -/

lemma par_index (i : ℕ) (h : -((-1 : ℝ) ^ (i + 2049)) = F.s) :
    i ∈ Set.range (fun n => off F + 2 * n) := by
  have hs := F.hs
  unfold off
  rcases Nat.even_or_odd i with ⟨k, hk⟩ | ⟨k, hk⟩
  · have e : i + 2049 = 2 * (k + 1024) + 1 := by omega
    rw [e, pow_succ, pow_mul] at h
    cases hF : F.even
    · rw [hF] at hs
      rw [hs] at h
      norm_num at h
    · exact ⟨k, by simp; omega⟩
  · have e : i + 2049 = 2 * (k + 1025) := by omega
    rw [e, pow_mul] at h
    cases hF : F.even
    · exact ⟨k, by simp; omega⟩
    · rw [hF] at hs
      rw [hs] at h
      norm_num at h

lemma tail_le (hF : ∀ k, freq F k ≤ 850) (f : ℕ → ℝ) (p : ℕ) (P : ℝ) (P0 : 0 ≤ P)
    (hf : ∀ i, f i = if Tl F (i + 2049) then E F x y mu (i + 2049) else 0)
    (hP : ∀ N, ∑ n ∈ range N, polePart F x y mu (jn F n) ^ 2 ≤ P ^ 2) :
    ∑' i, f i ^ 2 ≤ (seriesNorm F x y p + P) ^ 2 := by
  have inj : Function.Injective (fun n => off F + 2 * n) := by
    intro m n h
    simp only at h
    omega
  have supp : Function.support (fun i => f i ^ 2) ⊆ Set.range (fun n => off F + 2 * n) := by
    intro i hi
    refine par_index F i ?_
    by_contra hc
    refine hi ?_
    show f i ^ 2 = 0
    rw [hf, if_neg (fun t => hc t.2.1), zero_pow two_ne_zero]
  rw [← inj.tsum_eq supp]
  refine Real.tsum_le_of_sum_range_le (fun n => sq_nonneg _) fun N => ?_
  refine (sum_le_sum fun n _ => ?_).trans (parity_bound F x y mu hF p N P P0 (hP N))
  have e : off F + 2 * n + 2049 = jn F n := by
    unfold jn
    omega
  rw [hf, e]
  split_ifs
  · exact le_refl _
  · rw [zero_pow two_ne_zero]
    exact sq_nonneg _

/-- Coefficient vectors of the pole trial and of the bank correction. -/
noncomputable def xf (d : Fin F.n → ℝ) : Gen F → ℝ :=
  cvec F d (fun _ => 0) ((1 - ∑ i, d i * c F (F.idx i)) / Bp F)

noncomputable def yq (q : Fin F.N → ℝ) : Gen F → ℝ :=
  cvec F (fun i => kap F q * c F (F.idx i)) q (-(kap F q))

noncomputable def xV (z : Fin F.n → ℝ) : Gen F → ℝ :=
  cvec F z (fun _ => 0) (-(∑ i, z i * (c F (F.idx i) / Bp F)))

theorem high_tail_of (hF : ∀ k, freq F k ≤ 850) (q : Fin F.N → ℝ) (d : Fin F.n → ℝ)
    (mu : ℝ) (p : ℕ) (P : ℝ) (P0 : 0 ≤ P)
    (hP : ∀ N, ∑ n ∈ range N, polePart F (xf F d) (yq F q) mu (jn F n) ^ 2 ≤ P ^ 2) :
    ∑' j, ec' F q d mu (j + 2049) ^ 2
      ≤ (seriesNorm F (xf F d) (yq F q) p + P) ^ 2 := by
  refine tail_le F (xf F d) (yq F q) mu hF (fun j => ec' F q d mu (j + 2049)) p P P0
    (fun i => ?_) hP
  have e : RD (f0 F d : D) (md (i + 2049))
        + TailWire.CD (qhat F q : D) (md (i + 2049)) - mu * c F (i + 2049)
      = E F (xf F d) (yq F q) mu (i + 2049) := by
    unfold E xf yq
    rw [← f0_eq, ← qhat_eq]
  unfold ec'
  rw [e]

theorem cross_tail_of (hF : ∀ k, freq F k ≤ 850) (Q : Matrix (Fin F.N) (Fin F.n) ℝ)
    (lam z : Fin F.n → ℝ) (p : ℕ) (P : ℝ) (P0 : 0 ≤ P)
    (hP : ∀ N, ∑ n ∈ range N,
      polePart F (xV F z) (-(yq F (Q.mulVec z))) (∑ i, lam i * z i) (jn F n) ^ 2 ≤ P ^ 2) :
    ∑' j, (∑ i, Zc F Q lam (j + 2049) i * z i) ^ 2
      ≤ (seriesNorm F (xV F z) (-(yq F (Q.mulVec z))) p + P) ^ 2 := by
  refine tail_le F (xV F z) (-(yq F (Q.mulVec z))) (∑ i, lam i * z i) hF
    (fun j => ∑ i, Zc F Q lam (j + 2049) i * z i) p P P0 (fun i => ?_) hP
  have neg : comb F (-(yq F (Q.mulVec z))) = -(M F Q z) := by
    have h : comb F (-(yq F (Q.mulVec z))) = -(comb F (yq F (Q.mulVec z))) := by
      unfold comb
      simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
    rw [h, M_eq, qhat_eq]
    rfl
  have e : phi F Q lam (i + 2049) z
      = E F (xV F z) (-(yq F (Q.mulVec z))) (∑ i, lam i * z i) (i + 2049) := by
    have vx : comb F (xV F z) = V F z := by
      unfold xV
      rw [← V_eq]
    have cd : TailWire.CD ((-(M F Q z) : paritySub D F.s) : D) (md (i + 2049))
        = -(TailWire.CD (M F Q z : D) (md (i + 2049))) := by
      rw [Submodule.coe_neg, map_neg, LinearMap.neg_apply]
    rw [phi_apply]
    unfold E
    rw [vx, neg, cd]
    ring
  rw [Zc_sum, e]

lemma le850_even (k : Fin evenFrame.n ⊕ Fin evenFrame.N) : freq evenFrame k ≤ 850 := by
  rcases k with i | j
  · have h : (i : ℕ) < 43 := i.isLt
    show 2 * (i : ℕ) + 1 ≤ 850
    omega
  · have h : (j : ℕ) < 382 := j.isLt
    show 2 * ((j : ℕ) + 43) + 1 ≤ 850
    omega

lemma le850_odd (k : Fin oddFrame.n ⊕ Fin oddFrame.N) : freq oddFrame k ≤ 850 := by
  rcases k with i | j
  · have h : (i : ℕ) < 42 := i.isLt
    show 2 * (i : ℕ) + 2 ≤ 850
    omega
  · have h : (j : ℕ) < 383 := j.isLt
    show 2 * ((j : ℕ) + 42) + 2 ≤ 850
    omega

end CRALP.FarSeries

#print axioms CRALP.FarSeries.coef_split
#print axioms CRALP.FarSeries.sum_v
#print axioms CRALP.FarSeries.parity_bound
#print axioms CRALP.FarSeries.high_tail_of
#print axioms CRALP.FarSeries.cross_tail_of
#print axioms CRALP.FarSeries.le850_even
#print axioms CRALP.FarSeries.le850_odd
