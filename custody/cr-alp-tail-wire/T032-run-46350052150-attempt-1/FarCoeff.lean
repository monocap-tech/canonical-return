import Represent

/-! The tail coefficients past the cutoff in closed form, and the two sine-factor bounds.
The Gamma sine factor is at most 4/5 in absolute value from frequency 2049 on, and the prime
phase sum is at most 4 everywhere. The combined coefficient of a Gamma-and-prime field and a
capped field is the split of record 123H, with no free sign choice left. -/

namespace CRALP.FarCoeff

open MeasureTheory Filter Finset CRALP.Assembly CRALP.Attachment CRALP.Tail CRALP.Comparator
  CRALP.Short CRALP.Reduce CRALP.Entries CRALP.GammaSine CRALP.GammaEntries CRALP.PoleGamma
  CRALP.Assemble CRALP.Represent CRALP.Coefficients
open scoped Real Topology BigOperators

/-! ## The Gamma sine factor -/

/-- The records' `AG_j`: the Gamma part of `AI_j`. -/
noncomputable def AG (e : Bool) (j : ℕ) : ℝ := v j * (Rs (v j) + sg e * Es (v j))

lemma AI_split (e : Bool) (j : ℕ) : AI e j = AG e j + th j := by
  unfold AI AG
  ring

lemma term_le_arctan (u : ℝ) (hu : 0 < u) (n : ℕ) :
    u / (bm (n+1) ^ 2 + u ^ 2)
      ≤ (Real.arctan (bm (n+1) / u) - Real.arctan (bm n / u)) / 2 := by
  have hstep : bm (n+1) = bm n + 2 := by
    unfold bm
    push_cast
    ring
  have hlt : bm n < bm (n+1) := by linarith
  have hd : ∀ y : ℝ, HasDerivAt (fun t => Real.arctan (t / u)) (u / (y ^ 2 + u ^ 2)) y := by
    intro y
    have h := ((hasDerivAt_id y).div_const u).arctan
    refine h.congr_deriv ?_
    simp only [id_eq]
    have h1 : u ≠ 0 := hu.ne'
    have h2 : y ^ 2 + u ^ 2 ≠ 0 := by positivity
    have h3 : 1 + (y / u) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hc : ContinuousOn (fun t => Real.arctan (t / u)) (Set.Icc (bm n) (bm (n+1))) :=
    fun y _ => (hd y).continuousAt.continuousWithinAt
  obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope (fun t => Real.arctan (t / u))
    (fun y => u / (y ^ 2 + u ^ 2)) hlt hc (fun y _ => hd y)
  have c0 : 0 ≤ c := le_trans (bm_pos n).le hc1.1.le
  have mono : u / (bm (n+1) ^ 2 + u ^ 2) ≤ u / (c ^ 2 + u ^ 2) := by
    refine div_le_div_of_nonneg_left hu.le (by positivity) ?_
    have := pow_le_pow_left₀ c0 hc1.2.le 2
    linarith
  have two : bm (n+1) - bm n = 2 := by linarith
  rw [two] at hc2
  rw [← hc2]
  exact mono

lemma res_le (u : ℝ) (hu : 0 < u) : u * Rs u ≤ 1 / u + π / 4 := by
  have h : HasSum (fun m => 1 / ((bm m) ^ 2 + u ^ 2)) (Rs u) := R_eq u hu.ne'
  have hm : HasSum (fun m => u / ((bm m) ^ 2 + u ^ 2)) (u * Rs u) :=
    (h.mul_left u).congr_fun fun m => by rw [mul_one_div]
  have t := (hasSum_nat_add_iff' (f := fun m => u / ((bm m) ^ 2 + u ^ 2)) 1).2 hm
  rw [Finset.sum_range_one] at t
  have first : u / ((bm 0) ^ 2 + u ^ 2) ≤ 1 / u := by
    rw [div_le_div_iff₀ (by positivity) hu]
    nlinarith [sq_nonneg (bm 0)]
  have tail : u * Rs u - u / ((bm 0) ^ 2 + u ^ 2) ≤ π / 4 := by
    rw [← t.tsum_eq]
    refine Real.tsum_le_of_sum_range_le (fun n => by positivity) fun N => ?_
    have step : ∑ n ∈ range N, u / (bm (n+1) ^ 2 + u ^ 2)
        ≤ ∑ n ∈ range N, (Real.arctan (bm (n+1) / u) - Real.arctan (bm n / u)) / 2 :=
      Finset.sum_le_sum fun n _ => term_le_arctan u hu n
    rw [← Finset.sum_div, Finset.sum_range_sub (fun n => Real.arctan (bm n / u))] at step
    have top := Real.arctan_lt_pi_div_two (bm N / u)
    have bot : 0 ≤ Real.arctan (bm 0 / u) :=
      Real.arctan_nonneg.mpr (div_nonneg (bm_pos 0).le hu.le)
    linarith
  linarith

lemma exp_geo (m : ℕ) : Real.exp (-(bm m) * (2 * a)) ≤ (1/2) * (1/2) ^ m := by
  have half : ∀ x : ℝ, 1 ≤ x → Real.exp (-x) ≤ 1/2 := by
    intro x hx
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ two_pos ?_
    have := Real.add_one_le_exp x
    linarith
  have e : -(bm m) * (2 * a) = -(11/10) + (m : ℝ) * (-(22/5)) := by
    unfold bm a
    ring
  rw [e, Real.exp_add, Real.exp_nat_mul]
  exact mul_le_mul (half _ (by norm_num))
    (pow_le_pow_left₀ (Real.exp_pos _).le (half _ (by norm_num)) m)
    (pow_nonneg (Real.exp_pos _).le _) (by norm_num)

lemma Es_nonneg (u : ℝ) : 0 ≤ Es u :=
  tsum_nonneg fun m => div_nonneg (Real.exp_pos _).le (by positivity)

lemma Es_le (u : ℝ) (hu : 0 < u) : Es u ≤ 1 / u ^ 2 := by
  have geo : HasSum (fun m : ℕ => (1/2 : ℝ) * (1/2) ^ m / u ^ 2) (1 / u ^ 2) := by
    have h := ((hasSum_geometric_two.mul_left (1/2 : ℝ))).div_const (u ^ 2)
    have e : (1/2 : ℝ) * 2 = 1 := by norm_num
    rwa [e] at h
  rw [← geo.tsum_eq]
  refine Summable.tsum_le_tsum (fun m => ?_) (Es_summable u) geo.summable
  have p : 0 < u ^ 2 := by positivity
  exact div_le_div₀ (by positivity) (exp_geo m) p
    (le_add_of_nonneg_left (sq_nonneg _))

lemma v_big {j : ℕ} (hj : 2049 ≤ j) : 2000 ≤ v j := by
  have h : (2049 : ℝ) ≤ j := by exact_mod_cast hj
  unfold v a
  rw [le_div_iff₀ (by norm_num)]
  have := mul_le_mul Real.pi_gt_three.le h (by norm_num) Real.pi_pos.le
  linarith

theorem abs_AG_le (e : Bool) (j : ℕ) (hj : 2049 ≤ j) : |AG e j| ≤ 4/5 := by
  have hv := v_big hj
  have u0 : 0 < v j := by linarith
  have R0 : 0 ≤ Rs (v j) := by
    have h : HasSum (fun m => 1 / ((bm m) ^ 2 + (v j) ^ 2)) (Rs (v j)) := R_eq (v j) u0.ne'
    exact h.nonneg fun m => by positivity
  have E0 := Es_nonneg (v j)
  have s : |sg e| = 1 := by cases e <;> simp [sg]
  have abs1 : |AG e j| ≤ v j * Rs (v j) + v j * Es (v j) := by
    unfold AG
    rw [abs_mul, abs_of_pos u0, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ u0.le
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, s, one_mul, abs_of_nonneg R0, abs_of_nonneg E0]
  have h1 := res_le (v j) u0
  have h2 : v j * Es (v j) ≤ 1 / v j := by
    refine (mul_le_mul_of_nonneg_left (Es_le (v j) u0) u0.le).trans (le_of_eq ?_)
    field_simp
  have h3 : 1 / v j ≤ 1 / 2000 := one_div_le_one_div_of_le (by norm_num) hv
  have h4 := Real.pi_lt_d4
  linarith

/-! ## The prime phase sum -/

lemma W_sum_le : ∑ n ∈ PrimeNorm.S, W n ≤ 4 := by
  have h : ∑ n ∈ PrimeNorm.S, W n ≤ ∑ n ∈ PrimeNorm.S, (PrimeNorm.wt n : ℝ) / 1000000 :=
    Finset.sum_le_sum fun n hn => PrimeNorm.weights n hn
  refine h.trans ?_
  simp [PrimeNorm.S, PrimeNorm.wt]
  norm_num

lemma abs_th_le (j : ℕ) : |th j| ≤ 4 := by
  unfold th
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans ?_ W_sum_le)
  refine Finset.sum_le_sum fun n _ => ?_
  rw [abs_mul, abs_of_nonneg (W_nonneg n)]
  exact mul_le_of_le_one_right (W_nonneg n) (Real.abs_sin_le_one _)

/-! ## The entries against a tail mode -/

/-- The records' `G_bj`: the Gamma entry between the pole function and a sine mode. -/
noncomputable def Gam (e : Bool) (j : ℕ) : ℝ :=
  gammaBracket 0 * cm e j + Lam j * (cm e j - b0 e / (Real.sqrt a * v j))
    - 2 * v j / Real.sqrt a * EsP e j

lemma R_mode (e : Bool) (i j : ℕ) (hi : 1 ≤ i) (hei : -((-1 : ℝ) ^ i) = sg e) (hj : 1 ≤ j)
    (hej : -((-1 : ℝ) ^ j) = sg e) (hij : i ≠ j) :
    R (mode i) (mode j)
      = -(2 / a) * (v j * AI e i - v i * AI e j) / (v j ^ 2 - v i ^ 2) := by
  have good : Good e (some i) := fun k hk => by
    obtain rfl : i = k := Option.some.inj hk
    exact ⟨hi, hei⟩
  have h : R (mode i) (mode j) = bE e (some i) (some j) - 2 * sg e * cm e i * cm e j :=
    R_entry e (some i) good j hj hej
  have b : bE e (some i) (some j) = bN e i j := if_neg hij
  rw [h, b]
  unfold bN
  ring

lemma R_pole (e : Bool) (j : ℕ) (hj : 1 ≤ j) (hej : -((-1 : ℝ) ^ j) = sg e) :
    R (poleFn e) (mode j) = Gam e j - pMP e j := by
  have good : Good e none := fun k hk => by cases hk
  have h : R (poleFn e) (mode j) = bMP e j - 2 * sg e * Bm e * cm e j :=
    R_entry e none good j hj hej
  rw [h]
  unfold bMP Gam pMP
  ring

lemma C_mode (e : Bool) (i j : ℕ) (hi : 1 ≤ i) (hei : -((-1 : ℝ) ^ i) = sg e) (hj : 1 ≤ j)
    (hej : -((-1 : ℝ) ^ j) = sg e) (hij : i ≠ j) :
    TailWire.Cf (mode i) (mode j)
      = -(2 / a) * (v j * th i - v i * th j) / (v j ^ 2 - v i ^ 2) := by
  have good : Good e (some i) := fun k hk => by
    obtain rfl : i = k := Option.some.inj hk
    exact ⟨hi, hei⟩
  have h : TailWire.Cf (mode i) (mode j) = cE e (some i) (some j) :=
    C_value e (some i) good j hj hej
  have b : cE e (some i) (some j) = -pN i j := if_neg hij
  have primes : pN i j = 2 / a * (v j * th i - v i * th j) / (v j ^ 2 - v i ^ 2) := by
    unfold pN th
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [h, b, primes]
  ring

lemma C_pole (e : Bool) (j : ℕ) (hj : 1 ≤ j) (hej : -((-1 : ℝ) ^ j) = sg e) :
    TailWire.Cf (poleFn e) (mode j) = Dcap j * cm e j - pMP e j := by
  have good : Good e none := fun k hk => by cases hk
  exact C_value e none good j hj hej

/-! ## The combined coefficient -/

variable (F : Frame)

/-- The frequency of a mode generator. -/
def freq : Fin F.n ⊕ Fin F.N → ℕ := Sum.elim F.idx F.bank

lemma lab_mode (k : Fin F.n ⊕ Fin F.N) : lab F (Sum.inl k) = some (freq F k) := by
  rcases k with i | j <;> rfl

lemma RD_comb (x : Gen F → ℝ) (f : D) :
    RD (comb F x : D) f = ∑ g, x g * R (fn F.even (lab F g)) (f : ℝ → ℝ) := by
  have e : (comb F x : D) = ∑ g, x g • (gen F g : D) := by
    unfold comb
    rw [Submodule.coe_sum]
    rfl
  rw [e, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  show x g * R ((gen F g : D) : ℝ → ℝ) (f : ℝ → ℝ) = _
  rw [gen_fn]

lemma CD_comb (x : Gen F → ℝ) (f : D) :
    TailWire.CD (comb F x : D) f
      = ∑ g, x g * TailWire.Cf (fn F.even (lab F g)) (f : ℝ → ℝ) := by
  have e : (comb F x : D) = ∑ g, x g • (gen F g : D) := by
    unfold comb
    rw [Submodule.coe_sum]
    rfl
  rw [e, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  show x g * TailWire.Cf ((gen F g : D) : ℝ → ℝ) (f : ℝ → ℝ) = _
  rw [gen_fn]

theorem coef_far (x y : Gen F → ℝ) (mu : ℝ) (j : ℕ) (hj : 1 ≤ j)
    (hej : -((-1 : ℝ) ^ j) = sg F.even) (hlt : ∀ k, freq F k < j) :
    RD (comb F x : D) (md j) + TailWire.CD (comb F y : D) (md j) - mu * c F j
      = -(2 / a) * v j * (∑ k, (x (Sum.inl k) * AG F.even (freq F k)
            + (x (Sum.inl k) + y (Sum.inl k)) * th (freq F k))
              / (v j ^ 2 - v (freq F k) ^ 2))
        + 2 / a * AG F.even j
            * (∑ k, x (Sum.inl k) * v (freq F k) / (v j ^ 2 - v (freq F k) ^ 2))
        + 2 / a * th j * (∑ k, (x (Sum.inl k) + y (Sum.inl k)) * v (freq F k)
            / (v j ^ 2 - v (freq F k) ^ 2))
        + x (Sum.inr ()) * Gam F.even j
        - (x (Sum.inr ()) + y (Sum.inr ())) * pMP F.even j
        + (y (Sum.inr ()) * Dcap j - mu) * cm F.even j := by
  have cj : c F j = cm F.even j := c_mode F j (by rw [← sg_s]; exact hej)
  have good_k : ∀ k, 1 ≤ freq F k ∧ -((-1 : ℝ) ^ freq F k) = sg F.even := fun k =>
    good F (Sum.inl k) (freq F k) (lab_mode F k)
  have key : ∀ k : Fin F.n ⊕ Fin F.N,
      x (Sum.inl k) * R (fn F.even (lab F (Sum.inl k))) (mode j)
        + y (Sum.inl k) * TailWire.Cf (fn F.even (lab F (Sum.inl k))) (mode j)
      = -(2 / a) * v j * ((x (Sum.inl k) * AG F.even (freq F k)
              + (x (Sum.inl k) + y (Sum.inl k)) * th (freq F k))
                / (v j ^ 2 - v (freq F k) ^ 2))
          + 2 / a * AG F.even j
              * (x (Sum.inl k) * v (freq F k) / (v j ^ 2 - v (freq F k) ^ 2))
          + 2 / a * th j * ((x (Sum.inl k) + y (Sum.inl k)) * v (freq F k)
              / (v j ^ 2 - v (freq F k) ^ 2)) := by
    intro k
    have g := good_k k
    have ne : freq F k ≠ j := (hlt k).ne
    rw [lab_mode]
    show x (Sum.inl k) * R (mode (freq F k)) (mode j)
        + y (Sum.inl k) * TailWire.Cf (mode (freq F k)) (mode j) = _
    rw [R_mode F.even _ j g.1 g.2 hj hej ne, C_mode F.even _ j g.1 g.2 hj hej ne,
      AI_split, AI_split]
    ring
  have pr : R (fn F.even (lab F (Sum.inr ()))) (mode j) = Gam F.even j - pMP F.even j :=
    R_pole F.even j hj hej
  have pc : TailWire.Cf (fn F.even (lab F (Sum.inr ()))) (mode j)
      = Dcap j * cm F.even j - pMP F.even j := C_pole F.even j hj hej
  have md_eq : ((md j : D) : ℝ → ℝ) = mode j := rfl
  rw [RD_comb, CD_comb, cj, md_eq]
  rw [Fintype.sum_sum_type
      (f := fun g : Gen F => x g * R (fn F.even (lab F g)) (mode j)),
    Fintype.sum_sum_type
      (f := fun g : Gen F => y g * TailWire.Cf (fn F.even (lab F g)) (mode j))]
  simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
  rw [pr, pc]
  have modes := Finset.sum_congr (s₁ := (univ : Finset (Fin F.n ⊕ Fin F.N))) rfl
    fun k _ => key k
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at modes ⊢
  linear_combination modes

/-! ## The two frames lie below the cutoff -/

lemma freq_even (k : Fin evenFrame.n ⊕ Fin evenFrame.N) : freq evenFrame k < 2049 := by
  rcases k with i | j
  · have h : (i : ℕ) < 43 := i.isLt
    show 2 * (i : ℕ) + 1 < 2049
    omega
  · have h : (j : ℕ) < 382 := j.isLt
    show 2 * ((j : ℕ) + 43) + 1 < 2049
    omega

lemma freq_odd (k : Fin oddFrame.n ⊕ Fin oddFrame.N) : freq oddFrame k < 2049 := by
  rcases k with i | j
  · have h : (i : ℕ) < 42 := i.isLt
    show 2 * (i : ℕ) + 2 < 2049
    omega
  · have h : (j : ℕ) < 383 := j.isLt
    show 2 * ((j : ℕ) + 42) + 2 < 2049
    omega

end CRALP.FarCoeff

#print axioms CRALP.FarCoeff.abs_AG_le
#print axioms CRALP.FarCoeff.abs_th_le
#print axioms CRALP.FarCoeff.coef_far
#print axioms CRALP.FarCoeff.freq_even
#print axioms CRALP.FarCoeff.freq_odd
