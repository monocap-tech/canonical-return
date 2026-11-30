import Entries

/-! The Gamma term between sine modes of one parity, and with it every sine-sine entry of the
form. The off-diagonal formula is the polarisation of `GammaSine.gamma_sine`; the shapes are
those of `Hss` in the 046 program. -/

namespace CRALP.GammaEntries

open MeasureTheory Filter Finset CRALP.Assembly CRALP.Attachment CRALP.GammaSine
  CRALP.Coefficients CRALP.Entries
open scoped Real ComplexConjugate Topology BigOperators

/-! ## The coefficient functions -/

/-- The resolvent sum over `beta_m`, through the digamma function. -/
noncomputable def Rs (u : ℝ) : ℝ := (Complex.digamma (zv u)).im / (2 * u)

/-- The squared resolvent sum, through digamma and its derivative. -/
noncomputable def R2s (u : ℝ) : ℝ :=
  (Complex.digamma (zv u)).im / (4 * u ^ 3)
    - (deriv Complex.digamma (zv u)).re / (8 * u ^ 2)

/-- The exponentially weighted resolvent sums. -/
noncomputable def Es (u : ℝ) : ℝ := ∑' m, Real.exp (-(bm m) * (2 * a)) / ((bm m) ^ 2 + u ^ 2)

noncomputable def E2s (u : ℝ) : ℝ :=
  ∑' m, Real.exp (-(bm m) * (2 * a)) / ((bm m) ^ 2 + u ^ 2) ^ 2

lemma exp_le (m : ℕ) : Real.exp (-(bm m) * (2 * a)) ≤ 1 := by
  refine Real.exp_le_one_iff.mpr ?_
  have := mul_pos (bm_pos m) (mul_pos two_pos a_pos')
  linarith

lemma Es_summable (u : ℝ) :
    Summable (fun m => Real.exp (-(bm m) * (2 * a)) / ((bm m) ^ 2 + u ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) (summable_res u)
  · exact div_nonneg (Real.exp_pos _).le (den_pos u m).le
  · exact div_le_div_of_nonneg_right (exp_le m) (den_pos u m).le

lemma sq_summable (u : ℝ) (hu : u ≠ 0) :
    Summable (fun m => 1 / ((bm m) ^ 2 + u ^ 2) ^ 2) := (R2_eq u hu).summable

lemma E2s_summable (u : ℝ) (hu : u ≠ 0) :
    Summable (fun m => Real.exp (-(bm m) * (2 * a)) / ((bm m) ^ 2 + u ^ 2) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) (sq_summable u hu)
  · exact div_nonneg (Real.exp_pos _).le (sq_nonneg _)
  · exact div_le_div_of_nonneg_right (exp_le m) (sq_nonneg _)

/-! ## The Gamma integral is bilinear -/

lemma gamma_self (f : ℝ → ℝ) (r : ℝ) :
    gammaInt f f r = ‖FT f (r : ℂ)‖ ^ 2 * gammaBracket r := by
  unfold gammaInt
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma gamma_comm (f g : ℝ → ℝ) (r : ℝ) : gammaInt f g r = gammaInt g f r := by
  unfold gammaInt
  congr 1
  rw [Complex.mul_re, Complex.mul_re, Complex.conj_re, Complex.conj_re,
    Complex.conj_im, Complex.conj_im]
  ring

lemma gamma_add {f f' g : ℝ → ℝ} (hf : Dom f) (hf' : Dom f') (r : ℝ) :
    gammaInt (f + f') g r = gammaInt f g r + gammaInt f' g r := by
  unfold gammaInt
  rw [FT_add hf hf', add_mul, Complex.add_re, add_mul]

lemma gamma_polar {f g : ℝ → ℝ} (hf : Dom f) (hg : Dom g) :
    ∫ r : ℝ, gammaInt (f + g) (f + g) r
      = (∫ r : ℝ, gammaInt f f r) + 2 * (∫ r : ℝ, gammaInt f g r)
        + ∫ r : ℝ, gammaInt g g r := by
  have e : ∀ r : ℝ, gammaInt (f + g) (f + g) r
      = gammaInt f f r + 2 * gammaInt f g r + gammaInt g g r := by
    intro r
    rw [gamma_add hf hg, gamma_comm f (f + g), gamma_comm g (f + g), gamma_add hf hg,
      gamma_add hf hg, gamma_comm g f]
    ring
  have i1 : Integrable (fun r => gammaInt f f r) := gamma_int hf hf
  have i2 : Integrable (fun r => 2 * gammaInt f g r) := (gamma_int hf hg).const_mul 2
  have i3 : Integrable (fun r => gammaInt g g r) := gamma_int hg hg
  have i12 : Integrable (fun r => gammaInt f f r + 2 * gammaInt f g r) := i1.add i2
  rw [integral_congr_ae (Eventually.of_forall e), integral_add i12 i3, integral_add i1 i2,
    integral_const_mul]

/-! ## One mode and two modes -/

lemma q_one (j : ℕ) : GammaSine.q {j} (fun _ => 1) = mode j := by
  funext x
  unfold GammaSine.q
  rw [Finset.sum_singleton, one_mul]

lemma q_two (i j : ℕ) (hij : i ≠ j) :
    GammaSine.q {i, j} (fun _ => 1) = mode i + mode j := by
  funext x
  unfold GammaSine.q
  rw [Finset.sum_pair hij, one_mul, one_mul, Pi.add_apply]

lemma bdry_one (ε β : ℝ) (j : ℕ) :
    bdry {j} (fun _ => 1) ε β
      = 2 / a * (1 - ε * Real.exp (-β * (2 * a))) * (v j / (β ^ 2 + v j ^ 2)) ^ 2 := by
  unfold bdry rowSum
  rw [Finset.sum_singleton, one_mul]

lemma bdry_two (ε β : ℝ) (i j : ℕ) (hij : i ≠ j) :
    bdry {i, j} (fun _ => 1) ε β
      = 2 / a * (1 - ε * Real.exp (-β * (2 * a)))
        * (v i / (β ^ 2 + v i ^ 2) + v j / (β ^ 2 + v j ^ 2)) ^ 2 := by
  unfold bdry rowSum
  rw [Finset.sum_pair hij, one_mul, one_mul]

lemma one_mode (j : ℕ) (hj : 1 ≤ j) :
    Summable (fun m => bdry {j} (fun _ => 1) ((-1) ^ j) (bm m)) ∧
    (1 / (2 * π)) * ∫ r : ℝ, gammaInt (mode j) (mode j) r
      = gammaBracket (v j) - ∑' m, bdry {j} (fun _ => 1) ((-1) ^ j) (bm m) := by
  have h := gamma_sine {j} (fun _ => 1) (fun k hk => by rw [Finset.mem_singleton.mp hk]; exact hj)
    (ε := (-1) ^ j) (fun k hk => by rw [Finset.mem_singleton.mp hk]) (sign_sq j)
  rw [q_one, Finset.sum_singleton, one_pow, one_mul] at h
  refine ⟨h.2.1, ?_⟩
  rw [integral_congr_ae (Eventually.of_forall fun r => gamma_self (mode j) r)]
  exact h.2.2

lemma two_modes (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j)
    (hp : (-1 : ℝ) ^ i = (-1) ^ j) :
    Summable (fun m => bdry {i, j} (fun _ => 1) ((-1) ^ j) (bm m)) ∧
    (1 / (2 * π)) * ∫ r : ℝ, gammaInt (mode i + mode j) (mode i + mode j) r
      = gammaBracket (v i) + gammaBracket (v j)
        - ∑' m, bdry {i, j} (fun _ => 1) ((-1) ^ j) (bm m) := by
  have h1 : ∀ k ∈ ({i, j} : Finset ℕ), 1 ≤ k := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hi
    · rw [Finset.mem_singleton.mp hk]; exact hj
  have h2 : ∀ k ∈ ({i, j} : Finset ℕ), (-1 : ℝ) ^ k = (-1) ^ j := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hp
    · rw [Finset.mem_singleton.mp hk]
  have h := gamma_sine {i, j} (fun _ => 1) h1 (ε := (-1) ^ j) h2 (sign_sq j)
  rw [q_two i j hij, Finset.sum_pair hij, one_pow, one_mul, one_mul] at h
  refine ⟨h.2.1, ?_⟩
  rw [integral_congr_ae (Eventually.of_forall fun r => gamma_self (mode i + mode j) r)]
  exact h.2.2

/-! ## The Gamma entries -/

theorem gamma_diag (j : ℕ) (hj : 1 ≤ j) :
    (1 / (2 * π)) * ∫ r : ℝ, gammaInt (mode j) (mode j) r
      = gammaBracket (v j)
        - 2 / a * v j ^ 2 * (R2s (v j) - (-1) ^ j * E2s (v j)) := by
  have u0 : v j ≠ 0 := (v_pos hj).ne'
  have hR : HasSum (fun m => 1 / ((bm m) ^ 2 + v j ^ 2) ^ 2) (R2s (v j)) := R2_eq (v j) u0
  have hE : HasSum (fun m => Real.exp (-(bm m) * (2 * a)) / ((bm m) ^ 2 + v j ^ 2) ^ 2)
      (E2s (v j)) := (E2s_summable (v j) u0).hasSum
  have hs : HasSum (fun m => bdry {j} (fun _ => 1) ((-1) ^ j) (bm m))
      (2 / a * v j ^ 2 * (R2s (v j) - (-1) ^ j * E2s (v j))) := by
    refine ((hR.sub (hE.mul_left ((-1) ^ j))).mul_left (2 / a * v j ^ 2)).congr_fun
      (fun m => ?_)
    rw [bdry_one, div_pow]
    ring
  rw [(one_mode j hj).2, hs.tsum_eq]

theorem gamma_ne (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j)
    (hp : (-1 : ℝ) ^ i = (-1) ^ j) :
    (1 / (2 * π)) * ∫ r : ℝ, gammaInt (mode i) (mode j) r
      = -(2 / a) * (v j * (v i * (Rs (v i) - (-1) ^ j * Es (v i)))
          - v i * (v j * (Rs (v j) - (-1) ^ j * Es (v j)))) / (v j ^ 2 - v i ^ 2) := by
  have u0 : v i ≠ 0 := (v_pos hi).ne'
  have w0 : v j ≠ 0 := (v_pos hj).ne'
  have vne : v i ≠ v j := by
    intro e
    apply hij
    have e2 : (i : ℝ) * π = (j : ℝ) * π := by
      rw [← v_mul i, ← v_mul j, e]
    exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero e2
  have q0 : v j ^ 2 - v i ^ 2 ≠ 0 := by
    have e : v j ^ 2 - v i ^ 2 = (v j - v i) * (v i + v j) := by ring
    rw [e]
    exact mul_ne_zero (sub_ne_zero.mpr vne.symm) (add_pos (v_pos hi) (v_pos hj)).ne'
  have part : ∀ x : ℝ, x ≠ 0 →
      HasSum (fun m => 1 / ((bm m) ^ 2 + x ^ 2)
          - (-1) ^ j * (Real.exp (-(bm m) * (2 * a)) / ((bm m) ^ 2 + x ^ 2)))
        (Rs x - (-1) ^ j * Es x) := by
    intro x hx
    have hR : HasSum (fun m => 1 / ((bm m) ^ 2 + x ^ 2)) (Rs x) := R_eq x hx
    exact hR.sub ((Es_summable x).hasSum.mul_left _)
  have cross : HasSum (fun m => (bdry {i, j} (fun _ => 1) ((-1) ^ j) (bm m)
        - bdry {i} (fun _ => 1) ((-1) ^ j) (bm m)
        - bdry {j} (fun _ => 1) ((-1) ^ j) (bm m)) / 2)
      (2 / a * (v i * v j) / (v j ^ 2 - v i ^ 2)
        * ((Rs (v i) - (-1) ^ j * Es (v i)) - (Rs (v j) - (-1) ^ j * Es (v j)))) := by
    refine (((part (v i) u0).sub (part (v j) w0)).mul_left
      (2 / a * (v i * v j) / (v j ^ 2 - v i ^ 2))).congr_fun (fun m => ?_)
    have d1 := (den_pos (v i) m).ne'
    have d2 := (den_pos (v j) m).ne'
    have ha := a_pos'.ne'
    rw [bdry_two _ _ i j hij, bdry_one, bdry_one]
    field_simp
    ring
  have two := two_modes i j hi hj hij hp
  have oi := one_mode i hi
  rw [hp] at oi
  have oj := one_mode j hj
  have tot := ((two.1.hasSum.sub oi.1.hasSum).sub oj.1.hasSum).div_const 2
  have val := tot.unique cross
  have pol := gamma_polar (mode_dom i) (mode_dom j)
  have lhs : (1 / (2 * π)) * ∫ r : ℝ, gammaInt (mode i) (mode j) r
      = ((1 / (2 * π)) * (∫ r : ℝ, gammaInt (mode i + mode j) (mode i + mode j) r)
          - (1 / (2 * π)) * (∫ r : ℝ, gammaInt (mode i) (mode i) r)
          - (1 / (2 * π)) * ∫ r : ℝ, gammaInt (mode j) (mode j) r) / 2 := by
    rw [pol]
    ring
  rw [lhs, two.2, oi.2, oj.2]
  have fin : -(2 / a) * (v j * (v i * (Rs (v i) - (-1) ^ j * Es (v i)))
        - v i * (v j * (Rs (v j) - (-1) ^ j * Es (v j)))) / (v j ^ 2 - v i ^ 2)
      = -(2 / a * (v i * v j) / (v j ^ 2 - v i ^ 2)
          * ((Rs (v i) - (-1) ^ j * Es (v i)) - (Rs (v j) - (-1) ^ j * Es (v j)))) := by
    ring
  rw [fin, ← val]
  ring

/-! ## The sine-sine entries of the form -/

/-- The records' `c_j`. -/
noncomputable def cm (e : Bool) (j : ℕ) : ℝ :=
  2 * v j * P e (-a) / (Real.sqrt a * (v j ^ 2 + 1/4))

/-- The prime phase sum, the records' `theta_j`. -/
noncomputable def th (j : ℕ) : ℝ := ∑ n ∈ PrimeNorm.S, W n * Real.sin (v j * Real.log n)

/-- The records' `AI_j`. The sign `(-1)^j` is `-(sg e)` on the parity `e`. -/
noncomputable def AI (e : Bool) (j : ℕ) : ℝ :=
  v j * (Rs (v j) - -(sg e) * Es (v j)) + th j

lemma sign_of {e : Bool} {j : ℕ} (h : -((-1 : ℝ) ^ j) = sg e) : (-1 : ℝ) ^ j = -(sg e) := by
  rw [← h, neg_neg]

lemma mode_pole_par {e : Bool} {j : ℕ} (h : -((-1 : ℝ) ^ j) = sg e) (x : ℝ) :
    mode j (-x) = sg e * mode j x := by
  rw [mode_par, h]

theorem form_ne (e : Bool) (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j)
    (hei : -((-1 : ℝ) ^ i) = sg e) (hej : -((-1 : ℝ) ^ j) = sg e) :
    Wb (mode i) (mode j)
      = 2 * sg e * cm e i * cm e j
        + -(2 / a) * (v j * AI e i - v i * AI e j) / (v j ^ 2 - v i ^ 2) := by
  have hp : (-1 : ℝ) ^ i = (-1) ^ j := by rw [sign_of hei, sign_of hej]
  have primes : ∑ n ∈ PrimeNorm.S, W n * (2 / a * (v j * Real.sin (v i * Real.log n)
        - v i * Real.sin (v j * Real.log n)) / (v j ^ 2 - v i ^ 2))
      = 2 / a * (v j * th i - v i * th j) / (v j ^ 2 - v i ^ 2) := by
    unfold th
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun n _ => by ring
  unfold Wb
  rw [pole_term (mode_dom i) (mode_dom j) e (mode_pole_par hei) (mode_pole_par hej),
    pole_moment e i hei, pole_moment e j hej, prime_modes_ne i j hi hj hij hp, primes,
    gamma_ne i j hi hj hij hp, sign_of hej]
  unfold cm AI
  ring

theorem form_diag (e : Bool) (j : ℕ) (hj : 1 ≤ j) (hej : -((-1 : ℝ) ^ j) = sg e) :
    Wb (mode j) (mode j)
      = 2 * sg e * cm e j * cm e j
        - (∑ n ∈ PrimeNorm.S, W n * (((2*a - Real.log n) * Real.cos (v j * Real.log n)
            + Real.sin (v j * Real.log n) / v j) / a))
        + (gammaBracket (v j)
          - 2 / a * v j ^ 2 * (R2s (v j) - -(sg e) * E2s (v j))) := by
  unfold Wb
  rw [pole_term (mode_dom j) (mode_dom j) e (mode_pole_par hej) (mode_pole_par hej),
    pole_moment e j hej, prime_modes_diag j hj, gamma_diag j hj, sign_of hej]
  unfold cm
  ring

end CRALP.GammaEntries

#print axioms CRALP.GammaEntries.gamma_polar
#print axioms CRALP.GammaEntries.gamma_diag
#print axioms CRALP.GammaEntries.gamma_ne
#print axioms CRALP.GammaEntries.form_ne
#print axioms CRALP.GammaEntries.form_diag
