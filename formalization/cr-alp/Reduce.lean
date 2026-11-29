import Short

/-! The two tail inequalities of `Core` (`cross` and `high_residual`) reduced to statements
about individual coefficients: a representation of the pairing, a finite sum up to frequency
2048, and one bound on the coefficients beyond it. The representations are hypotheses. -/

namespace CRALP.Reduce

open MeasureTheory Filter Finset Topology CRALP.Assembly CRALP.Attachment CRALP.Tail
  CRALP.Comparator CRALP.Short

/-- Comparator weight left after the prime bound. -/
noncomputable def wt (j : ℕ) : ℝ := Dcap j - 21/8

/-- The weight beyond frequency 2048. -/
noncomputable def dc : ℝ := 227867307/125000000

lemma wt_pos (j : ℕ) : 0 < wt j := by
  have := dcap_floor j
  unfold wt
  linarith

lemma dc_pos : 0 < dc := by unfold dc; norm_num

lemma wt_tail (j : ℕ) : wt (j + 2049) = dc := by
  have h : Dcap (j + 2049) = 555992307/125000000 := by
    unfold Dcap
    repeat' rw [if_neg (by omega)]
  unfold wt dc
  rw [h]
  norm_num

/-! ## The comparator from below, coefficient by coefficient -/

lemma C_lower (s : ℝ) (r : paritySub D s) :
    Summable (fun j => wt j * coef ((r : D) : ℝ → ℝ) j ^ 2)
      ∧ ∑' j, wt j * coef ((r : D) : ℝ → ℝ) j ^ 2 ≤ TailWire.C s r r := by
  obtain ⟨f, hfdef⟩ : ∃ f : ℝ → ℝ, f = ((r : D) : ℝ → ℝ) := ⟨_, rfl⟩
  have hf : Dom f := by
    rw [hfdef]
    exact (r : D).2
  have hp := sine_parseval hf.1 hf.2.1
  have hd : Summable (fun j => Dcap j * coef f j ^ 2) :=
    (TailWire.diag_summable hf hf).congr fun j => by ring
  have hq : Summable (fun j => (21/8 : ℝ) * coef f j ^ 2) := hp.summable.mul_left _
  have e : (fun j => wt j * coef f j ^ 2)
      = fun j => Dcap j * coef f j ^ 2 - 21/8 * coef f j ^ 2 := by
    funext j
    unfold wt
    ring
  have hC : TailWire.C s r r = TailWire.Cf f f := by
    rw [hfdef]
    rfl
  have hP := PrimeNorm.prime_term_bound hf.1 hf.2.1
  rw [← hfdef]
  refine ⟨by rw [e]; exact hd.sub hq, ?_⟩
  rw [e, hd.tsum_sub hq, tsum_mul_left, hp.tsum_eq, hC, TailWire.Cf_diag]
  have := le_trans (le_abs_self _) hP
  linarith

/-! ## Weighted Cauchy-Schwarz for series -/

lemma tsum_cs (e x w : ℕ → ℝ) (hw : ∀ j, 0 < w j)
    (he : Summable (fun j => e j ^ 2 / w j)) (hx : Summable (fun j => w j * x j ^ 2)) :
    (∑' j, e j * x j) ^ 2 ≤ (∑' j, e j ^ 2 / w j) * ∑' j, w j * x j ^ 2 := by
  have hs : Summable (fun j => e j * x j) := by
    refine Summable.of_norm_bounded (he.add hx) fun j => ?_
    have h0 := hw j
    rw [Real.norm_eq_abs, abs_mul]
    have key : |e j| * |x j| * w j ≤ e j ^ 2 + w j ^ 2 * x j ^ 2 := by
      have h1 := sq_nonneg (|e j| - w j * |x j|)
      have h2 : (0:ℝ) ≤ w j * (|e j| * |x j|) :=
        mul_nonneg h0.le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      have h3 : (|e j| - w j * |x j|) ^ 2
          = e j ^ 2 + w j ^ 2 * x j ^ 2 - 2 * (w j * (|e j| * |x j|)) := by
        rw [sub_sq, mul_pow, sq_abs, sq_abs]
        ring
      nlinarith
    have e1 : e j ^ 2 / w j + w j * x j ^ 2 = (e j ^ 2 + w j ^ 2 * x j ^ 2) / w j := by
      field_simp
    rw [e1, le_div_iff₀ h0]
    exact key
  refine le_of_tendsto_of_tendsto' (hs.hasSum.tendsto_sum_nat.pow 2)
    (he.hasSum.tendsto_sum_nat.mul hx.hasSum.tendsto_sum_nat) fun N => ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq (range N)
    (fun j => e j / Real.sqrt (w j)) (fun j => Real.sqrt (w j) * x j)
  have h1 : ∀ j, e j / Real.sqrt (w j) * (Real.sqrt (w j) * x j) = e j * x j := by
    intro j
    have : Real.sqrt (w j) ≠ 0 := (Real.sqrt_pos.mpr (hw j)).ne'
    field_simp
  have h2 : ∀ j, (e j / Real.sqrt (w j)) ^ 2 = e j ^ 2 / w j := by
    intro j
    rw [div_pow, Real.sq_sqrt (hw j).le]
  have h3 : ∀ j, (Real.sqrt (w j) * x j) ^ 2 = w j * x j ^ 2 := by
    intro j
    rw [mul_pow, Real.sq_sqrt (hw j).le]
  simp only [h1, h2, h3] at h
  exact h

/-- A pairing with coefficients `e` is controlled by the comparator. -/
lemma pairing_bound (s : ℝ) (r : paritySub D s) (e : ℕ → ℝ) (K : ℝ)
    (he : Summable (fun j => e j ^ 2 / wt j)) (hK : ∑' j, e j ^ 2 / wt j ≤ K) :
    (∑' j, e j * coef ((r : D) : ℝ → ℝ) j) ^ 2 ≤ K * TailWire.C s r r := by
  obtain ⟨hx, hC⟩ := C_lower s r
  have h := tsum_cs e (coef ((r : D) : ℝ → ℝ)) wt wt_pos he hx
  have n1 : 0 ≤ ∑' j, e j ^ 2 / wt j :=
    tsum_nonneg fun j => div_nonneg (sq_nonneg _) (wt_pos j).le
  have n2 : 0 ≤ ∑' j, wt j * coef ((r : D) : ℝ → ℝ) j ^ 2 :=
    tsum_nonneg fun j => mul_nonneg (wt_pos j).le (sq_nonneg _)
  exact le_trans h (mul_le_mul hK hC n2 (le_trans n1 hK))

/-! ## Split at frequency 2048 -/

lemma split_bound (e : ℕ → ℝ) (t : ℝ) (hs : Summable (fun j => e (j + 2049) ^ 2))
    (ht : ∑' j, e (j + 2049) ^ 2 ≤ t) :
    Summable (fun j => e j ^ 2 / wt j)
      ∧ ∑' j, e j ^ 2 / wt j ≤ ∑ j ∈ range 2049, e j ^ 2 / wt j + t / dc := by
  have etail : (fun j => e (j + 2049) ^ 2 / wt (j + 2049))
      = fun j => e (j + 2049) ^ 2 / dc := by
    funext j
    rw [wt_tail]
  have hst : Summable (fun j => e (j + 2049) ^ 2 / wt (j + 2049)) := by
    rw [etail]
    exact hs.div_const _
  have hall : Summable (fun j => e j ^ 2 / wt j) :=
    (summable_nat_add_iff (f := fun j => e j ^ 2 / wt j) 2049).mp hst
  refine ⟨hall, ?_⟩
  rw [← hall.sum_add_tsum_nat_add 2049, etail, tsum_div_const]
  have := div_le_div_of_nonneg_right ht dc_pos.le
  linarith

/-! ## The smaller input -/

/-- `Core` with the two tail inequalities replaced by coefficient statements. `Z` holds the
coefficients of the response residual and `e` those of the trial residual. -/
structure Coeffs (F : Frame) (ρ uMax xMax : ℝ) where
  Q : Matrix (Fin F.N) (Fin F.n) ℝ
  q : Fin F.N → ℝ
  d : Fin F.n → ℝ
  Hm : (Fin F.n → ℝ) → ℝ
  β : ℝ
  beta_nonneg : 0 ≤ β
  Hfloor : ∃ h : ℝ, 0 < h ∧ ∀ z, h * ∑ i, z i ^ 2 ≤ Hm z
  corrected : ∀ z, Hm z ≤
    B (V F z : D) (V F z : D) - 2 * B (V F z : D) (M F Q z : D)
      + TailWire.C F.s (M F Q z) (M F Q z)
  Z : ℕ → Fin F.n → ℝ
  p : ℝ
  τ : ℝ
  cross_rep : ∀ z, ∀ r ∈ T F,
    B (V F z : D) (r : D) - TailWire.C F.s (M F Q z) r
      = ∑' j, (∑ i, Z j i * z i) * coef ((r : D) : ℝ → ℝ) j
  cross_prefix : ∀ z, ∑ j ∈ range 2049, (∑ i, Z j i * z i) ^ 2 / wt j ≤ p * Hm z
  cross_summable : ∀ z : Fin F.n → ℝ, Summable (fun j => (∑ i, Z (j + 2049) i * z i) ^ 2)
  cross_tail : ∀ z : Fin F.n → ℝ, ∑' j, (∑ i, Z (j + 2049) i * z i) ^ 2 ≤ τ * Hm z
  cross_ratio : p + τ / dc ≤ ρ
  e : ℕ → ℝ
  t : ℝ
  high_rep : ∀ r ∈ T F,
    B (f0 F d : D) (r : D) + TailWire.C F.s (qhat F q) r
      = ∑' j, e j * coef ((r : D) : ℝ → ℝ) j
  high_summable : Summable (fun j => e (j + 2049) ^ 2)
  high_tail : ∑' j, e (j + 2049) ^ 2 ≤ t
  low_residual : ∀ z,
    (B (f0 F d : D) (V F z : D) - B (f0 F d : D) (M F Q z : D)
      + B (V F z : D) (qhat F q : D) - TailWire.C F.s (qhat F q) (M F Q z))^2
      ≤ β * Hm z
  value_pos : 0 < B (f0 F d : D) (f0 F d : D) + 2 * B (f0 F d : D) (qhat F q : D)
    + TailWire.C F.s (qhat F q) (qhat F q)
  U_le : ∑ j ∈ range 2049, e j ^ 2 / wt j + t / dc
    ≤ uMax * (B (f0 F d : D) (f0 F d : D) + 2 * B (f0 F d : D) (qhat F q : D)
      + TailWire.C F.s (qhat F q) (qhat F q))
  beta_le : β ≤ (1 - ρ) * xMax
    * (B (f0 F d : D) (f0 F d : D) + 2 * B (f0 F d : D) (qhat F q : D)
      + TailWire.C F.s (qhat F q) (qhat F q))

variable {F : Frame} {ρ uMax xMax : ℝ}

/-- The trial-residual ceiling is the prefix sum plus the tail bound. -/
noncomputable def Coeffs.U (K : Coeffs F ρ uMax xMax) : ℝ :=
  ∑ j ∈ range 2049, K.e j ^ 2 / wt j + K.t / dc

lemma Coeffs.U_nonneg (K : Coeffs F ρ uMax xMax) : 0 ≤ K.U := by
  have ht : 0 ≤ K.t := le_trans (tsum_nonneg fun _ => sq_nonneg _) K.high_tail
  exact add_nonneg
    (sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (wt_pos j).le)
    (div_nonneg ht dc_pos.le)

lemma Coeffs.high_residual (K : Coeffs F ρ uMax xMax) : ∀ r ∈ T F,
    (B (f0 F K.d : D) (r : D) + TailWire.C F.s (qhat F K.q) r)^2
      ≤ K.U * TailWire.C F.s r r := by
  intro r hr
  obtain ⟨hs, hle⟩ := split_bound K.e K.t K.high_summable K.high_tail
  rw [K.high_rep r hr]
  exact pairing_bound F.s r K.e K.U hs hle

lemma Coeffs.cross (K : Coeffs F ρ uMax xMax) : ∀ z, ∀ r ∈ T F,
    (B (V F z : D) (r : D) - TailWire.C F.s (M F K.Q z) r)^2
      ≤ ρ * K.Hm z * TailWire.C F.s r r := by
  intro z r hr
  have hH : 0 ≤ K.Hm z := by
    obtain ⟨h, h0, hh⟩ := K.Hfloor
    exact le_trans (mul_nonneg h0.le (sum_nonneg fun _ _ => sq_nonneg _)) (hh z)
  obtain ⟨hs, hle⟩ := split_bound (fun j => ∑ i, K.Z j i * z i) (K.τ * K.Hm z)
    (K.cross_summable z) (K.cross_tail z)
  have hK : ∑' j, (∑ i, K.Z j i * z i) ^ 2 / wt j ≤ ρ * K.Hm z := by
    refine le_trans hle ?_
    have h1 := K.cross_prefix z
    have h2 := mul_le_mul_of_nonneg_right K.cross_ratio hH
    have e : (K.p + K.τ / dc) * K.Hm z = K.p * K.Hm z + K.τ * K.Hm z / dc := by ring
    linarith
  rw [K.cross_rep z r hr]
  exact pairing_bound F.s r (fun j => ∑ i, K.Z j i * z i) (ρ * K.Hm z) hs hK

noncomputable def Coeffs.core (K : Coeffs F ρ uMax xMax) : Core F ρ uMax xMax where
  Q := K.Q
  q := K.q
  d := K.d
  Hm := K.Hm
  U := K.U
  β := K.β
  U_nonneg := K.U_nonneg
  beta_nonneg := K.beta_nonneg
  Hfloor := K.Hfloor
  corrected := K.corrected
  cross := K.cross
  high_residual := K.high_residual
  low_residual := K.low_residual
  value_pos := K.value_pos
  U_le := K.U_le
  beta_le := K.beta_le

/-- CONDITIONAL on the two `Coeffs` inputs only. -/
theorem fixed_collar_from_coeffs
    (even : Coeffs evenFrame (51/100) (43/100) (1 / 100000000000000000000))
    (odd : Coeffs oddFrame (45/100) (39/100) (1 / 100000000000000000000)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f, Dom f → ε * (normSq f + elog f) ≤ Wlit f :=
  fixed_collar_from_core even.core odd.core

end CRALP.Reduce

#print axioms CRALP.Reduce.wt_tail
#print axioms CRALP.Reduce.C_lower
#print axioms CRALP.Reduce.tsum_cs
#print axioms CRALP.Reduce.split_bound
#print axioms CRALP.Reduce.fixed_collar_from_coeffs
