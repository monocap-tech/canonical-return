import FarPole

/-! The matrix side of the far tail. Both far-tail inequalities of `Bounds` are discharged:
the cross tail from per-column quantities in a basis with `sum u^2 <= kappa * Hm (W u)`, the high
tail from the per-vector bound. -/

namespace CRALP.FarMatrix

open Finset Matrix CRALP.Assembly CRALP.Attachment CRALP.Tail CRALP.Comparator
  CRALP.Short CRALP.Reduce CRALP.Entries CRALP.GammaSine CRALP.GammaEntries CRALP.PoleGamma
  CRALP.Assemble CRALP.Represent CRALP.FarCoeff CRALP.FarSeries CRALP.FarPole
open scoped Real BigOperators Classical

/-! ## Linearity in the coefficient vectors -/

variable (F : Frame)

lemma xV_add (z z' : Fin F.n → ℝ) : xV F (z + z') = xV F z + xV F z' := by
  funext g
  rcases g with (i | j) | w
  · simp [xV, cvec]
  · simp [xV, cvec]
  · simp only [xV, cvec, Sum.elim_inr, Pi.add_apply, add_mul, sum_add_distrib]
    ring

lemma xV_smul (r : ℝ) (z : Fin F.n → ℝ) : xV F (r • z) = r • xV F z := by
  funext g
  rcases g with (i | j) | w
  · simp [xV, cvec]
  · simp [xV, cvec]
  · simp only [xV, cvec, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
    ring

lemma kap_add (q q' : Fin F.N → ℝ) : kap F (q + q') = kap F q + kap F q' := by
  unfold kap
  simp only [Pi.add_apply, add_mul, sum_add_distrib]

lemma kap_smul (r : ℝ) (q : Fin F.N → ℝ) : kap F (r • q) = r * kap F q := by
  unfold kap
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc]

lemma yq_add (q q' : Fin F.N → ℝ) : yq F (q + q') = yq F q + yq F q' := by
  funext g
  rcases g with (i | j) | w
  · simp only [yq, cvec, Sum.elim_inl, Pi.add_apply, kap_add]
    ring
  · simp [yq, cvec]
  · simp only [yq, cvec, Sum.elim_inr, Pi.add_apply, kap_add]
    ring

lemma yq_smul (r : ℝ) (q : Fin F.N → ℝ) : yq F (r • q) = r • yq F q := by
  funext g
  rcases g with (i | j) | w
  · simp only [yq, cvec, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, kap_smul]
    ring
  · simp [yq, cvec]
  · simp only [yq, cvec, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, kap_smul]
    ring

variable (Q : Matrix (Fin F.N) (Fin F.n) ℝ) (lam : Fin F.n → ℝ)

/-- The three coefficient inputs of the cross column of `z`. -/
noncomputable def X (z : Fin F.n → ℝ) : Gen F → ℝ := xV F z
noncomputable def Y (z : Fin F.n → ℝ) : Gen F → ℝ := -(yq F (Q.mulVec z))
noncomputable def U (z : Fin F.n → ℝ) : ℝ := ∑ i, lam i * z i

lemma X_add (z z' : Fin F.n → ℝ) : X F (z + z') = X F z + X F z' := xV_add F z z'
lemma X_smul (r : ℝ) (z : Fin F.n → ℝ) : X F (r • z) = r • X F z := xV_smul F r z

lemma Y_add (z z' : Fin F.n → ℝ) : Y F Q (z + z') = Y F Q z + Y F Q z' := by
  unfold Y
  rw [mulVec_add, yq_add, neg_add]

lemma Y_smul (r : ℝ) (z : Fin F.n → ℝ) : Y F Q (r • z) = r • Y F Q z := by
  unfold Y
  rw [mulVec_smul, yq_smul, smul_neg]

lemma U_add (z z' : Fin F.n → ℝ) : U F lam (z + z') = U F lam z + U F lam z' := by
  unfold U
  simp only [Pi.add_apply, mul_add, sum_add_distrib]

lemma U_smul (r : ℝ) (z : Fin F.n → ℝ) : U F lam (r • z) = r * U F lam z := by
  unfold U
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by
    rw [Pi.smul_apply, smul_eq_mul]
    ring

lemma Lw_add (x x' y y' : Gen F → ℝ) (k : Fin F.n ⊕ Fin F.N) :
    Lw F (x + x') (y + y') k = Lw F x y k + Lw F x' y' k := by
  unfold Lw
  simp only [Pi.add_apply]
  ring

lemma Lw_smul (r : ℝ) (x y : Gen F → ℝ) (k : Fin F.n ⊕ Fin F.N) :
    Lw F (r • x) (r • y) k = r * Lw F x y k := by
  unfold Lw
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma H0_add (x x' y y' : Gen F → ℝ) (mu mu' : ℝ) :
    H0 F (x + x') (y + y') (mu + mu') = H0 F x y mu + H0 F x' y' mu' := by
  unfold H0
  simp only [Lw_add, sum_add_distrib, Pi.add_apply]
  ring

lemma H0_smul (r : ℝ) (x y : Gen F → ℝ) (mu : ℝ) :
    H0 F (r • x) (r • y) (r * mu) = r * H0 F x y mu := by
  unfold H0
  simp only [Lw_smul, ← mul_sum, Pi.smul_apply, smul_eq_mul]
  ring

/-- The pole terms of the cross column, linear in `z`. -/
noncomputable def poleL (j : ℕ) : (Fin F.n → ℝ) →ₗ[ℝ] ℝ where
  toFun z := polePart F (X F z) (Y F Q z) (U F lam z) j
  map_add' z z' := by
    unfold polePart
    rw [X_add, Y_add, U_add, H0_add]
    simp only [Pi.add_apply]
    ring
  map_smul' r z := by
    unfold polePart
    rw [X_smul, Y_smul, U_smul, H0_smul]
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

lemma wv_add (x x' y y' : Gen F → ℝ) (i : Fin 3) (k : Fin F.n ⊕ Fin F.N) :
    wv F (x + x') (y + y') i k = wv F x y i k + wv F x' y' i k := by
  fin_cases i
  · show cw F (x + x') (y + y') k = cw F x y k + cw F x' y' k
    unfold cw
    rw [Lw_add]
    ring
  · show dw F (x + x') k = dw F x k + dw F x' k
    unfold dw
    simp only [Pi.add_apply]
    ring
  · show tw F (x + x') (y + y') k = tw F x y k + tw F x' y' k
    unfold tw
    simp only [Pi.add_apply]
    ring

lemma wv_smul (r : ℝ) (x y : Gen F → ℝ) (i : Fin 3) (k : Fin F.n ⊕ Fin F.N) :
    wv F (r • x) (r • y) i k = r * wv F x y i k := by
  fin_cases i
  · show cw F (r • x) (r • y) k = r * cw F x y k
    unfold cw
    rw [Lw_smul]
    ring
  · show dw F (r • x) k = r * dw F x k
    unfold dw
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · show tw F (r • x) (r • y) k = r * tw F x y k
    unfold tw
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- The series weights of the cross column, linear in `z`. -/
noncomputable def wvL (i : Fin 3) (k : Fin F.n ⊕ Fin F.N) : (Fin F.n → ℝ) →ₗ[ℝ] ℝ where
  toFun z := wv F (X F z) (Y F Q z) i k
  map_add' z z' := by rw [X_add, Y_add, wv_add]
  map_smul' r z := by
    rw [X_smul, Y_smul, wv_smul]
    rfl

/-! ## The basis -/

variable (W : Matrix (Fin F.n) (Fin F.n) ℝ)

/-- The `i`-th basis column. -/
def col (i : Fin F.n) : Fin F.n → ℝ := fun k => W k i

lemma mulVec_cols (u : Fin F.n → ℝ) : W.mulVec u = ∑ i, u i • col F W i := by
  funext k
  rw [Finset.sum_apply]
  simp only [mulVec, dotProduct, col, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun i _ => mul_comm _ _

lemma lin_cols (f : (Fin F.n → ℝ) →ₗ[ℝ] ℝ) (u : Fin F.n → ℝ) :
    f (W.mulVec u) = ∑ i, u i * f (col F W i) := by
  rw [mulVec_cols, map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]

lemma abs_cols (f : (Fin F.n → ℝ) →ₗ[ℝ] ℝ) (u : Fin F.n → ℝ) :
    |f (W.mulVec u)| ≤ ∑ i, |u i| * |f (col F W i)| := by
  rw [lin_cols]
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  exact sum_congr rfl fun i _ => abs_mul _ _

variable (ord : ℕ)

/-- Series charge of one basis column. -/
noncomputable def qcol (i : Fin F.n) (s : Ix ord) : ℝ :=
  qc F (X F (col F W i)) (Y F Q (col F W i)) s

lemma qc_cols (s : Ix ord) (u : Fin F.n → ℝ) :
    qc F (X F (W.mulVec u)) (Y F Q (W.mulVec u)) s ≤ ∑ i, |u i| * qcol F Q W ord i s := by
  have K0 : 0 ≤ 2 / a * fac s.1 := by
    have f0 : 0 ≤ fac s.1 := by
      have h : ∀ i : Fin 3, 0 ≤ fac i := by
        intro i
        fin_cases i <;> norm_num [fac]
      exact h _
    have a0 : (0:ℝ) ≤ 2 / a := by
      unfold a
      norm_num
    exact mul_nonneg a0 f0
  have r1 : (0:ℝ) ≤ 1 - rr := by
    unfold rr
    norm_num
  unfold qcol qc
  have e : ∑ i, |u i| * (2 / a * fac s.1 *
        (if (s.2 : ℕ) < ord then
          |FarSeries.mom F (wv F (X F (col F W i)) (Y F Q (col F W i)) s.1) s.2|
        else amom F (wv F (X F (col F W i)) (Y F Q (col F W i)) s.1) ord / (1 - rr)))
      = 2 / a * fac s.1 * ∑ i, |u i| *
        (if (s.2 : ℕ) < ord then
          |FarSeries.mom F (wv F (X F (col F W i)) (Y F Q (col F W i)) s.1) s.2|
        else amom F (wv F (X F (col F W i)) (Y F Q (col F W i)) s.1) ord / (1 - rr)) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ K0
  split_ifs with h
  · set f : (Fin F.n → ℝ) →ₗ[ℝ] ℝ :=
      ∑ k, ((nu F k ^ 2) ^ (s.2 : ℕ)) • wvL F Q s.1 k with hf
    have ev : ∀ z, FarSeries.mom F (wv F (X F z) (Y F Q z) s.1) s.2 = f z := by
      intro z
      rw [hf, LinearMap.sum_apply]
      unfold FarSeries.mom
      refine sum_congr rfl fun k _ => ?_
      rw [LinearMap.smul_apply, smul_eq_mul, mul_comm]
      rfl
    simp only [ev]
    exact abs_cols F W f u
  · have each : ∀ i : Fin F.n,
        |u i| * (amom F (wv F (X F (col F W i)) (Y F Q (col F W i)) s.1) ord / (1 - rr))
          = (|u i| * amom F (wv F (X F (col F W i)) (Y F Q (col F W i)) s.1) ord)
              / (1 - rr) := fun i => by rw [mul_div_assoc]
    simp only [each]
    rw [← sum_div]
    refine div_le_div_of_nonneg_right ?_ r1
    unfold amom
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun k _ => ?_
    have h1 : |wv F (X F (W.mulVec u)) (Y F Q (W.mulVec u)) s.1 k|
        ≤ ∑ i, |u i| * |wv F (X F (col F W i)) (Y F Q (col F W i)) s.1 k| :=
      abs_cols F W (wvL F Q s.1 k) u
    refine (mul_le_mul_of_nonneg_right h1 (pow_nonneg (sq_nonneg _) _)).trans (le_of_eq ?_)
    rw [sum_mul]
    exact sum_congr rfl fun i _ => by ring

/-- The series norm of the basis, one square root per charge. -/
noncomputable def Sbar : ℝ :=
  ∑ s : Ix ord, Real.sqrt (∑ i, qcol F Q W ord i s ^ 2) * Nf (pw s)

/-- The pole norm of the basis. -/
noncomputable def Pbar : ℝ :=
  Real.sqrt (∑ i, Pn F (X F (col F W i)) (Y F Q (col F W i)) (U F lam (col F W i)) ^ 2)

noncomputable def tauT (κ : ℝ) : ℝ := κ * (Sbar F Q W ord + Pbar F Q lam W) ^ 2

lemma Sbar_nonneg : 0 ≤ Sbar F Q W ord :=
  sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

lemma series_cols (u : Fin F.n → ℝ) :
    seriesNorm F (X F (W.mulVec u)) (Y F Q (W.mulVec u)) ord
      ≤ Real.sqrt (∑ i, u i ^ 2) * Sbar F Q W ord := by
  unfold seriesNorm Sbar
  rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  refine (qc_cols F Q W ord s u).trans ?_
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun i => |u i|) (fun i => qcol F Q W ord i s)
  simp only [sq_abs] at cs
  have u0 : 0 ≤ ∑ i, u i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.sqrt_mul u0]
  exact Real.le_sqrt_of_sq_le cs

lemma pole_cols (u : Fin F.n → ℝ) (N : ℕ) :
    ∑ n ∈ range N, polePart F (X F (W.mulVec u)) (Y F Q (W.mulVec u))
        (U F lam (W.mulVec u)) (jn F n) ^ 2
      ≤ (Real.sqrt (∑ i, u i ^ 2) * Pbar F Q lam W) ^ 2 := by
  have u0 : 0 ≤ ∑ i, u i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  unfold Pbar
  rw [mul_pow, Real.sq_sqrt u0, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  have each : ∀ n, polePart F (X F (W.mulVec u)) (Y F Q (W.mulVec u))
        (U F lam (W.mulVec u)) (jn F n) ^ 2
      ≤ (∑ i, u i ^ 2) * ∑ i, polePart F (X F (col F W i)) (Y F Q (col F W i))
          (U F lam (col F W i)) (jn F n) ^ 2 := by
    intro n
    have e : polePart F (X F (W.mulVec u)) (Y F Q (W.mulVec u))
          (U F lam (W.mulVec u)) (jn F n)
        = ∑ i, u i * polePart F (X F (col F W i)) (Y F Q (col F W i))
            (U F lam (col F W i)) (jn F n) :=
      lin_cols F W (poleL F Q lam (jn F n)) u
    rw [e]
    exact sum_mul_sq_le_sq_mul_sq univ _ _
  refine (sum_le_sum fun n _ => each n).trans ?_
  rw [← mul_sum, sum_comm]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => pole_norm F _ _ _ N) u0

/-- The cross tail, from a basis in which `Hm` controls the coordinates. -/
theorem cross_tail_basis (hF : ∀ k, freq F k ≤ 850)
    (Wi : Matrix (Fin F.n) (Fin F.n) ℝ) (inv : W * Wi = 1) (κ : ℝ)
    (Hm : (Fin F.n → ℝ) → ℝ) (whiten : ∀ u, ∑ i, u i ^ 2 ≤ κ * Hm (W.mulVec u))
    (z : Fin F.n → ℝ) :
    ∑' j, (∑ i, Zc F Q lam (j + 2049) i * z i) ^ 2 ≤ tauT F Q lam W ord κ * Hm z := by
  set u : Fin F.n → ℝ := Wi.mulVec z with hu
  have back : W.mulVec u = z := by
    rw [hu, mulVec_mulVec, inv, one_mulVec]
  have u0 : 0 ≤ ∑ i, u i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have uH : ∑ i, u i ^ 2 ≤ κ * Hm z := by
    have h := whiten u
    rwa [back] at h
  set r : ℝ := Real.sqrt (∑ i, u i ^ 2) with hr
  have P0 : 0 ≤ r * Pbar F Q lam W := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have pole : ∀ N, ∑ n ∈ range N,
      polePart F (xV F z) (-(yq F (Q.mulVec z))) (∑ i, lam i * z i) (jn F n) ^ 2
        ≤ (r * Pbar F Q lam W) ^ 2 := by
    intro N
    have h := pole_cols F Q lam W u N
    rw [back] at h
    exact h
  have main := cross_tail_of F hF Q lam z ord (r * Pbar F Q lam W) P0 pole
  have ser : seriesNorm F (xV F z) (-(yq F (Q.mulVec z))) ord ≤ r * Sbar F Q W ord := by
    have h := series_cols F Q W ord u
    rw [back] at h
    exact h
  have s0 : 0 ≤ seriesNorm F (xV F z) (-(yq F (Q.mulVec z))) ord :=
    sum_nonneg fun s _ => mul_nonneg (qc_nonneg F _ _ s) (Real.sqrt_nonneg _)
  refine main.trans ((pow_le_pow_left₀ (add_nonneg s0 P0)
    (add_le_add ser le_rfl) 2).trans ?_)
  have e : (r * Sbar F Q W ord + r * Pbar F Q lam W) ^ 2
      = (∑ i, u i ^ 2) * (Sbar F Q W ord + Pbar F Q lam W) ^ 2 := by
    rw [← mul_add, mul_pow, hr, Real.sq_sqrt u0]
  rw [e]
  refine (mul_le_mul_of_nonneg_right uH (sq_nonneg _)).trans (le_of_eq ?_)
  unfold tauT
  ring

/-- The lower bound on `Hm` follows from the same basis. -/
lemma floor_basis (Wi : Matrix (Fin F.n) (Fin F.n) ℝ) (inv : W * Wi = 1) (κ : ℝ) (κ0 : 0 < κ)
    (Hm : (Fin F.n → ℝ) → ℝ) (whiten : ∀ u, ∑ i, u i ^ 2 ≤ κ * Hm (W.mulVec u)) :
    ∃ h : ℝ, 0 < h ∧ ∀ z, h * ∑ i, z i ^ 2 ≤ Hm z := by
  set f : ℝ := ∑ k, ∑ i, W k i ^ 2 with hf
  have f0 : 0 ≤ f := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have d0 : 0 < κ * (f + 1) := mul_pos κ0 (by linarith)
  refine ⟨1 / (κ * (f + 1)), one_div_pos.mpr d0, fun z => ?_⟩
  set u : Fin F.n → ℝ := Wi.mulVec z with hu
  have back : W.mulVec u = z := by
    rw [hu, mulVec_mulVec, inv, one_mulVec]
  have u0 : 0 ≤ ∑ i, u i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have uH : ∑ i, u i ^ 2 ≤ κ * Hm z := by
    have h := whiten u
    rwa [back] at h
  have zu : ∑ i, z i ^ 2 ≤ f * ∑ i, u i ^ 2 := by
    rw [hf, sum_mul]
    refine sum_le_sum fun k _ => ?_
    have e : z k = ∑ i, W k i * u i := by
      rw [← back]
      rfl
    rw [e]
    exact sum_mul_sq_le_sq_mul_sq univ _ _
  rw [one_div_mul_eq_div, div_le_iff₀ d0]
  have h1 : f * ∑ i, u i ^ 2 ≤ (f + 1) * (κ * Hm z) :=
    mul_le_mul (by linarith) uH u0 (by linarith)
  have e : Hm z * (κ * (f + 1)) = (f + 1) * (κ * Hm z) := by ring
  rw [e]
  exact zu.trans h1

/-! ## The input without the far-tail inequalities -/

/-- The high-tail value. -/
noncomputable def tT (q : Fin F.N → ℝ) (d : Fin F.n → ℝ) (mu : ℝ) : ℝ :=
  (seriesNorm F (xf F d) (yq F q) ord + Pn F (xf F d) (yq F q) mu) ^ 2

/-- `Bounds` with both far-tail inequalities and `Hfloor` replaced by one basis condition. -/
structure Reduced (F : Frame) (ρ uMax xMax : ℝ) where
  Q : Matrix (Fin F.N) (Fin F.n) ℝ
  q : Fin F.N → ℝ
  d : Fin F.n → ℝ
  lam : Fin F.n → ℝ
  mu : ℝ
  Hm : (Fin F.n → ℝ) → ℝ
  β : ℝ
  beta_nonneg : 0 ≤ β
  corrected : ∀ z, Hm z ≤
    B (V F z : D) (V F z : D) - 2 * B (V F z : D) (M F Q z : D)
      + TailWire.C F.s (M F Q z) (M F Q z)
  ord : ℕ
  W : Matrix (Fin F.n) (Fin F.n) ℝ
  Wi : Matrix (Fin F.n) (Fin F.n) ℝ
  inv : W * Wi = 1
  κ : ℝ
  kappa_pos : 0 < κ
  whiten : ∀ u, ∑ i, u i ^ 2 ≤ κ * Hm (W.mulVec u)
  p : ℝ
  cross_prefix : ∀ z, ∑ j ∈ range 2049, (∑ i, Zc F Q lam j i * z i) ^ 2 / wt j ≤ p * Hm z
  cross_ratio : p + tauT F Q lam W ord κ / dc ≤ ρ
  low_residual : ∀ z,
    (B (f0 F d : D) (V F z : D) - B (f0 F d : D) (M F Q z : D)
      + B (V F z : D) (qhat F q : D) - TailWire.C F.s (qhat F q) (M F Q z))^2
      ≤ β * Hm z
  value_pos : 0 < B (f0 F d : D) (f0 F d : D) + 2 * B (f0 F d : D) (qhat F q : D)
    + TailWire.C F.s (qhat F q) (qhat F q)
  U_le : ∑ j ∈ range 2049, ec' F q d mu j ^ 2 / wt j + tT F ord q d mu / dc
    ≤ uMax * (B (f0 F d : D) (f0 F d : D) + 2 * B (f0 F d : D) (qhat F q : D)
      + TailWire.C F.s (qhat F q) (qhat F q))
  beta_le : β ≤ (1 - ρ) * xMax
    * (B (f0 F d : D) (f0 F d : D) + 2 * B (f0 F d : D) (qhat F q : D)
      + TailWire.C F.s (qhat F q) (qhat F q))

noncomputable def Reduced.bounds {F : Frame} {ρ uMax xMax : ℝ} (K : Reduced F ρ uMax xMax)
    (hF : ∀ k, freq F k ≤ 850) : Bounds F ρ uMax xMax where
  Q := K.Q
  q := K.q
  d := K.d
  lam := K.lam
  mu := K.mu
  Hm := K.Hm
  β := K.β
  beta_nonneg := K.beta_nonneg
  Hfloor := floor_basis F K.W K.Wi K.inv K.κ K.kappa_pos K.Hm K.whiten
  corrected := K.corrected
  p := K.p
  τ := tauT F K.Q K.lam K.W K.ord K.κ
  cross_prefix := K.cross_prefix
  cross_tail := fun z =>
    cross_tail_basis F K.Q K.lam K.W K.ord hF K.Wi K.inv K.κ K.Hm K.whiten z
  cross_ratio := K.cross_ratio
  t := tT F K.ord K.q K.d K.mu
  high_tail := high_tail_final F hF K.q K.d K.mu K.ord
  low_residual := K.low_residual
  value_pos := K.value_pos
  U_le := K.U_le
  beta_le := K.beta_le

/-- CONDITIONAL on the two `Reduced` inputs only. -/
theorem fixed_collar_from_reduced
    (even : Reduced evenFrame (51/100) (43/100) (1 / 100000000000000000000))
    (odd : Reduced oddFrame (45/100) (39/100) (1 / 100000000000000000000)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f, Dom f → ε * (normSq f + elog f) ≤ Wlit f :=
  fixed_collar_from_bounds (even.bounds le850_even) (odd.bounds le850_odd)

end CRALP.FarMatrix

#print axioms CRALP.FarMatrix.cross_tail_basis
#print axioms CRALP.FarMatrix.floor_basis
#print axioms CRALP.FarMatrix.fixed_collar_from_reduced
