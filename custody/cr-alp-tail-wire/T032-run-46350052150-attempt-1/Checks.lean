import FarMatrix

/-! The remaining conditions as finite checks. Every matrix, vector and number below is a finite
expression in the entry formulas. A lemma turns an entrywise enclosure and a factor into positive
semidefiniteness. -/

namespace CRALP.Checks

open Finset Matrix CRALP.Assembly CRALP.Attachment CRALP.Tail CRALP.Comparator
  CRALP.Short CRALP.Reduce CRALP.Entries CRALP.GammaSine CRALP.GammaEntries CRALP.PoleGamma
  CRALP.Assemble CRALP.Represent CRALP.FarCoeff CRALP.FarSeries CRALP.FarPole CRALP.FarMatrix
open scoped Real BigOperators Classical

/-! ## Quadratic forms -/

variable {n : ℕ}

def quad (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) : ℝ := z ⬝ᵥ A *ᵥ z

def Psd (A : Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ z, 0 ≤ quad A z

lemma quad_sum (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    quad A z = ∑ i, ∑ k, z i * A i k * z k := by
  unfold quad dotProduct mulVec dotProduct
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by ring

lemma quad_sub (A C : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    quad (A - C) z = quad A z - quad C z := by
  unfold quad
  rw [sub_mulVec, dotProduct_sub]

lemma quad_smul (r : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    quad (r • A) z = r * quad A z := by
  rw [quad_sum, quad_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  ring

lemma quad_one (u : Fin n → ℝ) : quad (1 : Matrix (Fin n) (Fin n) ℝ) u = ∑ i, u i ^ 2 := by
  unfold quad
  rw [one_mulVec]
  exact sum_congr rfl fun i _ => (sq _).symm

lemma quad_congr (W H : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    quad (Wᵀ * H * W) u = quad H (W *ᵥ u) := by
  unfold quad
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

lemma quad_outer (l z : Fin n → ℝ) :
    quad (Matrix.of fun i k => l i * l k) z = (∑ i, l i * z i) ^ 2 := by
  rw [quad_sum, sq, sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  rw [Matrix.of_apply]
  ring

lemma quad_gram {J : Finset ℕ} (Z : ℕ → Fin n → ℝ) (w : ℕ → ℝ) (z : Fin n → ℝ) :
    quad (Matrix.of fun i k => ∑ j ∈ J, Z j i * Z j k / w j) z
      = ∑ j ∈ J, (∑ i, Z j i * z i) ^ 2 / w j := by
  have e : ∀ j, (∑ i, Z j i * z i) ^ 2 / w j
      = ∑ i, ∑ k, z i * (Z j i * Z j k / w j) * z k := by
    intro j
    rw [sq, sum_mul_sum, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_div]
    exact sum_congr rfl fun k _ => by ring
  rw [quad_sum, sum_congr rfl fun j (_ : j ∈ J) => e j]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.of_apply, mul_sum, sum_mul]

/-- Positive semidefiniteness from an enclosure `|A - A0| <= R` and a factor `L`: what remains
after `L L^T` must be diagonally dominant by more than the radius. -/
theorem psd_of_cert {m : ℕ} (A A0 R : Matrix (Fin n) (Fin n) ℝ)
    (L : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (hN : ∀ i k, N i k = A0 i k - ∑ s, L i s * L k s)
    (hA : ∀ i k, |A i k - A0 i k| ≤ R i k)
    (dom : ∀ i, R i i + ∑ k, (if i = k then 0
      else |N i k + N k i| / 2 + (R i k + R k i) / 2) ≤ N i i) :
    Psd A := by
  intro z
  set o : Fin n → Fin n → ℝ := fun i k => if i = k then 0
    else |N i k + N k i| / 2 + (R i k + R k i) / 2 with ho
  have osymm : ∀ i k, o i k = o k i := by
    intro i k
    simp only [ho]
    by_cases h : i = k
    · rw [h]
    · rw [if_neg h, if_neg (Ne.symm h), add_comm (N i k), add_comm (R i k)]
  set T : Fin n → Fin n → ℝ := fun i k => N i k + (A i k - A0 i k) with hT
  set S : Fin n → Fin n → ℝ := fun i k => (T i k + T k i) / 2 with hS
  have split : quad A z = (∑ s, (∑ i, z i * L i s) ^ 2) + ∑ i, ∑ k, z i * S i k * z k := by
    have gram : (∑ s, (∑ i, z i * L i s) ^ 2)
        = ∑ i, ∑ k, z i * (∑ s, L i s * L k s) * z k := by
      have e : ∀ s, (∑ i, z i * L i s) ^ 2
          = ∑ i, ∑ k, z i * (L i s * L k s) * z k := by
        intro s
        rw [sq, sum_mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
      rw [sum_congr rfl fun s (_ : s ∈ univ) => e s, sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_sum, sum_mul]
    have sym : ∑ i, ∑ k, z i * S i k * z k = ∑ i, ∑ k, z i * T i k * z k := by
      have swap : ∑ i, ∑ k, z i * T k i * z k = ∑ i, ∑ k, z i * T i k * z k := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
      have half : ∑ i, ∑ k, z i * S i k * z k
          = ((∑ i, ∑ k, z i * T i k * z k) + ∑ i, ∑ k, z i * T k i * z k) / 2 := by
        rw [← sum_add_distrib, sum_div]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_add_distrib, sum_div]
        refine sum_congr rfl fun k _ => ?_
        simp only [hS]
        ring
      rw [half, swap]
      ring
    rw [gram, sym, quad_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [hT, hN]
    ring
  have term : ∀ i k, (if i = k then (N i i - R i i) * z i ^ 2 else 0)
      - o i k * (z i ^ 2 + z k ^ 2) / 2 ≤ z i * S i k * z k := by
    intro i k
    by_cases h : i = k
    · subst h
      have z0 : o i i = 0 := by simp [ho]
      rw [if_pos rfl, z0, zero_mul, zero_div, sub_zero]
      have d := (abs_le.mp (hA i i)).1
      have e : z i * S i i * z i = S i i * z i ^ 2 := by ring
      have s : S i i = N i i + (A i i - A0 i i) := by
        simp only [hS, hT]
        ring
      rw [e, s]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    · rw [if_neg h, zero_sub]
      have so : |S i k| ≤ o i k := by
        have e : S i k = (N i k + N k i) / 2
            + ((A i k - A0 i k) + (A k i - A0 k i)) / 2 := by
          simp only [hS, hT]
          ring
        simp only [ho, if_neg h]
        rw [e]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_div, abs_two]
        · rw [abs_div, abs_two]
          exact div_le_div_of_nonneg_right
            ((abs_add_le _ _).trans (add_le_add (hA i k) (hA k i))) two_pos.le
      have zz : |z i * z k| ≤ (z i ^ 2 + z k ^ 2) / 2 := by
        rw [abs_le]
        constructor
        · nlinarith [sq_nonneg (z i + z k)]
        · nlinarith [sq_nonneg (z i - z k)]
      have b : |z i * S i k * z k| ≤ o i k * ((z i ^ 2 + z k ^ 2) / 2) := by
        have e : z i * S i k * z k = S i k * (z i * z k) := by ring
        rw [e, abs_mul]
        exact mul_le_mul so zz (abs_nonneg _) ((abs_nonneg _).trans so)
      have l := (abs_le.mp b).1
      rw [mul_div_assoc]
      exact l
  have sums : ∑ i, ∑ k, ((if i = k then (N i i - R i i) * z i ^ 2 else 0)
        - o i k * (z i ^ 2 + z k ^ 2) / 2)
      = ∑ i, z i ^ 2 * (N i i - R i i - ∑ k, o i k) := by
    have swap : ∑ i, ∑ k, o i k * z k ^ 2 = ∑ i, ∑ k, o i k * z i ^ 2 := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by rw [osymm]
    have half : ∑ i, ∑ k, o i k * (z i ^ 2 + z k ^ 2) / 2
        = ∑ i, ∑ k, o i k * z i ^ 2 := by
      have e : ∑ i, ∑ k, o i k * (z i ^ 2 + z k ^ 2) / 2
          = ((∑ i, ∑ k, o i k * z i ^ 2) + ∑ i, ∑ k, o i k * z k ^ 2) / 2 := by
        rw [← sum_add_distrib, sum_div]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_add_distrib, sum_div]
        exact sum_congr rfl fun k _ => by ring
      rw [e, swap]
      ring
    simp only [sum_sub_distrib]
    rw [half, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_ite_eq, if_pos (mem_univ i), ← sum_mul]
    ring
  have low : 0 ≤ ∑ i, ∑ k, z i * S i k * z k := by
    refine le_trans ?_ (sum_le_sum fun i _ => sum_le_sum fun k _ => term i k)
    rw [sums]
    refine sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) ?_
    have h := dom i
    have e : ∑ k, o i k = ∑ k, (if i = k then 0
        else |N i k + N k i| / 2 + (R i k + R k i) / 2) := rfl
    rw [e]
    linarith
  rw [split]
  exact add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) low

/-! ## Linear and bilinear forms through the basis vectors -/

def ei (i : Fin n) : Fin n → ℝ := fun k => if i = k then 1 else 0

lemma lin_basis {X : Type*} [AddCommMonoid X] [Module ℝ X] (l : X →ₗ[ℝ] ℝ)
    (f : (Fin n → ℝ) →ₗ[ℝ] X) (z : Fin n → ℝ) :
    l (f z) = ∑ i, l (f (ei i)) * z i := by
  have h := (l.comp f).pi_apply_eq_sum_univ z
  rw [LinearMap.comp_apply] at h
  rw [h]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.comp_apply, smul_eq_mul, mul_comm]
  rfl

lemma bil_basis {X : Type*} [AddCommMonoid X] [Module ℝ X] (L : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (f g : (Fin n → ℝ) →ₗ[ℝ] X) (z : Fin n → ℝ) :
    L (f z) (g z) = ∑ i, ∑ k, z i * L (f (ei i)) (g (ei k)) * z k := by
  have h1 : L (f z) (g z) = ∑ k, L (f z) (g (ei k)) * z k := lin_basis (L (f z)) g z
  have h2 : ∀ k, L (f z) (g (ei k)) = ∑ i, L (f (ei i)) (g (ei k)) * z i :=
    fun k => lin_basis (L.flip (g (ei k))) f z
  rw [h1, sum_congr rfl fun k (_ : k ∈ univ) => by rw [h2 k, sum_mul], sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

/-! ## The entries of a sector -/

variable (F : Frame)

/-- The comparison form between coefficient vectors. -/
noncomputable def bb (x y : Gen F → ℝ) : ℝ :=
  ∑ g, ∑ h, x g * y h * bE F.even (lab F g) (lab F h)

noncomputable def cc (x y : Gen F → ℝ) : ℝ :=
  ∑ g, ∑ h, x g * y h * cE F.even (lab F g) (lab F h)

noncomputable def rowR (j : ℕ) (x : Gen F → ℝ) : ℝ :=
  ∑ g, x g * (bE F.even (lab F g) (some j)
    - 2 * sg F.even * Represent.mom F.even (lab F g) * cm F.even j)

noncomputable def rowC (j : ℕ) (x : Gen F → ℝ) : ℝ :=
  ∑ g, x g * cE F.even (lab F g) (some j)

lemma Bs_comb (x y : Gen F → ℝ) : Bs F (comb F x) (comb F y) = bb F x y := B_comb F x y

lemma Cs_comb (x y : Gen F → ℝ) :
    TailWire.C F.s (comb F x) (comb F y) = cc F x y := C_comb F x y

lemma tl_data (j : ℕ) (h : Tl F j) : 1 ≤ j ∧ -((-1 : ℝ) ^ j) = sg F.even :=
  ⟨h.1, by rw [sg_s]; exact h.2.1⟩

lemma rowR_eq (j : ℕ) (hj : Tl F j) (x : Gen F → ℝ) :
    RD (comb F x : D) (md j) = rowR F j x := by
  set L : paritySub D F.s →ₗ[ℝ] ℝ := (RD.flip (md j)).comp (paritySub D F.s).subtype with hL
  show L (comb F x) = rowR F j x
  unfold comb rowR
  rw [map_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [map_smul, smul_eq_mul]
  congr 1
  show R ((gen F g : D) : ℝ → ℝ) (mode j) = _
  rw [gen_fn]
  exact R_entry _ _ (good F g) j (tl_data F j hj).1 (tl_data F j hj).2

lemma rowC_eq (j : ℕ) (hj : Tl F j) (x : Gen F → ℝ) :
    TailWire.CD (comb F x : D) (md j) = rowC F j x := by
  set L : paritySub D F.s →ₗ[ℝ] ℝ :=
    (TailWire.CD.flip (md j)).comp (paritySub D F.s).subtype with hL
  show L (comb F x) = rowC F j x
  unfold comb rowC
  rw [map_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [map_smul, smul_eq_mul]
  congr 1
  show TailWire.Cf ((gen F g : D) : ℝ → ℝ) (mode j) = _
  rw [gen_fn]
  exact C_value _ _ (good F g) j (tl_data F j hj).1 (tl_data F j hj).2

/-! ## The data of the checks -/

variable (Q : Matrix (Fin F.N) (Fin F.n) ℝ) (q : Fin F.N → ℝ) (d : Fin F.n → ℝ)
  (lam : Fin F.n → ℝ) (mu : ℝ)

noncomputable def vx (i : Fin F.n) : Gen F → ℝ := xV F (ei i)
noncomputable def my (i : Fin F.n) : Gen F → ℝ := yq F (Q.mulVec (ei i))

lemma V_col (i : Fin F.n) : V F (ei i) = comb F (vx F i) := V_eq F (ei i)

lemma M_col (i : Fin F.n) : M F Q (ei i) = comb F (my F Q i) := by
  rw [M_eq, qhat_eq]
  rfl

lemma f0_comb : f0 F d = comb F (xf F d) := f0_eq F d

lemma qhat_comb : qhat F q = comb F (yq F q) := qhat_eq F q

/-- The corrected energy on the low block. -/
noncomputable def Emat : Matrix (Fin F.n) (Fin F.n) ℝ :=
  Matrix.of fun i k => bb F (vx F i) (vx F k) - 2 * bb F (vx F i) (my F Q k)
    + cc F (my F Q i) (my F Q k)

/-- The low residual of the trial. -/
noncomputable def resid (i : Fin F.n) : ℝ :=
  bb F (xf F d) (vx F i) - bb F (xf F d) (my F Q i) + bb F (vx F i) (yq F q)
    - cc F (yq F q) (my F Q i)

/-- The trial value. -/
noncomputable def E0 : ℝ :=
  bb F (xf F d) (xf F d) + 2 * bb F (xf F d) (yq F q) + cc F (yq F q) (yq F q)

/-- The response coefficient at frequency `j`. -/
noncomputable def zent (j : ℕ) (i : Fin F.n) : ℝ :=
  if Tl F j then rowR F j (vx F i) - rowC F j (my F Q i) - cm F.even j * lam i else 0

/-- The trial residual coefficient at frequency `j`. -/
noncomputable def eent (j : ℕ) : ℝ :=
  if Tl F j then rowR F j (xf F d) + rowC F j (yq F q) - mu * cm F.even j else 0

noncomputable def Gp : Matrix (Fin F.n) (Fin F.n) ℝ :=
  Matrix.of fun i k => ∑ j ∈ range 2049, zent F Q lam j i * zent F Q lam j k / wt j

lemma quad_Emat (z : Fin F.n → ℝ) :
    quad (Emat F Q) z
      = B (V F z : D) (V F z : D) - 2 * B (V F z : D) (M F Q z : D)
        + TailWire.C F.s (M F Q z) (M F Q z) := by
  show _ = Bs F (V F z) (V F z) - 2 * Bs F (V F z) (M F Q z)
    + TailWire.C F.s (M F Q z) (M F Q z)
  rw [bil_basis (Bs F) (V F) (V F) z, bil_basis (Bs F) (V F) (M F Q) z,
    bil_basis (TailWire.C F.s) (M F Q) (M F Q) z, quad_sum, mul_sum, ← sum_sub_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [V_col, M_col, Bs_comb, Cs_comb, Emat, Matrix.of_apply]
  ring

lemma resid_sum (z : Fin F.n → ℝ) :
    B (f0 F d : D) (V F z : D) - B (f0 F d : D) (M F Q z : D)
      + B (V F z : D) (qhat F q : D) - TailWire.C F.s (qhat F q) (M F Q z)
      = ∑ i, resid F Q q d i * z i := by
  show Bs F (f0 F d) (V F z) - Bs F (f0 F d) (M F Q z) + Bs F (V F z) (qhat F q)
    - TailWire.C F.s (qhat F q) (M F Q z) = _
  have h3 : Bs F (V F z) (qhat F q) = ∑ i, Bs F (V F (ei i)) (qhat F q) * z i :=
    lin_basis ((Bs F).flip (qhat F q)) (V F) z
  rw [lin_basis (Bs F (f0 F d)) (V F) z, lin_basis (Bs F (f0 F d)) (M F Q) z, h3,
    lin_basis (TailWire.C F.s (qhat F q)) (M F Q) z, ← sum_sub_distrib, ← sum_add_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [V_col, M_col, f0_comb, qhat_comb, Bs_comb, Cs_comb, resid]
  ring

lemma value_eq :
    B (f0 F d : D) (f0 F d : D) + 2 * B (f0 F d : D) (qhat F q : D)
      + TailWire.C F.s (qhat F q) (qhat F q) = E0 F q d := by
  show Bs F (f0 F d) (f0 F d) + 2 * Bs F (f0 F d) (qhat F q)
    + TailWire.C F.s (qhat F q) (qhat F q) = _
  simp only [f0_comb, qhat_comb, Bs_comb, Cs_comb, E0]

lemma Zc_eq (j : ℕ) (i : Fin F.n) : Zc F Q lam j i = zent F Q lam j i := by
  unfold Zc zent
  by_cases h : Tl F j
  · rw [if_pos h, if_pos h]
    show phi F Q lam j (ei i) = _
    have s : ∑ k, lam k * ei i k = lam i := by
      unfold ei
      simp only [mul_ite, mul_one, mul_zero]
      rw [sum_ite_eq, if_pos (mem_univ i)]
    rw [phi_apply, V_col, M_col, rowR_eq F j h, rowC_eq F j h, s,
      c_mode F j h.2.1]
  · rw [if_neg h, if_neg h]

lemma ec_eq (j : ℕ) : ec' F q d mu j = eent F q d mu j := by
  unfold ec' eent
  by_cases h : Tl F j
  · rw [if_pos h, if_pos h, f0_comb, qhat_comb, rowR_eq F j h, rowC_eq F j h,
      c_mode F j h.2.1]
  · rw [if_neg h, if_neg h]

/-! ## The theorem from finite checks -/

/-- Data of one sector with finitely many conditions on explicit expressions. -/
structure Checks (F : Frame) (ρ uMax xMax : ℝ) where
  Q : Matrix (Fin F.N) (Fin F.n) ℝ
  q : Fin F.N → ℝ
  d : Fin F.n → ℝ
  lam : Fin F.n → ℝ
  mu : ℝ
  H : Matrix (Fin F.n) (Fin F.n) ℝ
  W : Matrix (Fin F.n) (Fin F.n) ℝ
  Wi : Matrix (Fin F.n) (Fin F.n) ℝ
  ord : ℕ
  κ : ℝ
  p : ℝ
  β : ℝ
  inv : W * Wi = 1
  kappa_pos : 0 < κ
  beta_nonneg : 0 ≤ β
  psd_corrected : Psd (Emat F Q - H)
  psd_basis : Psd (κ • (Wᵀ * H * W) - 1)
  psd_prefix : Psd (p • H - Gp F Q lam)
  psd_residual : Psd (β • H - Matrix.of fun i k => resid F Q q d i * resid F Q q d k)
  cross_ratio : p + tauT F Q lam W ord κ / dc ≤ ρ
  value_pos : 0 < E0 F q d
  U_le : ∑ j ∈ range 2049, eent F q d mu j ^ 2 / wt j + tT F ord q d mu / dc
    ≤ uMax * E0 F q d
  beta_le : β ≤ (1 - ρ) * xMax * E0 F q d

noncomputable def Checks.reduced {F : Frame} {ρ uMax xMax : ℝ} (K : Checks F ρ uMax xMax) :
    Reduced F ρ uMax xMax where
  Q := K.Q
  q := K.q
  d := K.d
  lam := K.lam
  mu := K.mu
  Hm := quad K.H
  β := K.β
  beta_nonneg := K.beta_nonneg
  corrected := fun z => by
    have h := K.psd_corrected z
    rw [quad_sub, quad_Emat] at h
    linarith
  ord := K.ord
  W := K.W
  Wi := K.Wi
  inv := K.inv
  κ := K.κ
  kappa_pos := K.kappa_pos
  whiten := fun u => by
    have h := K.psd_basis u
    rw [quad_sub, quad_smul, quad_congr, quad_one] at h
    linarith
  p := K.p
  cross_prefix := fun z => by
    have h := K.psd_prefix z
    have g : quad (Gp F K.Q K.lam) z
        = ∑ j ∈ range 2049, (∑ i, zent F K.Q K.lam j i * z i) ^ 2 / wt j :=
      quad_gram (zent F K.Q K.lam) wt z
    rw [quad_sub, quad_smul, g] at h
    simp only [Zc_eq]
    linarith
  cross_ratio := K.cross_ratio
  low_residual := fun z => by
    have h := K.psd_residual z
    rw [quad_sub, quad_smul, quad_outer] at h
    rw [resid_sum]
    linarith
  value_pos := by
    rw [value_eq]
    exact K.value_pos
  U_le := by
    rw [value_eq]
    simp only [ec_eq]
    exact K.U_le
  beta_le := by
    rw [value_eq]
    exact K.beta_le

/-- CONDITIONAL on the two `Checks` inputs only. -/
theorem fixed_collar_from_checks
    (even : Checks evenFrame (51/100) (43/100) (1 / 100000000000000000000))
    (odd : Checks oddFrame (45/100) (39/100) (1 / 100000000000000000000)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f, Dom f → ε * (normSq f + elog f) ≤ Wlit f :=
  fixed_collar_from_reduced even.reduced odd.reduced

end CRALP.Checks

#print axioms CRALP.Checks.psd_of_cert
#print axioms CRALP.Checks.rowR_eq
#print axioms CRALP.Checks.quad_Emat
#print axioms CRALP.Checks.fixed_collar_from_checks
