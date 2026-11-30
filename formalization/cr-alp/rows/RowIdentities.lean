import Checks

/-! The entries of `Checks` rewritten as the finite expressions that the row computation forms:
one contraction over the bank, plus one multiple `kap` of a quantity that does not depend on the
column. Algebra only; nothing is computed here. -/

namespace CRALP.Rows

open Finset Matrix CRALP.Assembly CRALP.Attachment CRALP.Tail CRALP.Comparator
  CRALP.Short CRALP.Reduce CRALP.Entries CRALP.GammaSine CRALP.GammaEntries CRALP.PoleGamma
  CRALP.Assemble CRALP.Represent CRALP.FarCoeff CRALP.FarSeries CRALP.FarPole CRALP.FarMatrix
  CRALP.Checks
open scoped Real BigOperators Classical

variable (F : Frame)

/-! ## The two entry functions are symmetric -/

lemma swap_quot (X Y U V : ℝ) : (X - Y) / (U - V) = (Y - X) / (V - U) := by
  rw [← neg_div_neg_eq, neg_sub, neg_sub]

lemma pN_symm (i j : ℕ) : pN i j = pN j i := by
  unfold pN
  refine sum_congr rfl fun n _ => ?_
  rw [mul_div_assoc, mul_div_assoc, swap_quot]

lemma bN_symm (e : Bool) (i j : ℕ) : bN e i j = bN e j i := by
  have h : -(2 / a) * (v j * AI e i - v i * AI e j) / (v j ^ 2 - v i ^ 2)
      = -(2 / a) * (v i * AI e j - v j * AI e i) / (v i ^ 2 - v j ^ 2) := by
    rw [mul_div_assoc, mul_div_assoc, swap_quot]
  unfold bN
  rw [h]
  ring

lemma cE_symm (e : Bool) : ∀ s t : Option ℕ, cE e s t = cE e t s
  | some i, some j => by
    by_cases h : i = j
    · rw [h]
    · rw [show cE e (some i) (some j) = -pN i j from if_neg h,
        show cE e (some j) (some i) = -pN j i from if_neg (Ne.symm h), pN_symm]
  | some _, none => rfl
  | none, some _ => rfl
  | none, none => rfl

lemma bE_symm (e : Bool) : ∀ s t : Option ℕ, bE e s t = bE e t s
  | some i, some j => by
    by_cases h : i = j
    · rw [h]
    · rw [show bE e (some i) (some j) = bN e i j from if_neg h,
        show bE e (some j) (some i) = bN e j i from if_neg (Ne.symm h), bN_symm]
  | some _, none => rfl
  | none, some _ => rfl
  | none, none => rfl

/-! ## Coefficients -/

/-- Pole moments of the low and of the bank modes. -/
noncomputable def cl (i : Fin F.n) : ℝ := cm F.even (F.idx i)
noncomputable def cb (b : Fin F.N) : ℝ := cm F.even (F.bank b)

lemma c_low (i : Fin F.n) : c F (F.idx i) = cl F i := c_mode F _ (F.idx_par i)

lemma c_bank (b : Fin F.N) : c F (F.bank b) = cb F b := c_mode F _ (F.bank_par b)

lemma kap_val (y : Fin F.N → ℝ) :
    kap F y = ∑ b, y b * (cb F b / (Bm F.even - ∑ i, cl F i ^ 2)) := by
  unfold kap
  refine sum_congr rfl fun b _ => ?_
  rw [c_bank, st_eq]
  rfl

lemma gen_sum (f : Gen F → ℝ) :
    ∑ g, f g = (∑ i, f (Sum.inl (Sum.inl i))) + (∑ b, f (Sum.inl (Sum.inr b)))
      + f (Sum.inr ()) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp

/-- One rowv of an entry function against the correction vector of `y`. -/
noncomputable def rowv (E : Option ℕ → Option ℕ → ℝ) (y : Fin F.N → ℝ) (t : Option ℕ) : ℝ :=
  (∑ b, y b * E (some (F.bank b)) t)
    + kap F y * ((∑ i, cl F i * E (some (F.idx i)) t) - E none t)

lemma yq_row (E : Option ℕ → Option ℕ → ℝ) (y : Fin F.N → ℝ) (t : Option ℕ) :
    ∑ g, yq F y g * E (lab F g) t = rowv F E y t := by
  have low : ∑ i, yq F y (Sum.inl (Sum.inl i)) * E (lab F (Sum.inl (Sum.inl i))) t
      = kap F y * ∑ i, cl F i * E (some (F.idx i)) t := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    show kap F y * c F (F.idx i) * E (some (F.idx i)) t = _
    rw [c_low, mul_assoc]
  have bank : ∑ b, yq F y (Sum.inl (Sum.inr b)) * E (lab F (Sum.inl (Sum.inr b))) t
      = ∑ b, y b * E (some (F.bank b)) t := rfl
  have pole : yq F y (Sum.inr ()) * E (lab F (Sum.inr ())) t = -(kap F y) * E none t := rfl
  rw [gen_sum, low, bank, pole]
  unfold rowv
  ring

/-- The correction form between two correction vectors. -/
theorem cc_yq (y y' : Fin F.N → ℝ) :
    cc F (yq F y) (yq F y')
      = (∑ b, y b * rowv F (cE F.even) y' (some (F.bank b)))
        + (∑ i, kap F y * cl F i * rowv F (cE F.even) y' (some (F.idx i)))
        - kap F y * rowv F (cE F.even) y' none := by
  have h : cc F (yq F y) (yq F y')
      = ∑ g, yq F y g * rowv F (cE F.even) y' (lab F g) := by
    unfold cc
    refine sum_congr rfl fun g _ => ?_
    rw [← yq_row, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [cE_symm F.even (lab F g)]
    ring
  have low : ∑ i, yq F y (Sum.inl (Sum.inl i))
        * rowv F (cE F.even) y' (lab F (Sum.inl (Sum.inl i)))
      = ∑ i, kap F y * cl F i * rowv F (cE F.even) y' (some (F.idx i)) := by
    refine sum_congr rfl fun i _ => ?_
    show kap F y * c F (F.idx i) * rowv F (cE F.even) y' (some (F.idx i)) = _
    rw [c_low]
  have bank : ∑ b, yq F y (Sum.inl (Sum.inr b))
        * rowv F (cE F.even) y' (lab F (Sum.inl (Sum.inr b)))
      = ∑ b, y b * rowv F (cE F.even) y' (some (F.bank b)) := rfl
  have pole : yq F y (Sum.inr ()) * rowv F (cE F.even) y' (lab F (Sum.inr ()))
      = -(kap F y) * rowv F (cE F.even) y' none := rfl
  rw [h, gen_sum, low, bank, pole]
  ring

/-- The comparison form against a correction vector. -/
theorem bb_yq (x : Gen F → ℝ) (y : Fin F.N → ℝ) :
    bb F x (yq F y) = ∑ g, x g * rowv F (bE F.even) y (lab F g) := by
  unfold bb
  refine sum_congr rfl fun g _ => ?_
  rw [← yq_row, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [bE_symm F.even (lab F g)]
  ring

/-! ## Vectors without a bank part -/

lemma zsum (u : Fin F.n → ℝ) (p : ℝ) (f : Option ℕ → ℝ) :
    ∑ g, cvec F u (fun _ => 0) p g * f (lab F g)
      = (∑ i, u i * f (some (F.idx i))) + p * f none := by
  have low : ∑ i, cvec F u (fun _ => 0) p (Sum.inl (Sum.inl i)) * f (lab F (Sum.inl (Sum.inl i)))
      = ∑ i, u i * f (some (F.idx i)) := rfl
  have bank : ∑ b, cvec F u (fun _ => 0) p (Sum.inl (Sum.inr b))
      * f (lab F (Sum.inl (Sum.inr b))) = 0 :=
    sum_eq_zero fun b _ => by
      show (0:ℝ) * _ = 0
      rw [zero_mul]
  have pole : cvec F u (fun _ => 0) p (Sum.inr ()) * f (lab F (Sum.inr ())) = p * f none := rfl
  rw [gen_sum, low, bank, pole, add_zero]

lemma bb_zyq (u : Fin F.n → ℝ) (p : ℝ) (y : Fin F.N → ℝ) :
    bb F (cvec F u (fun _ => 0) p) (yq F y)
      = (∑ i, u i * rowv F (bE F.even) y (some (F.idx i))) + p * rowv F (bE F.even) y none := by
  rw [bb_yq, zsum]

lemma bb_zz (u u' : Fin F.n → ℝ) (p p' : ℝ) :
    bb F (cvec F u (fun _ => 0) p) (cvec F u' (fun _ => 0) p')
      = (∑ i, u i * ((∑ k, u' k * bE F.even (some (F.idx i)) (some (F.idx k)))
            + p' * bE F.even (some (F.idx i)) none))
        + p * ((∑ k, u' k * bE F.even none (some (F.idx k))) + p' * bE F.even none none) := by
  have h : bb F (cvec F u (fun _ => 0) p) (cvec F u' (fun _ => 0) p')
      = ∑ g, cvec F u (fun _ => 0) p g
          * ((∑ k, u' k * bE F.even (lab F g) (some (F.idx k)))
              + p' * bE F.even (lab F g) none) := by
    unfold bb
    refine sum_congr rfl fun g _ => ?_
    rw [← zsum F u' p' (fun t => bE F.even (lab F g) t), mul_sum]
    exact sum_congr rfl fun k _ => by ring
  rw [h]
  exact zsum F u p (fun s => (∑ k, u' k * bE F.even s (some (F.idx k))) + p' * bE F.even s none)

/-! ## The three coefficient vectors without a bank part -/

noncomputable def pv (i : Fin F.n) : ℝ := -(cl F i / Bm F.even)

noncomputable def xfp (d : Fin F.n → ℝ) : ℝ := (1 - ∑ i, d i * cl F i) / Bm F.even

lemma sum_ei (i : Fin F.n) (f : Fin F.n → ℝ) : ∑ k, ei i k * f k = f i := by
  unfold ei
  simp only [ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq, if_pos (mem_univ i)]

lemma vx_val (i : Fin F.n) : vx F i = cvec F (ei i) (fun _ => 0) (pv F i) := by
  have h : -(∑ k, ei i k * (c F (F.idx k) / Bp F)) = pv F i := by
    simp only [sum_ei]
    rw [c_low, Bp_eq]
    rfl
  unfold vx xV
  rw [h]

lemma xf_val (d : Fin F.n → ℝ) : xf F d = cvec F d (fun _ => 0) (xfp F d) := by
  have h : (1 - ∑ i, d i * c F (F.idx i)) / Bp F = xfp F d := by
    unfold xfp
    rw [Bp_eq]
    simp only [c_low]
  unfold xf
  rw [h]

noncomputable def colQ (Q : Matrix (Fin F.N) (Fin F.n) ℝ) (k : Fin F.n) : Fin F.N → ℝ :=
  fun b => Q b k

lemma my_val (Q : Matrix (Fin F.N) (Fin F.n) ℝ) (k : Fin F.n) :
    my F Q k = yq F (colQ F Q k) := by
  have h : Q.mulVec (ei k) = colQ F Q k := by
    funext b
    show ∑ j, Q b j * ei k j = Q b k
    rw [sum_congr rfl fun j (_ : j ∈ univ) => mul_comm (Q b j) (ei k j)]
    exact sum_ei F k (fun j => Q b j)
  unfold my
  rw [h]

/-! ## The entries -/

/-- `bb (vx i) (vx k)`. -/
noncomputable def VV (i k : Fin F.n) : ℝ :=
  bE F.even (some (F.idx i)) (some (F.idx k)) + pv F k * bE F.even (some (F.idx i)) none
    + pv F i * bE F.even (some (F.idx k)) none + pv F i * pv F k * bE F.even none none

/-- `bb (vx i) (yq y)`. -/
noncomputable def VM (y : Fin F.N → ℝ) (i : Fin F.n) : ℝ :=
  rowv F (bE F.even) y (some (F.idx i)) + pv F i * rowv F (bE F.even) y none

/-- `cc (yq y) (yq y')`. -/
noncomputable def CC (y y' : Fin F.N → ℝ) : ℝ :=
  (∑ b, y b * rowv F (cE F.even) y' (some (F.bank b)))
    + (∑ i, kap F y * cl F i * rowv F (cE F.even) y' (some (F.idx i)))
    - kap F y * rowv F (cE F.even) y' none

/-- `xf` against a low mode. -/
noncomputable def xB (d : Fin F.n → ℝ) (k : Fin F.n) : ℝ :=
  (∑ i, d i * bE F.even (some (F.idx i)) (some (F.idx k)))
    + xfp F d * bE F.even (some (F.idx k)) none

/-- `xf` against the pole function. -/
noncomputable def xBP (d : Fin F.n → ℝ) : ℝ :=
  (∑ i, d i * bE F.even (some (F.idx i)) none) + xfp F d * bE F.even none none

/-- `bb (xf d) (yq y)`. -/
noncomputable def bxm (d : Fin F.n → ℝ) (y : Fin F.N → ℝ) : ℝ :=
  (∑ i, d i * rowv F (bE F.even) y (some (F.idx i))) + xfp F d * rowv F (bE F.even) y none

lemma bb_vv (i k : Fin F.n) : bb F (vx F i) (vx F k) = VV F i k := by
  rw [vx_val, vx_val, bb_zz]
  simp only [sum_ei]
  rw [bE_symm F.even none (some (F.idx k))]
  unfold VV
  ring

lemma bb_vy (i : Fin F.n) (y : Fin F.N → ℝ) : bb F (vx F i) (yq F y) = VM F y i := by
  rw [vx_val, bb_zyq]
  simp only [sum_ei]
  rfl

lemma bb_xv (d : Fin F.n → ℝ) (k : Fin F.n) :
    bb F (xf F d) (vx F k) = xB F d k + pv F k * xBP F d := by
  have h : ∑ i, d i * ((∑ k', ei k k' * bE F.even (some (F.idx i)) (some (F.idx k')))
        + pv F k * bE F.even (some (F.idx i)) none)
      = (∑ i, d i * bE F.even (some (F.idx i)) (some (F.idx k)))
        + pv F k * ∑ i, d i * bE F.even (some (F.idx i)) none := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [sum_ei]
    ring
  rw [xf_val, vx_val, bb_zz, h]
  simp only [sum_ei]
  rw [bE_symm F.even none (some (F.idx k))]
  unfold xB xBP
  ring

lemma bb_xy (d : Fin F.n → ℝ) (y : Fin F.N → ℝ) : bb F (xf F d) (yq F y) = bxm F d y := by
  rw [xf_val, bb_zyq]
  rfl

lemma bb_xx (d : Fin F.n → ℝ) :
    bb F (xf F d) (xf F d) = (∑ i, d i * xB F d i) + xfp F d * xBP F d := by
  have h : ∑ i, d i * ((∑ k, d k * bE F.even (some (F.idx i)) (some (F.idx k)))
        + xfp F d * bE F.even (some (F.idx i)) none)
      = ∑ i, d i * xB F d i := by
    refine sum_congr rfl fun i _ => ?_
    unfold xB
    congr 2
    exact sum_congr rfl fun k _ => by rw [bE_symm]
  have h' : ∑ k, d k * bE F.even none (some (F.idx k))
      = ∑ i, d i * bE F.even (some (F.idx i)) none :=
    sum_congr rfl fun k _ => by rw [bE_symm]
  rw [xf_val, bb_zz, h, h']
  rfl

lemma cc_yy (y y' : Fin F.N → ℝ) : cc F (yq F y) (yq F y') = CC F y y' := cc_yq F y y'

variable (Q : Matrix (Fin F.N) (Fin F.n) ℝ) (q : Fin F.N → ℝ) (d : Fin F.n → ℝ)
  (lam : Fin F.n → ℝ) (mu : ℝ)

theorem Emat_val (i k : Fin F.n) :
    Emat F Q i k = VV F i k - 2 * VM F (colQ F Q k) i + CC F (colQ F Q i) (colQ F Q k) := by
  show bb F (vx F i) (vx F k) - 2 * bb F (vx F i) (my F Q k) + cc F (my F Q i) (my F Q k) = _
  rw [my_val, my_val, bb_vv, bb_vy, cc_yy]

theorem resid_val (i : Fin F.n) :
    resid F Q q d i = (xB F d i + pv F i * xBP F d) - bxm F d (colQ F Q i) + VM F q i
      - CC F q (colQ F Q i) := by
  unfold resid
  rw [my_val, bb_xv, bb_xy, bb_vy, cc_yy]

theorem E0_val :
    E0 F q d = ((∑ i, d i * xB F d i) + xfp F d * xBP F d) + 2 * bxm F d q + CC F q q := by
  unfold E0
  rw [bb_xx, bb_xy, cc_yy]

/-! ## The tail rows -/

/-- Response entry of a low mode, and of the pole function, with frequency `j`. -/
noncomputable def rxl (j : ℕ) (i : Fin F.n) : ℝ :=
  bE F.even (some (F.idx i)) (some j) - 2 * sg F.even * cl F i * cm F.even j

noncomputable def prow (j : ℕ) : ℝ :=
  bE F.even none (some j) - 2 * sg F.even * Bm F.even * cm F.even j

lemma rowR_z (j : ℕ) (u : Fin F.n → ℝ) (p : ℝ) :
    rowR F j (cvec F u (fun _ => 0) p) = (∑ i, u i * rxl F j i) + p * prow F j := by
  unfold rowR
  rw [zsum F u p (fun s => bE F.even s (some j)
    - 2 * sg F.even * Represent.mom F.even s * cm F.even j)]
  rfl

lemma rowC_y (j : ℕ) (y : Fin F.N → ℝ) : rowC F j (yq F y) = rowv F (cE F.even) y (some j) := by
  unfold rowC
  exact yq_row F (cE F.even) y (some j)

theorem zent_val (j : ℕ) (h : Tl F j) (i : Fin F.n) :
    zent F Q lam j i = (rxl F j i + pv F i * prow F j) - rowv F (cE F.even) (colQ F Q i) (some j)
      - cm F.even j * lam i := by
  unfold zent
  rw [if_pos h, vx_val, my_val, rowR_z, rowC_y]
  simp only [sum_ei]

theorem eent_val (j : ℕ) (h : Tl F j) :
    eent F q d mu j = ((∑ i, d i * rxl F j i) + xfp F d * prow F j)
      + rowv F (cE F.even) q (some j) - mu * cm F.even j := by
  unfold eent
  rw [if_pos h, xf_val, rowR_z, rowC_y]

end CRALP.Rows

#print axioms CRALP.Rows.cc_yq
#print axioms CRALP.Rows.bb_yq
#print axioms CRALP.Rows.Emat_val
#print axioms CRALP.Rows.resid_val
#print axioms CRALP.Rows.E0_val
#print axioms CRALP.Rows.zent_val
#print axioms CRALP.Rows.eent_val
