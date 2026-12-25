import NativeRowAttachment

/-!
# CR-ALP-046 energy matrix H attached to the literal form on Short.Frame

Source: `src/audits/cr_alp_046_full_finite.py`, `Hss`, `build` (`Hb`, `Hbb`,
`H`, `convert`), reused unchanged by `cr_alp_049_trial_inverse.py`.

Source reading: 046's `Hss(i,j)`, `Hb[j]`, `Hbb` have the shapes of Lean's
literal entries `Assemble.bD/bN`, `bMP`, `bPP` (proved equal to the form `Wb`
on modes and pole by `Assemble.B_entry`), except that each Lean entry carries
one more term, `2 sg e · m(f) · m(g)`, with `m` the pole pairing (`cm` on modes,
`Bm` on the pole). Below, `hss046`, `hb046`, `hbb046` are the Lean entries with
that term removed, `hproj046` is 046's projected Gram
`Hss - c_i/B Hb_j - c_j/B Hb_i + c_i c_j/B² Hbb`, and `conv046` is `convert`.

Kernel-checked here (exact, no numerics):
* `proj_gram`: the literal form on `Short.projEl` is `hproj046` — the removed
  pole term cancels exactly on pole-null vectors;
* `basis_gram`: the literal form on the 046 basis is `conv046 hproj046`;
* `column_gram`: the literal form on two 049/AQ2 columns is `xᵀ H y` with that
  `H`, so 049's `VᵀHV` and AQ2's matrix tests are values of the literal form.

Not proved here: that 046's interval numbers enclose `hss046`, `hb046`,
`hbb046` (special functions, prime sums), any `Checks` field, any PSD.
-/

namespace CRALP.NativeFormAttachment

open Finset CRALP.Assembly CRALP.Attachment CRALP.Short CRALP.Assemble
  CRALP.NativeRowAttachment CRALP.NativePhysicalPivot

/-- 046 `Hss(i,j)`: the literal sine-sine entry without the pole rank-one term. -/
noncomputable def hss046 (e : Bool) (i j : ℕ) : ℝ :=
  bE e (some i) (some j)
    - 2 * CRALP.Entries.sg e * CRALP.GammaEntries.cm e i * CRALP.GammaEntries.cm e j

/-- 046 `Hb[j]`: the literal mode-pole entry without the pole rank-one term. -/
noncomputable def hb046 (e : Bool) (j : ℕ) : ℝ :=
  bE e (some j) none
    - 2 * CRALP.Entries.sg e * CRALP.GammaEntries.cm e j * CRALP.PoleGamma.Bm e

/-- 046 `Hbb`: the literal pole-pole entry without the pole rank-one term. -/
noncomputable def hbb046 (e : Bool) : ℝ :=
  bE e none none
    - 2 * CRALP.Entries.sg e * CRALP.PoleGamma.Bm e * CRALP.PoleGamma.Bm e

/-- 046 projected Gram `H[i][j]` before `convert`. -/
noncomputable def hproj046 (e : Bool) (i j : ℕ) : ℝ :=
  hss046 e i j
    - CRALP.GammaEntries.cm e i / CRALP.PoleGamma.Bm e * hb046 e j
    - CRALP.GammaEntries.cm e j / CRALP.PoleGamma.Bm e * hb046 e i
    + CRALP.GammaEntries.cm e i * CRALP.GammaEntries.cm e j / CRALP.PoleGamma.Bm e ^ 2
      * hbb046 e

/-- 046 `convert` with pivot `p` and `lam a = c_a / c_p`. -/
noncomputable def conv046 {n : ℕ} (X : Fin n → Fin n → ℝ) (lam : Fin n → ℝ)
    (p i j : Fin n) : ℝ :=
  X i j - (if i ≠ p then lam i * X p j else 0) - (if j ≠ p then lam j * X i p else 0)
    + (if i ≠ p ∧ j ≠ p then lam i * lam j * X p p else 0)

variable (F : Frame)

lemma bsub1 (x y z : paritySub D F.s) : Bs F (x - y) z = Bs F x z - Bs F y z := by
  have h : Bs F (x - y) = Bs F x - Bs F y := LinearMap.map_sub (Bs F) x y
  rw [h]
  rfl

lemma bsub2 (x y z : paritySub D F.s) : Bs F x (y - z) = Bs F x y - Bs F x z :=
  LinearMap.map_sub (Bs F x) y z

lemma bsmul1 (r : ℝ) (x z : paritySub D F.s) : Bs F (r • x) z = r * Bs F x z := by
  have h : Bs F (r • x) = r • Bs F x := LinearMap.map_smul (Bs F) r x
  rw [h]
  rfl

lemma bsmul2 (r : ℝ) (x z : paritySub D F.s) : Bs F x (r • z) = r * Bs F x z :=
  LinearMap.map_smul (Bs F x) r z

theorem proj_gram (i j : Fin F.n) :
    Bs F (projEl F i) (projEl F j) = hproj046 F.even (F.idx i) (F.idx j) := by
  have hci := c_mode F (F.idx i) (F.idx_par i)
  have hcj := c_mode F (F.idx j) (F.idx_par j)
  have hB := Bp_eq F
  have hB0 : CRALP.PoleGamma.Bm F.even ≠ 0 := by rw [← hB]; exact (Bp_pos F).ne'
  have g : ∀ g h : Gen F, Bs F (gen F g) (gen F h) = bE F.even (lab F g) (lab F h) :=
    gram_B F
  have e1 : Bs F (projEl F i) (projEl F j)
      = (Bs F (lowEl F i) (lowEl F j) - (c F (F.idx j) / Bp F) * Bs F (lowEl F i) (poleEl F))
        - (c F (F.idx i) / Bp F) * (Bs F (poleEl F) (lowEl F j)
          - (c F (F.idx j) / Bp F) * Bs F (poleEl F) (poleEl F)) := by
    unfold projEl
    simp only [bsub1, bsub2, bsmul1, bsmul2]
    ring
  have e2 : Bs F (lowEl F i) (lowEl F j) = bE F.even (some (F.idx i)) (some (F.idx j)) :=
    g (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j))
  have e3 : Bs F (lowEl F i) (poleEl F) = bMP F.even (F.idx i) :=
    g (Sum.inl (Sum.inl i)) (Sum.inr ())
  have e4 : Bs F (poleEl F) (lowEl F j) = bMP F.even (F.idx j) :=
    g (Sum.inr ()) (Sum.inl (Sum.inl j))
  have e5 : Bs F (poleEl F) (poleEl F) = bPP F.even := g (Sum.inr ()) (Sum.inr ())
  rw [e1, e2, e3, e4, e5, hci, hcj, hB]
  unfold hproj046 hss046 hb046 hbb046
  have hb1 : bE F.even (some (F.idx j)) none = bMP F.even (F.idx j) := rfl
  have hb2 : bE F.even (some (F.idx i)) none = bMP F.even (F.idx i) := rfl
  have hb3 : bE F.even none none = bPP F.even := rfl
  rw [hb1, hb2, hb3]
  have hα : CRALP.GammaEntries.cm F.even (F.idx i) / CRALP.PoleGamma.Bm F.even
      * CRALP.PoleGamma.Bm F.even = CRALP.GammaEntries.cm F.even (F.idx i) :=
    div_mul_cancel₀ _ hB0
  linear_combination (2 * CRALP.Entries.sg F.even * CRALP.GammaEntries.cm F.even (F.idx j)
    * ((CRALP.PoleGamma.Bm F.even)⁻¹ * CRALP.PoleGamma.Bm F.even - 1)) * hα

theorem basis_gram (p : Fin F.n) (hc : c F (F.idx p) ≠ 0) (i j : Fin F.n) :
    Bs F (basis049 F p i) (basis049 F p j)
      = conv046 (fun a b => hproj046 F.even (F.idx a) (F.idx b))
          (fun a => c F (F.idx a) / c F (F.idx p)) p i j := by
  rw [basis049_eq_projEl F p hc i, basis049_eq_projEl F p hc j]
  unfold conv046
  by_cases hi : i = p <;> by_cases hj : j = p
  · subst hi
    subst hj
    simp only [eq_self_iff_true, if_true, if_false, ne_eq, not_true_eq_false, not_false_eq_true,
      and_true, true_and, and_false, false_and, and_self, sub_zero, add_zero, bsub1, bsub2,
      bsmul1, bsmul2, proj_gram]
  · subst hi
    simp only [hj, eq_self_iff_true, if_true, if_false, ne_eq, not_true_eq_false, not_false_eq_true,
      and_true, true_and, and_false, false_and, and_self, sub_zero, add_zero, bsub1, bsub2,
      bsmul1, bsmul2, proj_gram]
    ring
  · subst hj
    simp only [hi, eq_self_iff_true, if_true, if_false, ne_eq, not_true_eq_false, not_false_eq_true,
      and_true, true_and, and_false, false_and, and_self, sub_zero, add_zero, bsub1, bsub2,
      bsmul1, bsmul2, proj_gram]
    ring
  · simp only [hi, hj, eq_self_iff_true, if_true, if_false, ne_eq, not_true_eq_false, not_false_eq_true,
      and_true, true_and, and_false, false_and, and_self, sub_zero, add_zero, bsub1, bsub2,
      bsmul1, bsmul2, proj_gram]
    ring

theorem column_gram (x y : Fin F.n → ℝ) (p : Fin F.n) :
    Bs F (aq2Physical F x p) (aq2Physical F y p)
      = ∑ i, ∑ j, x i * y j * Bs F (basis049 F p i) (basis049 F p j) := by
  rw [aq2Physical_eq_basis049, aq2Physical_eq_basis049]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Both sectors, unconditionally: the literal form on two 049/AQ2 columns is
    `xᵀ H y` with `H = conv046 hproj046`. -/
theorem column_gram_even (x y : Fin evenFrame.n → ℝ) :
    Bs evenFrame (aq2Physical evenFrame x p0e) (aq2Physical evenFrame y p0e)
      = ∑ i, ∑ j, x i * y j
          * conv046 (fun a b => hproj046 true (evenFrame.idx a) (evenFrame.idx b))
              (fun a => c evenFrame (evenFrame.idx a) / c evenFrame (evenFrame.idx p0e))
              p0e i j := by
  rw [column_gram]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (fun t => x i * y j * t) (basis_gram evenFrame p0e even_pivot_ne i j)

theorem column_gram_odd (x y : Fin oddFrame.n → ℝ) :
    Bs oddFrame (aq2Physical oddFrame x p0o) (aq2Physical oddFrame y p0o)
      = ∑ i, ∑ j, x i * y j
          * conv046 (fun a b => hproj046 false (oddFrame.idx a) (oddFrame.idx b))
              (fun a => c oddFrame (oddFrame.idx a) / c oddFrame (oddFrame.idx p0o))
              p0o i j := by
  rw [column_gram]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (fun t => x i * y j * t) (basis_gram oddFrame p0o odd_pivot_ne i j)

#print axioms CRALP.NativeFormAttachment.proj_gram
#print axioms CRALP.NativeFormAttachment.basis_gram
#print axioms CRALP.NativeFormAttachment.column_gram
#print axioms CRALP.NativeFormAttachment.column_gram_even
#print axioms CRALP.NativeFormAttachment.column_gram_odd

end CRALP.NativeFormAttachment
