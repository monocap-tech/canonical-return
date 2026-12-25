import Assemble
import NativePhysicalPivot
import NativePivotBasis

/-!
# CR-ALP-049 V columns attached to literal Short.Frame vectors

Typed dictionary (replaces the Dec 22 candidate `row_i(projEl F p) = V049[i,p]`,
which had the wrong type): the 049 matrix `V` is a coefficient matrix, not a
matrix of pairings. In the saved 046 order `ids = [k+2, ..., k]`, column `p` of
`V` is the physical vector

  `∑ q, V[q,p] • basis049 F 0 (finRotate q)`

where `basis049` is the 046 pivoted pole-null basis built from `Short.lowEl`,
`Short.poleEl`, `Short.c` and `Short.Bp`, and the pivot mode `k = F.idx 0`
sits at the last source position. Proved here:

* the 046 basis equals the `convert` of `Short.projEl` (`basis049_eq_projEl`);
* the AQ2 recipe `aq2Physical` assembles exactly that column
  (`aq2Physical_eq_basis049`, `source_column_even/odd`);
* source mode indices `[k+2, ..., k]` (`even_source_index`, `odd_source_index`);
* the 046 scalars are Short's own (`c_even/odd`, `Bp_even/odd` restate the
  closed forms `2 v_j P(-a)/(√a (v_j²+1/4))` and `sinh a ± a` already proved
  in `Assemble`), and the pivot moment is nonzero, so every 049 and AQ2
  column is pole-null with no hypothesis (`column_moment_null_even/odd`).

Not proved here: that 049's energy congruence `Vᵀ H V ≈ I` holds for the
literal form on these vectors (`H` attachment), any `Checks` field, any PSD.
-/

namespace CRALP.NativeRowAttachment

open Finset CRALP.Assembly CRALP.Attachment CRALP.Short CRALP.NativePivotCoordinate
  CRALP.NativePhysicalPivot CRALP.NativePivotBasis

variable (F : Frame)

/-- Frame index 0 (the pivot mode `k`) in each sector. -/
def p0e : Fin evenFrame.n := ⟨0, show 0 < 43 by norm_num⟩
def p0o : Fin oddFrame.n := ⟨0, show 0 < 42 by norm_num⟩

/-- 046/049 pivoted low basis on the literal Short.Frame vectors. -/
noncomputable def basis049 (p i : Fin F.n) : paritySub D F.s :=
  pivotVec (lowEl F) (poleEl F) (lowPole F) p (Bp F) i

theorem basis049_eq_projEl (p : Fin F.n) (hc : c F (F.idx p) ≠ 0) (i : Fin F.n) :
    basis049 F p i =
      if i = p then projEl F p
      else projEl F i - (c F (F.idx i) / c F (F.idx p)) • projEl F p :=
  pivotVec_of_proj (lowEl F) (poleEl F) (lowPole F) p (Bp F) hc i

theorem basis049_moment_null (p : Fin F.n) (hc : c F (F.idx p) ≠ 0) (i : Fin F.n) :
    m F (basis049 F p i) = 0 :=
  pivotVec_moment_null (lowEl F) (poleEl F) (m F) (lowPole F) p (Bp F) hc
    (Bp_pos F).ne' (fun i => m_low F i) (m_pole F) i

theorem aq2Physical_eq_basis049 (x : Fin F.n → ℝ) (p : Fin F.n) :
    aq2Physical F x p = ∑ i, x i • basis049 F p i :=
  physicalColumn_eq_sum (lowEl F) (poleEl F) x (lowPole F) p (Bp F)

/-! ## The two sectors -/

theorem even_source_index (q : Fin 43) :
    evenFrame.idx (finRotate 43 q) = if (q : ℕ) = 42 then 1 else 2 * (q : ℕ) + 3 := by
  show 2 * ((finRotate (42 + 1) q : Fin (42 + 1)) : ℕ) + 1 = _
  rw [source_index 42 q]
  split_ifs <;> omega

theorem odd_source_index (q : Fin 42) :
    oddFrame.idx (finRotate 42 q) = if (q : ℕ) = 41 then 2 else 2 * (q : ℕ) + 4 := by
  show 2 * ((finRotate (41 + 1) q : Fin (41 + 1)) : ℕ) + 2 = _
  rw [source_index 41 q]
  split_ifs <;> omega

theorem c_even (j : ℕ) (h : -((-1 : ℝ) ^ j) = evenFrame.s) :
    c evenFrame j = CRALP.GammaEntries.cm true j :=
  CRALP.Assemble.c_mode evenFrame j h

theorem c_odd (j : ℕ) (h : -((-1 : ℝ) ^ j) = oddFrame.s) :
    c oddFrame j = CRALP.GammaEntries.cm false j :=
  CRALP.Assemble.c_mode oddFrame j h

theorem Bp_even : Bp evenFrame = CRALP.PoleGamma.Bm true :=
  CRALP.Assemble.Bp_eq evenFrame

theorem Bp_odd : Bp oddFrame = CRALP.PoleGamma.Bm false :=
  CRALP.Assemble.Bp_eq oddFrame

theorem cm_ne_zero (e : Bool) (j : ℕ) (hj : 1 ≤ j) : CRALP.GammaEntries.cm e j ≠ 0 := by
  unfold CRALP.GammaEntries.cm
  have ha : (0 : ℝ) < a := CRALP.GammaSine.a_pos
  have hv : 0 < CRALP.GammaSine.v j := by
    unfold CRALP.GammaSine.v
    have hj' : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_pos (mul_pos Real.pi_pos hj') (by linarith)
  have hP : CRALP.Entries.P e (-a) ≠ 0 := by
    unfold CRALP.Entries.P
    cases e
    · show Real.sinh (-a / 2) ≠ 0
      rw [Ne, Real.sinh_eq_zero]
      intro h
      linarith
    · show Real.cosh (-a / 2) ≠ 0
      exact (Real.cosh_pos _).ne'
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hd : 0 < Real.sqrt a * (CRALP.GammaSine.v j ^ 2 + 1 / 4) := mul_pos hs (by positivity)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hv.ne') hP) hd.ne'

theorem even_pivot_ne : c evenFrame (evenFrame.idx p0e) ≠ 0 := by
  rw [c_even _ (evenFrame.idx_par p0e)]
  exact cm_ne_zero true _ (evenFrame.idx_pos p0e)

theorem odd_pivot_ne : c oddFrame (oddFrame.idx p0o) ≠ 0 := by
  rw [c_odd _ (oddFrame.idx_par p0o)]
  exact cm_ne_zero false _ (oddFrame.idx_pos p0o)

/-- A 049 column in saved order (even sector) is the AQ2 physical column. -/
theorem source_column_even (x : Fin 43 → ℝ) :
    aq2Physical evenFrame (x ∘ (finRotate 43).symm) p0e
      = ∑ q, x q • basis049 evenFrame p0e (finRotate 43 q) :=
  source_order_column 42 (lowEl evenFrame) (poleEl evenFrame) (lowPole evenFrame)
    (Bp evenFrame) x

theorem source_column_odd (x : Fin 42 → ℝ) :
    aq2Physical oddFrame (x ∘ (finRotate 42).symm) p0o
      = ∑ q, x q • basis049 oddFrame p0o (finRotate 42 q) :=
  source_order_column 41 (lowEl oddFrame) (poleEl oddFrame) (lowPole oddFrame)
    (Bp oddFrame) x

/-- Every 049/AQ2 column is pole-null in the literal frame, unconditionally. -/
theorem column_moment_null_even (x : Fin evenFrame.n → ℝ) :
    m evenFrame (aq2Physical evenFrame x p0e) = 0 :=
  aq2Physical_moment_null evenFrame x p0e even_pivot_ne

theorem column_moment_null_odd (x : Fin oddFrame.n → ℝ) :
    m oddFrame (aq2Physical oddFrame x p0o) = 0 :=
  aq2Physical_moment_null oddFrame x p0o odd_pivot_ne

#print axioms CRALP.NativeRowAttachment.basis049_eq_projEl
#print axioms CRALP.NativeRowAttachment.basis049_moment_null
#print axioms CRALP.NativeRowAttachment.aq2Physical_eq_basis049
#print axioms CRALP.NativeRowAttachment.even_source_index
#print axioms CRALP.NativeRowAttachment.odd_source_index
#print axioms CRALP.NativeRowAttachment.c_even
#print axioms CRALP.NativeRowAttachment.c_odd
#print axioms CRALP.NativeRowAttachment.Bp_even
#print axioms CRALP.NativeRowAttachment.Bp_odd
#print axioms CRALP.NativeRowAttachment.cm_ne_zero
#print axioms CRALP.NativeRowAttachment.even_pivot_ne
#print axioms CRALP.NativeRowAttachment.odd_pivot_ne
#print axioms CRALP.NativeRowAttachment.source_column_even
#print axioms CRALP.NativeRowAttachment.source_column_odd
#print axioms CRALP.NativeRowAttachment.column_moment_null_even
#print axioms CRALP.NativeRowAttachment.column_moment_null_odd

end CRALP.NativeRowAttachment
