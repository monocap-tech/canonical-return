import Short

/-!
# AP3/AQ2 to Short.Frame: first exact coordinate-transfer lemma

The AQ2 producer computes Vt[i,j] = ∑ k, V[i,perm[k]] * LDL[k,j].
This module proves the corresponding identity for actual Short.projEl
physical vectors under an explicit raw-entry attachment hypothesis.

IMPORTANT: raw_entry_attachment is NOT supplied here. In particular the
numerical CR-ALP-049 V array is not asserted definitionally equal to
a native Lean physical coordinate. No PSD result follows from this file.
-/

namespace CRALP.NativeCoordinateBridge

open Finset CRALP.Assembly CRALP.Attachment CRALP.Short

variable (F : Frame)
variable (perm : Equiv.Perm (Fin F.n))
variable (LDL : Matrix (Fin F.n) (Fin F.n) ℝ)

/-- The actual physical low column after the producer's permutation and LDL mixing. -/
noncomputable def physicalColumn (j : Fin F.n) : paritySub D F.s :=
  ∑ k : Fin F.n, LDL k j • projEl F (perm k)

/-- Linear physical observables obey the exact AQ2 permutation/LDL formula. -/
theorem physicalColumn_apply
    (row : paritySub D F.s →ₗ[ℝ] ℝ) (j : Fin F.n) :
    row (physicalColumn F perm LDL j) =
      ∑ k : Fin F.n, LDL k j * row (projEl F (perm k)) := by
  simp [physicalColumn, map_sum, map_smul, smul_eq_mul]

/-- The first source-to-native interface: attaching each raw producer row to
    the literal Short.projEl physical vector transfers the entire transformed
    column exactly. This is a conditional theorem, not the attachment itself. -/
theorem producerColumn_eq_physical
    (raw : Fin F.n → Fin F.n → ℝ)
    (row : Fin F.n → (paritySub D F.s →ₗ[ℝ] ℝ))
    (raw_entry_attachment : ∀ i p, row i (projEl F p) = raw i p)
    (i j : Fin F.n) :
    row i (physicalColumn F perm LDL j) =
      ∑ k : Fin F.n, raw i (perm k) * LDL k j := by
  rw [physicalColumn_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [raw_entry_attachment]
  ring

#print axioms CRALP.NativeCoordinateBridge.physicalColumn_apply
#print axioms CRALP.NativeCoordinateBridge.producerColumn_eq_physical
