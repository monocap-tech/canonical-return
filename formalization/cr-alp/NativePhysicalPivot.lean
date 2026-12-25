import Short
import NativePivotCoordinate

/-!
# CR-ALP AQ2 pivot: literal Short.Frame physical-column interface

This file is the intended *actual physical attachment* of the separately
kernel-checked abstract moment lemma. It is blocked from kernel certification
until the native Short.lean / ReturnBridge / WeilDefect import closure has
been reconstructed and checked at an immutable upstream ref.

It does not assert numerical CR-ALP-049 V equals any physical Gram row,
does not manufacture any missing 049 entry enclosure, and proves no PSD.
-/

namespace CRALP.NativePhysicalPivot

open CRALP.Assembly CRALP.Attachment CRALP.Short CRALP.NativePivotCoordinate

variable (F : Frame)

/-- Actual Short.Frame pole pairing, indexed by its frozen low modes. -/
noncomputable def lowPole : Fin F.n → ℝ :=
  fun i => c F (F.idx i)

/-- The literal physical trial assembled from the AQ2 pivot coefficients. -/
noncomputable def aq2Physical (x : Fin F.n → ℝ) (pivot : Fin F.n) :
    paritySub D F.s :=
  physicalColumn (lowEl F) (poleEl F) x (lowPole F) pivot (Bp F)

/-- The raw AQ2 pivot/pole recipe is orthogonal to the literal physical pole
    of Short.Frame, conditional only on nonzero pivot moment. -/
theorem aq2Physical_moment_null
    (x : Fin F.n → ℝ) (pivot : Fin F.n)
    (hc : c F (F.idx pivot) ≠ 0) :
    m F (aq2Physical F x pivot) = 0 := by
  unfold aq2Physical
  apply physicalColumn_moment_null
    (basis := lowEl F) (pole := poleEl F) (moment := m F)
    (x := x) (c := lowPole F) (pivot := pivot) (B := Bp F)
  · exact hc
  · exact (Bp_pos F).ne'
  · intro i
    exact m_low F i
  · exact m_pole F

#print axioms CRALP.NativePhysicalPivot.aq2Physical_moment_null
