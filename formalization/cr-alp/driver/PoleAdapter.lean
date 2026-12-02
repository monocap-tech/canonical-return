import RowSound

/-! Common pole normalization and its bank-column receiver.
    The sign check on the actual computed denominator is mandatory. -/

namespace CRALP.Driver

open Finset CRALP.Pilot CRALP.Freq CRALP.Short CRALP.Rows
  CRALP.PoleGamma CRALP.GammaSine CRALP.Represent
open scoped BigOperators
set_option autoImplicit false

variable (F : Frame)

def poleDen (bm : Box) (mc : Fin F.n → Box) : Box :=
  gsub bm (dotBB ((List.finRange F.n).map mc)
    ((List.finRange F.n).map mc) ⟨0, 0⟩)

theorem poleDen_sound (bm : Box) (mc : Fin F.n → Box)
    (hbm : Encl bm (Bm F.even))
    (hmc : ∀ i, Encl (mc i) (cl F i)) :
    Encl (poleDen F bm mc) (Bm F.even - ∑ i, cl F i ^ 2) := by
  unfold poleDen
  have h := dot_fin mc mc (cl F) (cl F) hmc hmc
  simpa only [pow_two] using encl_sub hbm h

def poleRatio (bm : Box) (mc : Fin F.n → Box)
    (mb : Fin F.N → Box) (b : Fin F.N) : Box :=
  gdiv (mb b) (poleDen F bm mc)

theorem poleRatio_sound (bm : Box) (mc : Fin F.n → Box)
    (mb : Fin F.N → Box)
    (hbm : Encl bm (Bm F.even))
    (hmc : ∀ i, Encl (mc i) (cl F i))
    (hmb : ∀ b, Encl (mb b) (cb F b))
    (hpos : 0 < (poleDen F bm mc).lo) (b : Fin F.N) :
    Encl (poleRatio F bm mc mb b)
      (cb F b / (Bm F.even - ∑ i, cl F i ^ 2)) :=
  encl_divP (hmb b) (poleDen_sound F bm mc hbm hmc) hpos

theorem kap_from_pole_boxes (K : ℕ) (Y : Fin F.N → List ℤ)
    (hY : ∀ b, (Y b).length = K)
    (bm : Box) (mc : Fin F.n → Box) (mb : Fin F.N → Box)
    (hbm : Encl bm (Bm F.even))
    (hmc : ∀ i, Encl (mc i) (cl F i))
    (hmb : ∀ b, Encl (mb b) (cb F b))
    (hpos : 0 < (poleDen F bm mc).lo) :
    KapIn F (K := K) Y
      (colSum K ((List.finRange F.N).map fun b =>
        (poleRatio F bm mc mb b, Y b))) :=
  kap_sound F Y hY (poleRatio F bm mc mb)
    (poleRatio_sound F bm mc mb hbm hmc hmb hpos)

end CRALP.Driver

#print axioms CRALP.Driver.poleDen_sound
#print axioms CRALP.Driver.poleRatio_sound
#print axioms CRALP.Driver.kap_from_pole_boxes
