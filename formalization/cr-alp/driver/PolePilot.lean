import PoleAdapter
import DriverFrames

/-! Actual fixed-sector pole normalization. The frequency box vB is supplied
    by the existing unconditional analytic enclosure, not by a decimal oracle. -/
namespace CRALP.Driver
open Finset CRALP.Pilot CRALP.Freq CRALP.Short CRALP.Rows
  CRALP.PoleGamma CRALP.GammaSine CRALP.Represent
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def lowMom (F : Frame) (i : Fin F.n) : Box :=
  cmBox F.even (vB (F.idx i))

def bankMom (F : Frame) (b : Fin F.N) : Box :=
  cmBox F.even (vB (F.bank b))

theorem lowMom_sound (F : Frame)
    (ok : ∀ i : Fin F.n, cmOk (vB (F.idx i)) = true) (i : Fin F.n) :
    Encl (lowMom F i) (cl F i) :=
  cm_sound F.even (F.idx i) (encl_v (F.idx i)) (ok i)

theorem bankMom_sound (F : Frame)
    (ok : ∀ b : Fin F.N, cmOk (vB (F.bank b)) = true) (b : Fin F.N) :
    Encl (bankMom F b) (cb F b) :=
  cm_sound F.even (F.bank b) (encl_v (F.bank b)) (ok b)

theorem evenLowOk : ∀ i : Fin evenFrame.n, cmOk (vB (evenFrame.idx i)) = true := by
  decide +kernel
theorem oddLowOk : ∀ i : Fin oddFrame.n, cmOk (vB (oddFrame.idx i)) = true := by
  decide +kernel
theorem evenBankOk : ∀ b : Fin evenFrame.N, cmOk (vB (evenFrame.bank b)) = true := by
  decide +kernel
theorem oddBankOk : ∀ b : Fin oddFrame.N, cmOk (vB (oddFrame.bank b)) = true := by
  decide +kernel

theorem evenDenPos : 0 < (poleDen evenFrame (bmB evenFrame.even) (lowMom evenFrame)).lo := by
  decide +kernel
theorem oddDenPos : 0 < (poleDen oddFrame (bmB oddFrame.even) (lowMom oddFrame)).lo := by
  decide +kernel

theorem evenKap (K : ℕ) (Y : Fin evenFrame.N → List ℤ)
    (hY : ∀ b, (Y b).length = K) :
    KapIn evenFrame (K := K) Y
      (colSum K ((List.finRange evenFrame.N).map fun b =>
        (poleRatio evenFrame (bmB evenFrame.even) (lowMom evenFrame) (bankMom evenFrame) b, Y b))) :=
  kap_from_pole_boxes evenFrame K Y hY _ _ _ (encl_bm _)
    (lowMom_sound evenFrame evenLowOk) (bankMom_sound evenFrame evenBankOk) evenDenPos

theorem oddKap (K : ℕ) (Y : Fin oddFrame.N → List ℤ)
    (hY : ∀ b, (Y b).length = K) :
    KapIn oddFrame (K := K) Y
      (colSum K ((List.finRange oddFrame.N).map fun b =>
        (poleRatio oddFrame (bmB oddFrame.even) (lowMom oddFrame) (bankMom oddFrame) b, Y b))) :=
  kap_from_pole_boxes oddFrame K Y hY _ _ _ (encl_bm _)
    (lowMom_sound oddFrame oddLowOk) (bankMom_sound oddFrame oddBankOk) oddDenPos

end CRALP.Driver

#print axioms CRALP.Driver.evenDenPos
#print axioms CRALP.Driver.oddDenPos
#print axioms CRALP.Driver.evenKap
#print axioms CRALP.Driver.oddKap
