import BlockCore
import FreqPoleCore

/-! The row computation on boxes: a vector has one box per column. Sums over the bank against the
integer columns are accumulated on the grid 10^-160 and rounded once. Core Lean only. -/

namespace CRALP.Rows
open CRALP.Pilot CRALP.Freq CRALP.Block

def zeros (K : Nat) : List Box := List.replicate K ⟨0, 0⟩

def vadd (a b : List Box) : List Box := List.zipWith gadd a b

def vsmul (x : Box) (v : List Box) : List Box := v.map (gmul x)

/-- `a + x * q` on the fine grid, for an integer `q` of either sign. -/
def stepB (x : Box) (q : Int) (a : Box) : Box :=
  if 0 ≤ q then ⟨a.lo + x.lo * q, a.hi + x.hi * q⟩ else ⟨a.lo + x.hi * q, a.hi + x.lo * q⟩

def axpyB {α : Type} (x : Box) : List Int → List Box → (List Box → α) → α
  | q :: qs, a :: acc, k => forceB (stepB x q a) fun s => axpyB x qs acc fun r => k (s :: r)
  | _, _, k => k []

def accum : List (Box × List Int) → List Box → List Box
  | [], acc => acc
  | (x, q) :: L, acc => axpyB x q acc fun a => accum L a

def round2 (b : Box) : Box := ⟨fl b.lo gS, ce b.hi gS⟩

/-- `Σ x_b * q_b / 10^80`, column by column. -/
def colSum (K : Nat) (L : List (Box × List Int)) : List Box := (accum L (zeros K)).map round2

/-- A contraction output `v` with error bound `w * A` in each column, as boxes. -/
def mkc (w : Int) (A v : List Int) : List Box :=
  List.zipWith (fun a x => round2 ⟨x - w * a, x + w * a⟩) A v

def dotBB : List Box → List Box → Box → Box
  | a :: as, b :: bs, acc => forceB (gadd acc (gmul a b)) fun s => dotBB as bs s
  | _, _, acc => acc

/-- `main + kap * h`. -/
def rowBox (main kap : List Box) (h : Box) : List Box :=
  List.zipWith (fun m k => gadd m (gmul k h)) main kap

def cmDen (v : Box) : Box := gmul rootAL (gadd (gmul v v) (ofQ 1 4))
/-- The pole coefficient of frequency box `v`. -/
def cmBox (e : Bool) (v : Box) : Box := gdiv (scale 2 (gmul v (b0B e))) (cmDen v)
def cmOk (v : Box) : Bool := decide (0 < (cmDen v).lo)

/-- `2 * sg * x`. -/
def sg2 (e : Bool) (x : Box) : Box := if e then scale 2 x else gneg (scale 2 x)

/-- The entries of frequency `g` against one low mode `f`: on the diagonal the two given boxes,
otherwise the rank-corrected response entry and the correction entry. -/
def lowOne (w : Int) (g f : Freq) (diag : Bool) (bd cd : Box) : Box × Box × Bool :=
  if diag then (bd, cd, true)
  else match entry w f g with
    | (r, c, o) => (⟨r, r + w⟩, ⟨c, c + w⟩, o)

/-- Correction row of a mode frequency. -/
def cmRow (w : Int) (A cs : List Int) (diag : List (Box × List Int)) (kap : List Box)
    (mcL cL : List Box) (cpj : Box) : List Box :=
  rowBox (vadd (mkc w A cs) (colSum A.length diag)) kap (gsub (dotBB mcL cL ⟨0, 0⟩) cpj)

/-- Response row of a low mode; `tsm` is `2 * sg * cm` of that mode and `cmY` the bank sum of the
pole coefficients. -/
def bmRow (w : Int) (A rs : List Int) (kap cmY : List Box) (tsm : Box) (mcL bL : List Box)
    (bpm : Box) : List Box :=
  rowBox (vadd (mkc w A rs) (vsmul tsm cmY)) kap (gsub (dotBB mcL bL ⟨0, 0⟩) bpm)

/-- A row of the pole function. -/
def poleRow (K : Nat) (L : List (Box × List Int)) (kap : List Box) (mcL xl : List Box)
    (xPP : Box) : List Box :=
  rowBox (colSum K L) kap (gsub (dotBB mcL xl ⟨0, 0⟩) xPP)

def prowBox (e : Bool) (bm mcj bpj : Box) : Box := gsub bpj (sg2 e (gmul bm mcj))

/-- Response coefficients of a tail frequency, one per low mode. -/
def zRow (prow mcj : Box) : List Box → List Box → List Box → List Box → List Box
  | rl :: rls, p :: pvs, c :: cms, l :: lams =>
    gsub (gsub (gadd rl (gmul p prow)) c) (gmul mcj l) :: zRow prow mcj rls pvs cms lams
  | _, _, _, _ => []

/-- Trial residual coefficient of a tail frequency. -/
def eVal (ds rl : List Box) (xfp prow cmn mu mcj : Box) : Box :=
  gsub (gadd (gadd (dotBB ds rl ⟨0, 0⟩) (gmul xfp prow)) cmn) (gmul mu mcj)

end CRALP.Rows
