import SumCore
import CertCore

/-! From the boxes of one sector to the certificate matrices and the final inequalities.
Core Lean only. -/

namespace CRALP.Join
open CRALP.Pilot CRALP.Freq CRALP.Rows CRALP.Cert

def bent (B : List (List Box)) (i k : Nat) : Box := (B.getD i []).getD k ⟨0, 0⟩

def tab {α : Type} (n : Nat) (f : Nat → Nat → α) : List (List α) :=
  (List.range n).map fun i => (List.range n).map fun k => f i k

def midM (n : Nat) (B : List (List Box)) : List (List Int) :=
  tab n fun i k => (bent B i k).lo + (bent B i k).hi + (bent B k i).lo + (bent B k i).hi

def radM (n : Nat) (B : List (List Box)) : List (List Int) :=
  tab n fun i k => ((bent B i k).hi - (bent B i k).lo) + ((bent B k i).hi - (bent B k i).lo)

def certB (n : Nat) (B : List (List Box)) (L : List (List Int)) : Bool :=
  certOk gS n (midM n B) (radM n B) L

def pt (x : Int) : Box := ⟨x, x⟩

def iget (H : List (List Int)) (i k : Nat) : Int := (H.getD i []).getD k 0

def ptRow (n : Nat) (H : List (List Int)) (i : Nat) : List Box :=
  (List.range n).map fun k => pt (iget H i k)

def correctedB (n : Nat) (E : List (List Box)) (H : List (List Int)) : List (List Box) :=
  tab n fun i k => gsub (bent E i k) (pt (iget H i k))

/-- The rows of `H W`. -/
def hwB (n : Nat) (H W : List (List Int)) : List (List Box) :=
  (List.range n).map fun a =>
    sumScaled ((List.range n).map fun b => (pt (iget H a b), ptRow n W b)) (zeros n)

def whwB (n : Nat) (H W : List (List Int)) : List (List Box) :=
  let HW := hwB n H W
  sumOuter ((List.range n).map fun a => (ptRow n W a, HW.getD a [])) (zmat n n)

def basisB (n : Nat) (kz : Int) (H W : List (List Int)) : List (List Box) :=
  let M := whwB n H W
  tab n fun i k => gsub (gmul (pt kz) (bent M i k)) (if i == k then ofQ 1 1 else ⟨0, 0⟩)

def prefixM (n : Nat) (pz : Int) (H : List (List Int)) (G : List (List Box)) :
    List (List Box) :=
  tab n fun i k => gsub (gmul (pt pz) (pt (iget H i k))) (bent G i k)

/-- `β H - r rᵀ`, exactly, on the grid 10^-160. -/
def residualM (n : Nat) (bz : Int) (H : List (List Int)) (r : List Box) : List (List Box) :=
  tab n fun i k =>
    let a := r.getD i ⟨0, 0⟩
    let b := r.getD k ⟨0, 0⟩
    ⟨bz * iget H i k - hi4 (a.lo * b.lo) (a.lo * b.hi) (a.hi * b.lo) (a.hi * b.hi),
     bz * iget H i k - lo4 (a.lo * b.lo) (a.lo * b.hi) (a.hi * b.lo) (a.hi * b.hi)⟩

def idcB : Box := ofQ 125000000 227867307

def crossOk (pz : Int) (tau : Box) (rn : Int) : Bool :=
  decide ((gadd (pt pz) (gmul tau idcB)).hi ≤ (ofQ rn 100).lo)

def posOk (e0 : Box) : Bool := decide (0 < e0.lo)

def uOk (u tt e0 : Box) (um : Int) : Bool :=
  decide ((gadd u (gmul tt idcB)).hi ≤ (gmul (ofQ um 100) e0).lo)

def betaOk (bz : Int) (e0 : Box) (rn : Int) : Bool :=
  decide (bz ≤ (gmul (ofQ (100 - rn) (100 * 100000000000000000000)) e0).lo)

end CRALP.Join
