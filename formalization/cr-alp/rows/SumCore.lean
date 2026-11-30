import RowCore

/-! Accumulation of the rows into the Gram sums and the final entries. Every sum is forced as it is
built. Core Lean only. -/

namespace CRALP.Rows
open CRALP.Pilot CRALP.Freq

def zipF {α : Type} (op : Box → Box → Box) : List Box → List Box → (List Box → α) → α
  | a :: as, b :: bs, k => forceB (op a b) fun s => zipF op as bs fun r => k (s :: r)
  | _, _, k => k []

/-- `M + u vᵀ`. -/
def addOuter {α : Type} (v : List Box) :
    List Box → List (List Box) → (List (List Box) → α) → α
  | x :: us, row :: M, k =>
    zipF (fun a b => gadd a (gmul x b)) row v fun r => addOuter v us M fun R => k (r :: R)
  | _, _, k => k []

def sumOuter : List (List Box × List Box) → List (List Box) → List (List Box)
  | [], M => M
  | (u, v) :: L, M => addOuter v u M fun M' => sumOuter L M'

def sumScaled : List (Box × List Box) → List Box → List Box
  | [], a => a
  | (x, v) :: L, a => zipF (fun p q => gadd p (gmul x q)) a v fun a' => sumScaled L a'

def zmat (n m : Nat) : List (List Box) := List.replicate n (zeros m)

def points (y : List Int) : List Box := y.map fun a => ⟨a, a⟩

/-- `cc` of the correction vectors, column against column. `bank` pairs the integer data of a bank
mode with its correction row; `lows` pairs a pole coefficient with the correction row of that low
mode. -/
def cmatBox (K : Nat) (bank : List (List Int × List Box)) (lows : List (Box × List Box))
    (cmp kap : List Box) : List (List Box) :=
  addOuter (List.zipWith gsub (sumScaled lows (zeros K)) cmp) kap
    (sumOuter (bank.map fun p => (points p.1, p.2)) (zmat K K)) fun M => M

/-- Inverse weight `1 / (Dcap - 21/8)` from the rational `Dcap`. -/
def iwBox (q : Int × Int) : Box := ofQ (8 * q.2) (8 * q.1 - 21 * q.2)
def iwOk (q : Int × Int) : Bool := decide (0 < 8 * q.1 - 21 * q.2)

/-- The Gram sum of the tail coefficients. Each item is an inverse weight and a coefficient row. -/
def gramBox (n : Nat) (L : List (Box × List Box)) : List (List Box) :=
  sumOuter (L.map fun p => (vsmul p.1 p.2, p.2)) (zmat n n)

/-- The weighted square sum of the trial residual. -/
def prefixBox (L : List (Box × Box)) : Box :=
  dotBB (L.map fun p => gmul p.1 p.2) (L.map fun p => p.2) ⟨0, 0⟩

def vvBox (be bpi bpk pvi pvk bPP : Box) : Box :=
  gadd (gadd (gadd be (gmul pvk bpi)) (gmul pvi bpk)) (gmul (gmul pvi pvk) bPP)

def vmBox (bm pvi bmp : Box) : Box := gadd bm (gmul pvi bmp)

def ematBox (vv vm cc : Box) : Box := gadd (gsub vv (scale 2 vm)) cc

/-- `Σ ds * col + xfp * last`. -/
def xBox (ds col : List Box) (xfp last : Box) : Box :=
  gadd (dotBB ds col ⟨0, 0⟩) (gmul xfp last)

def residBox (xb pvi xbp bxm vm cc : Box) : Box :=
  gsub (gadd (gsub (gadd xb (gmul pvi xbp)) bxm) vm) cc

def e0Box (bxx bxm cc : Box) : Box := gadd (gadd bxx (scale 2 bxm)) cc

end CRALP.Rows
