import SumCore
import FreqFarCore

/-! The far-tail bound on boxes: moments of the weight vectors, the pole entry of a column, and the
two sums over the basis. Square roots are supplied as data and checked. Core Lean only. -/

namespace CRALP.Rows
open CRALP.Pilot CRALP.Freq

/-- The data of one mode. -/
structure ModeD where
  ag : Box
  th : Box
  v : Box
  cwf : Box
  pw : List Box

def powL (s : Box) : Nat → Box → List Box
  | 0, _ => []
  | n+1, p => p :: forceB (gmul p s) fun q => powL s n q

def modeD (f : Freq) : ModeD :=
  let v2 := gmul f.v f.v
  ⟨gsub f.a f.t, f.t, f.v, gadd v2 (ofQ 1 4), powL (gmul v2 (ofQ 1 (1214 * 1214))) 33 (ofQ 1 1)⟩

/-- What a column needs from one mode. -/
structure FItem where
  w0 : Box
  w1 : Box
  w2 : Box
  lw : Box
  pw : List Box

def fitem (m : ModeD) (x y : Box) : FItem :=
  let lw := gadd (gmul x m.ag) (gmul (gadd x y) m.th)
  ⟨gmul lw m.cwf, gmul x m.v, gmul (gadd x y) m.v, lw, m.pw⟩

def prep {α : Type} : List (ModeD × Box × Box) → (List FItem → α) → α
  | [], k => k []
  | (m, x, y) :: L, k =>
    let it := fitem m x y
    forceB it.w0 fun w0 => forceB it.w1 fun w1 => forceB it.w2 fun w2 => forceB it.lw fun lw =>
      prep L fun r => k (⟨w0, w1, w2, lw, it.pw⟩ :: r)

def sumF : List Box → Box → Box
  | [], a => a
  | b :: L, a => forceB (gadd a b) fun a' => sumF L a'

def irB : Box := ofQ (2049 * 2049) (2049 * 2049 - 850 * 850)

/-- `(2 / a) * fac` for the three weight vectors. -/
def facB : Nat → Box
  | 0 => ofQ 20 11
  | 1 => ofQ 16 11
  | _ => ofQ 80 11

/-- The 33 charges of one weight vector, scaled by `1214 ^ (-2 l)`. -/
def qcB (f : Box) (ws : List Box) (pws : List (List Box)) : List Box :=
  ((sumScaled (ws.zip pws) (zeros 33)).take 32).map (fun b => gmul f (absB b))
    ++ [gmul f (gmul (dotBB (ws.map absB) (pws.map fun p => p.getD 32 ⟨0, 0⟩) ⟨0, 0⟩) irB)]

def kbB : Box := ofQ (21 * 125000000 + 8 * 227867307) (8 * 125000000)

def h0B (e : Bool) (lws : List Box) (yp m : Box) : Box :=
  gadd (gneg (gmul (ofQ 20 11) (sumF lws ⟨0, 0⟩)))
    (gmul (gsub (gmul yp kbB) m) (gdiv (scale 2 (b0B e)) rootAL))

/-- The charges and `H0` of one column. -/
def farCol (e : Bool) (L : List (ModeD × Box × Box)) (yp m : Box) :
    (List Box × List Box × List Box) × Box :=
  prep L fun items =>
    let pws := items.map FItem.pw
    ((qcB (facB 0) (items.map FItem.w0) pws, qcB (facB 1) (items.map FItem.w1) pws,
        qcB (facB 2) (items.map FItem.w2) pws), h0B e (items.map FItem.lw) yp m)

/-! ## The pole entry -/

def aB (e : Bool) (xp yp h0 : Box) : Box :=
  let tp := gadd xp yp
  let bb := gdiv (gmul xp (b0B e)) rootAL
  gsub (gsub (gadd h0 (gmul bb (gadd g0B (logJB e))))
      (gdiv (gmul (scale 2 xp) (dcB e)) rootAL))
    (gmul (gdiv (scale 2 tp) rootAL) (wbtB e))

def bB (e : Bool) (xp : Box) : Box := gdiv (gmul xp (b0B e)) rootAL

def cB (e : Bool) (xp yp : Box) (n : Nat) : Box :=
  gneg (gmul (gmul (gdiv (scale 2 (gadd xp yp)) rootAL) (b0B e)) (wL n))

def qleadB (e : Bool) (A B : Box) (C : Nat → Box) : Box :=
  let ss := gadd (absB A) (absB B)
  let t1 := gmul (gadd (gadd (gmul A A) (scale 2 (gmul A B))) (scale 2 (gmul B B)))
    (ofQ 1 (2 * jQ e))
  let t2 := gmul (gmul ss ss) (ofQ 1 (jQ e * jQ e))
  let t3 := pSum fun n => gmul (gdiv (scale 2 (gmul (absB (C n)) ss)) (absB (sinB n)))
    (ofQ 1 (jQ e * jQ e))
  let t4 := pSum fun n => pSum fun m => gmul (gmul (absB (C n)) (absB (C m))) (kernB e n m)
  gadd (gadd (gadd t1 t2) t3) t4

/-- The quantity under the square root in the pole entry. -/
def qpB (e : Bool) (xp yp h0 : Box) : Box :=
  qleadB e (aB e xp yp h0) (bB e xp) (cB e xp yp)

/-- The pole entry, given a checked square root of `qpB`. -/
def pnB' (e : Bool) (xp yp h0 root : Box) : Box :=
  let tp := gadd xp yp
  let p2 := gadd (gmul (absB xp) (gam2B e)) (gmul (absB tp) (pr2B e))
  let p3 := gadd (gadd (gmul (absB xp) (gam3B e)) (gmul (absB tp) (pr3B e)))
    (gmul (absB h0) (ofQ 1 4))
  gadd (gadd (gdiv root (vB 1)) (gmul p2 (nfAt (nfL 2) 0))) (gmul p3 (nfAt (nfL 3) 0))

/-- `s` encloses the square root of any number enclosed by `q`. -/
def sqOk (s q : Box) : Bool :=
  decide (0 ≤ s.lo) && decide (0 ≤ s.hi) && decide (s.lo * s.lo ≤ max q.lo 0 * gS)
    && decide (q.hi * gS ≤ s.hi * s.hi)

def sqAll : List Box → List Box → Bool
  | [], [] => true
  | s :: ss, q :: qs => sqOk s q && sqAll ss qs
  | _, _ => false

/-! ## The two sums over the basis -/

/-- Adds the squares of the columns. -/
def sqAcc : List (List Box) → List Box → List Box
  | [], a => a
  | q :: L, a => zipF (fun s b => gadd s (gmul b b)) a q fun a' => sqAcc L a'

/-- One third of `Sbar`: roots of the accumulated squares against the series norms. -/
def sbarPart (k : Nat) (roots : List Box) : Box := dotBB roots (nfL k) ⟨0, 0⟩

def tauB (kappa s0 s1 s2 pbar : Box) : Box :=
  let t := gadd (gadd (gadd s0 s1) s2) pbar
  gmul kappa (gmul t t)

/-- `tT` from the charges of the trial and its pole entry. -/
def ttB (q0 q1 q2 : List Box) (pn : Box) : Box :=
  let t := gadd (gadd (gadd (sbarPart 3 q0) (sbarPart 2 q1)) (sbarPart 2 q2)) pn
  gmul t t

end CRALP.Rows
