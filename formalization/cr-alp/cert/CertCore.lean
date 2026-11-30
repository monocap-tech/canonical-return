import FreqCore

/-! A positive-semidefiniteness certificate checked on integers. `Pm` and `Tm` are the middle and
the radius of a symmetric integer enclosure and `Lm` is a factor: `K * Pm - Lm Lm^T` must be
diagonally dominant by more than `K * Tm`. Core Lean only. -/

namespace CRALP.Cert
open CRALP.Pilot CRALP.Freq

def dot : List Int → List Int → Int → Int
  | x :: xs, y :: ys, acc => force (acc + x * y) fun s => dot xs ys s
  | _, _, acc => acc

def absI (s : Int) : Int := if s < 0 then -s else s

/-- `acc + Σ_k (|K p_k - Li · l_k| + K t_k)`. -/
def total (K : Int) (Li : List Int) : List Int → List Int → List (List Int) → Int → Int
  | p :: ps, t :: ts, l :: ls, acc =>
    force (K * p - dot Li l 0) fun s =>
    force (acc + (absI s + K * t)) fun a => total K Li ps ts ls a
  | _, _, _, acc => acc

def rowOk (K : Int) (Pm Tm Lm : List (List Int)) (i : Nat) : Bool :=
  force (K * (Pm.getD i []).getD i 0 - dot (Lm.getD i []) (Lm.getD i []) 0) fun d =>
    decide (0 ≤ d) && decide (total K (Lm.getD i []) (Pm.getD i []) (Tm.getD i []) Lm 0 ≤ 2 * d)

def shape (n : Nat) (X : List (List Int)) : Bool :=
  decide (X.length = n) && X.all (fun r => decide (r.length = n))

def symOk (n : Nat) (X : List (List Int)) : Bool :=
  (List.range n).all fun i => (List.range n).all fun k =>
    decide ((X.getD i []).getD k 0 = (X.getD k []).getD i 0)

def certOk (K : Int) (n : Nat) (Pm Tm Lm : List (List Int)) : Bool :=
  decide (0 < K) && shape n Pm && shape n Tm && shape n Lm && symOk n Pm && symOk n Tm
    && (List.range n).all (rowOk K Pm Tm Lm)

end CRALP.Cert
