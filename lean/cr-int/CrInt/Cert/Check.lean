/-!
# Executable terminal certificate checker (core Lean only)

A `Cert` carries an exact rational terminal matrix `L`, the integer comparison
matrix `A`, the scale `S`, the integer `lS = lower * S`, and an exact
`LDLᵀ` factorisation `R, D` of `B = A - lS • I`.  The Boolean function `check`
tests, by exact integer and rational arithmetic:

* `S > 0` and `lS > 0`;
* for every entry, `A i j + n δ i j ≤ L i j * S < A i j + n δ i j + 1`
  (the floor relation of the R4.29 / R4.33b terminal comparison);
* for every entry, `A i j - lS δ i j = ∑ k, D k * R k i * R k j`;
* every pivot `D k` is strictly positive and `R` is unit upper triangular.

Nothing here imports Mathlib, so kernel evaluation stays on core `Int`/`Rat`.
Soundness (that `check c = true` makes `L` positive definite with margin
`lS / S`) is proved in `CrInt.Cert.Sound`.
-/

namespace CrInt.Cert

/-- Rational from a (numerator, denominator) pair. -/
def toRat (p : Int × Nat) : Rat := mkRat p.1 p.2

/-- Entry lookup with defaults. -/
def getP (M : List (List (Int × Nat))) (i j : Nat) : Int × Nat := (M.getD i []).getD j (0, 1)
def getI (M : List (List Int)) (i j : Nat) : Int := (M.getD i []).getD j 0
def getQ (M : List (List (Int × Nat))) (i j : Nat) : Rat := toRat (getP M i j)
def getV (v : List (Int × Nat)) (k : Nat) : Rat := toRat (v.getD k (0, 1))

/-- `sumTo m f = f 0 + ⋯ + f (m-1)`. -/
def sumTo : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | k + 1, f => sumTo k f + f k

/-- `allBelow n p` holds when `p i` holds for every `i < n`. -/
def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, p => allBelow k p && p k

/-- `c` on the diagonal, `0` off it. -/
def diagShift (i j : Nat) (c : Int) : Int := if i = j then c else 0

/-- Exported terminal certificate. -/
structure Cert where
  n : Nat
  S : Nat
  lS : Int
  L : List (List (Int × Nat))
  A : List (List Int)
  R : List (List (Int × Nat))
  D : List (Int × Nat)

/-- Floor relation `A i j + n δ ≤ L i j * S < A i j + n δ + 1`, cleared of denominators. -/
def floorOk (c : Cert) (i j : Nat) : Bool :=
  decide (0 < (getP c.L i j).2) &&
  decide ((getI c.A i j + diagShift i j c.n) * ((getP c.L i j).2 : Int) ≤
    (getP c.L i j).1 * (c.S : Int)) &&
  decide ((getP c.L i j).1 * (c.S : Int) <
    (getI c.A i j + diagShift i j c.n + 1) * ((getP c.L i j).2 : Int))

/-- Exact `LDLᵀ` entry identity for `B = A - lS • I`. -/
def ldlOk (c : Cert) (i j : Nat) : Bool :=
  decide (((getI c.A i j - diagShift i j c.lS : Int) : Rat) =
    sumTo c.n (fun k => getV c.D k * getQ c.R k i * getQ c.R k j))

/-- Pivot `k` is positive and row `k` of `R` is `0, …, 0, 1, *`. -/
def pivotOk (c : Cert) (k : Nat) : Bool :=
  decide (0 < getV c.D k) && decide (getQ c.R k k = 1) &&
  allBelow k (fun i => decide (getQ c.R k i = 0))

/-- The full certificate test. -/
def check (c : Cert) : Bool :=
  decide (0 < c.S) && decide (0 < c.lS) &&
  allBelow c.n (fun i => allBelow c.n (fun j => floorOk c i j && ldlOk c i j)) &&
  allBelow c.n (pivotOk c)

end CrInt.Cert
