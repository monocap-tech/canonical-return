import FreqAllCore

/-! One row of response entries computed in place and contracted against the columns, with every
quantity forced. Only lower endpoints are summed; each entry range is checked to be no wider than
`w`, which bounds the error of the whole sum. Core Lean only. -/

namespace CRALP.Block
open CRALP.Pilot CRALP.Freq

/-- The two entry ranges of the pair `(f, g)` with `f.v < g.v`, and the denominator check. -/
def ordered (w : Int) (f g : Freq) : Int × Int × Bool :=
  forceB (den f.v g.v) fun d =>
  forceB (gneg (gdiv (gmul kbox (gsub (gmul g.v f.a) (gmul f.v g.a))) d)) fun r =>
  forceB (gneg (gdiv (gmul kbox (gsub (gmul g.v f.t) (gmul f.v g.t))) d)) fun c =>
  (r.lo, c.lo, decide (0 < d.lo) && decide (0 < d.hi)
    && decide (r.hi - r.lo ≤ w) && decide (c.hi - c.lo ≤ w))

def entry (w : Int) (f g : Freq) : Int × Int × Bool :=
  if f.v.lo < g.v.lo then ordered w f g
  else if g.v.lo < f.v.lo then ordered w g f
  else (0, 0, false)

/-- `acc + x * q`, column by column, forced. -/
def axpy {α : Type} (x : Int) : List Int → List Int → (List Int → α) → α
  | q :: qs, a :: acc, k => force (a + x * q) fun s => axpy x qs acc fun r => k (s :: r)
  | _, _, k => k []

/-- Contract the row of frequency `g` against the generators `L`, each with its column values. -/
def contract (w : Int) (g : Freq) : List (Freq × List Int) → List Int → List Int →
    Bool → List Int × List Int × Bool
  | [], rs, cs, ok => (rs, cs, ok)
  | (f, q) :: L, rs, cs, ok =>
    match entry w f g with
    | (r, c, o) =>
      force r fun r => force c fun c =>
      axpy r q rs fun rs' => axpy c q cs fun cs' => contract w g L rs' cs' (ok && o)

def sameRow (x : List Int × List Int × Bool) (rs cs : List Int) : Bool :=
  x.2.2 && decide (x.1 = rs) && decide (x.2.1 = cs)

end CRALP.Block
