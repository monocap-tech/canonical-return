/-! Integer boxes on the grid 10^-80 and the check of one pair of sine-sine entries.
Core Lean only, so the data modules that import this file stay free of mathlib. -/

namespace CRALP.Pilot

structure Box where
  lo : Int
  hi : Int
  deriving DecidableEq

def gS : Int := 100000000000000000000000000000000000000000000000000000000000000000000000000000000

def gneg (a : Box) : Box := ⟨-a.hi, -a.lo⟩
def gsub (a b : Box) : Box := ⟨a.lo - b.hi, a.hi - b.lo⟩
def fl (n d : Int) : Int := n / d
def ce (n d : Int) : Int := -((-n) / d)
def lo4 (a b c d : Int) : Int := min (min a b) (min c d)
def hi4 (a b c d : Int) : Int := max (max a b) (max c d)
def gmul (a b : Box) : Box :=
  ⟨fl (lo4 (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi)) gS,
   ce (hi4 (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi)) gS⟩
def gdiv (a b : Box) : Box :=
  ⟨lo4 (fl (a.lo*gS) b.lo) (fl (a.lo*gS) b.hi) (fl (a.hi*gS) b.lo) (fl (a.hi*gS) b.hi),
   hi4 (ce (a.lo*gS) b.lo) (ce (a.lo*gS) b.hi) (ce (a.hi*gS) b.lo) (ce (a.hi*gS) b.hi)⟩

/-- Box of `2/a = 20/11`. -/
def kbox : Box := ⟨fl (20*gS) 11, ce (20*gS) 11⟩

/-- Per-frequency data: `v_j`, `AI_j`, `th_j`. -/
structure Freq where
  v : Box
  a : Box
  t : Box

/-- The two stored entries of a pair. -/
structure Ent where
  r : Box
  c : Box

def den (vi vj : Box) : Box := gsub (gmul vj vj) (gmul vi vi)

def dd (vi vj xi xj : Box) : Box :=
  gdiv (gmul kbox (gsub (gmul vj xi) (gmul vi xj))) (den vi vj)

def orderedOk (f g : Freq) (e : Ent) : Bool :=
  decide (0 < (den f.v g.v).lo) && decide (0 < (den f.v g.v).hi)
    && decide (e.r = gneg (dd f.v g.v f.a g.a)) && decide (e.c = gneg (dd f.v g.v f.t g.t))

def pairOk (f g : Freq) (e : Ent) : Bool :=
  if f.v.lo < g.v.lo then orderedOk f g e
  else if g.v.lo < f.v.lo then orderedOk g f e else false

/-- One row `g` against the generators. The diagonal pair is not checked here. -/
def rowOk (g : Freq) : List Freq → List Ent → Bool
  | f :: fs, e :: es => (if f.v.lo = g.v.lo then true else pairOk f g e) && rowOk g fs es
  | [], [] => true
  | _, _ => false

def dotR : List Ent → List Int → Int
  | e :: es, q :: qs => e.r.lo * q + dotR es qs
  | _, _ => 0

def dotC : List Ent → List Int → Int
  | e :: es, q :: qs => e.c.lo * q + dotC es qs
  | _, _ => 0

end CRALP.Pilot
