import FreqPoleCore

/-! Integer ranges, on the grid 10^-80, for the two pole-pole entries `bE e none none` and
`cE e none none`. Core Lean only. -/

namespace CRALP.Freq
open CRALP.Pilot

def sumB (g : Nat → Box) : Nat → Box
  | 0 => ⟨0, 0⟩
  | n+1 => forceB (sumB g n) fun a => forceB (g n) fun t => gadd a t

/-- `21/8 + dc`. -/
def kB : Box := ofQ (21*125000000 + 8*227867307) (8*125000000)

/-! ## The prime part -/

def ppTerm (e : Bool) (n : Nat) : Box :=
  forceB (rootN n) fun r =>
  forceB (gsub (gdiv expAL r) (gmul r e1L)) fun x =>
  forceB (gmul (gsub (ofQ 11 5) (logL n)) (divN (gadd r (gdiv one r)) 2)) fun y =>
  gmul (wL n) (if e then gadd x y else gsub x y)

def ppP (e : Bool) : Box :=
  gadd (ppTerm e 2) (gadd (ppTerm e 3) (gadd (ppTerm e 4) (gadd (ppTerm e 5)
    (gadd (ppTerm e 7) (gadd (ppTerm e 8) (ppTerm e 9))))))

/-! ## The constants -/

def khT1 : Box :=
  gmul (gmul (divN expNegHalfL 2) (divN expNegHalfL 2))
    (gsub (gsub (gmul expAL expAL) one) (ofQ 11 5))
def khT2 : Box :=
  gmul (gmul (divN expNegHalfL 2) (divN expHalfL 2))
    (gadd (gsub (gadd (ofQ 121 50) (ofQ 11 5)) one) (gmul e1L e1L))
def khT3 : Box :=
  gmul (gmul (divN expHalfL 2) (divN expHalfL 2))
    (gsub one (gmul (ofQ 16 5) (gmul e1L e1L)))
def khB (e : Bool) : Box := scale 2 (gadd (gadd khT1 (if e then khT2 else gneg khT2)) khT3)

def s4B : Box :=
  gsub (gsub (divN (gmul piL piL) 6) one) (scale 2 (gsub one (logL 2)))

def gppC (e : Bool) (n : Nat) : Box :=
  forceB (powB e4L n (gmul (gmul (gmul e1L e1L) (gmul e1L e1L)) e1L)) fun ex =>
  forceB (gsub (gmul (ofQ (4*(n:Int)+5) 2) (b0B e)) (b1B e)) fun num =>
  forceB (ofQ ((4*(n:Int)+5)*(4*(n:Int)+5) - 1) 4) fun den =>
  gdiv (gdiv (gmul (gmul ex num) num) den) den

def gppS (e : Bool) : Box := widen (sumB (gppC e) 44) 1

def jtailB (e : Bool) : Box :=
  gsub (gadd (gadd (gneg (gmul (divN (bmB e) 2) s2B))
      (scale 2 (gmul (gmul (b0B e) (b0B e)) s1B)))
      (scale 2 (gmul (gsub (divN (gmul (b0B e) (b0B e)) 4) (gmul (b1B e) (b1B e))) s4B)))
    (if e then scale 2 (gppS e) else gneg (scale 2 (gppS e)))

/-! ## The two entries -/

def bppB (e : Bool) : Box :=
  gadd (gsub (if e then scale 2 (gmul (bmB e) (bmB e))
        else gneg (scale 2 (gmul (bmB e) (bmB e)))) (ppP e))
    (gadd (gadd (gmul g0B (bmB e)) (gsub (scale 4 (bmB e)) (khB e))) (jtailB e))

def jOf (e : Bool) (m : Nat) : Nat := if e then 2*m+1 else 2*m+2

def cmTerm (e : Bool) (j : Nat) : Box :=
  forceB (vB j) fun v =>
  forceB (gmul v v) fun v2 =>
  gmul (gsub (ofQ (dcapQ j).1 (dcapQ j).2) kB) (cm2B e v2)

/-- The 1024 frequencies of the sector, in 32 blocks of 32. -/
def cmSum (e : Bool) : Box :=
  sumB (fun k => sumB (fun i => cmTerm e (jOf e (32*k+i))) 32) 32

def cppB (e : Bool) : Box := gsub (gadd (gmul kB (bmB e)) (cmSum e)) (ppP e)

end CRALP.Freq
