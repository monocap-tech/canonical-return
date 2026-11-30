#!/usr/bin/env python3
"""Write FreqFarCore.lean: integer ranges for the far-tail constants, with the root literals.

  make_far_core.py OUT
"""
import sys
from pathlib import Path
sys.dont_write_bytecode = True
import far_replica as R

head = r'''import FreqPPCore

/-! Integer ranges, on the grid 10^-80, for the constants of the far-tail bound: the pole
constants of each sector, the prime-phase sines and kernel, and the scaled series norms.
Core Lean only. -/

namespace CRALP.Freq
open CRALP.Pilot

def absB (b : Box) : Box :=
  if decide (0 ≤ b.lo) then b
  else if decide (b.hi ≤ 0) then gneg b
  else ⟨0, max (-b.lo) b.hi⟩

def ecAt (e : Bool) (i : Nat) : Box := (ecL e).getD i ⟨0, 0⟩

/-! ## Pole constants of one sector -/

def d0B (e : Bool) : Box :=
  gadd (gadd (gsub (ibB e) (scale 2 (b0B e))) (gmul (b1B e) s1B)) (gmul (divN (b0B e) 4) s2B)

def dcB (e : Bool) : Box := gsub (d0B e) (widen (sumB (ecAt e) 44) 1)

def e2Term (e : Bool) (i : Nat) : Box :=
  gmul (absB (ecAt e i)) (ofQ ((4*(i:Int)+5)*(4*(i:Int)+5)) 4)

def e2B (e : Bool) : Box := widen (sumB (e2Term e) 44) 1000

/-- `log (J0 / (4 a))`, with `J0 = 2047` (even) or `2048` (odd). -/
def logJB (e : Bool) : Box :=
  if e then gsub (gsub (scale 9 (logL 2)) (logS 21)) (logS 4095)
  else gsub (scale 9 (logL 2)) (logS 21)

def gam2B (e : Bool) : Box :=
  gdiv (gadd (gadd (scale 4 (absB (b0B e))) (divN (absB (b0B e)) 2))
    (scale 2 (gadd (absB (b1B e)) (divN (absB (b0B e)) 4)))) rootAL

def gam3B (e : Bool) : Box :=
  gdiv (scale 2 (gadd (gadd (gadd (divN (absB (d0B e)) 4) (e2B e)) (absB (b1B e)))
    (divN (absB (b0B e)) 2))) rootAL

def pSum (g : Nat → Box) : Box :=
  gadd (g 2) (gadd (g 3) (gadd (g 4) (gadd (g 5) (gadd (g 7) (gadd (g 8) (g 9))))))

def pr2B (e : Bool) : Box :=
  gmul (gdiv (ofQ 2 1) rootAL) (pSum fun n => gmul (wL n) (absB (b1B e)))

def pr3B (e : Bool) : Box :=
  gmul (gdiv (ofQ 2 1) rootAL)
    (pSum fun n => gmul (wL n) (divN (gadd (absB (pnB e n)) (absB (b0B e))) 4))

def wbtB (e : Bool) : Box := pSum fun n => gmul (wL n) (pnB e n)

/-! ## The prime phases -/

def sinB (n : Nat) : Box := (trigB n (vB 1)).1
def cosB (n : Nat) : Box := (trigB n (vB 1)).2.1
def th2B (n : Nat) : Box := absB (scale 2 (gmul (sinB n) (cosB n)))
def difB (n m : Nat) : Box := absB (gsub (gmul (sinB n) (cosB m)) (gmul (cosB n) (sinB m)))
def addB (n m : Nat) : Box := absB (gadd (gmul (sinB n) (cosB m)) (gmul (cosB n) (sinB m)))

def primeL : List Nat := [2, 3, 4, 5, 7, 8, 9]

def farOk : Bool :=
  primeL.all fun n =>
    (trigB n (vB 1)).2.2 && decide (0 < (absB (sinB n)).lo) && decide (0 < (th2B n).lo)
    && primeL.all fun m =>
      n == m || (decide (0 < (difB n m).lo) && decide (0 < (addB n m).lo))

theorem far_chk : farOk = true := by decide +kernel

def jQ (e : Bool) : Int := if e then 2047 else 2048

def kernB (e : Bool) (n m : Nat) : Box :=
  if n == m then
    divN (gadd (ofQ 1 (2 * jQ e)) (gdiv (ofQ 1 (jQ e * jQ e)) (th2B n))) 2
  else
    divN (gadd (gdiv (ofQ 1 (jQ e * jQ e)) (difB n m))
      (gdiv (ofQ 1 (jQ e * jQ e)) (addB n m))) 2

/-! ## The series norms `Nf (2l+k)`, scaled by `1214^(2l)` -/

def nfP (l k : Nat) : Nat := 11^(2*(2*l+k)) * 1214^(4*l)
def nfQ (l k : Nat) : Nat := 15^(2*(2*l+k)) * (2 * (2*(2*l+k)-1) * 2047^(2*(2*l+k)-1))

def nfOk (p q : Nat) (b : Box) : Bool :=
  decide (0 < q) && decide (0 ≤ b.lo) && decide (0 ≤ b.hi)
    && decide (b.lo * b.lo * (q:Int) ≤ (p:Int) * gS * gS)
    && decide ((p:Int) * gS * gS ≤ b.hi * b.hi * (q:Int))

def nfAt (L : List Box) (l : Nat) : Box := L.getD l ⟨0, 0⟩

def nfCheck (k : Nat) (L : List Box) : Bool :=
  (List.range 33).all fun l => nfOk (nfP l k) (nfQ l k) (nfAt L l)
'''
B = lambda b: f"⟨{b[0]}, {b[1]}⟩"
tail = ""
for k in (2, 3):
    tail += f"\ndef nfL{k} : List Box :=\n  [" + ",\n   ".join(B(R.nfLit(l, k)) for l in range(33)) + "]\n"
tail += """
def nfL (k : Nat) : List Box := if k = 2 then nfL2 else nfL3

theorem nf2_chk : nfCheck 2 nfL2 = true := by decide +kernel
theorem nf3_chk : nfCheck 3 nfL3 = true := by decide +kernel

end CRALP.Freq
"""
(Path(sys.argv[1]) / "FreqFarCore.lean").write_text(head + tail)
