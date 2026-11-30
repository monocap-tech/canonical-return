import PilotCore

/-! The three digamma shift sums on natural numbers: the endpoint formulas of the positive case
of `gdiv` and `gmul`, in a loop that forces every value. Core Lean only. -/

namespace CRALP.Freq
open CRALP.Pilot

def nforce {α : Type} (a : Nat) (k : Nat → α) : α :=
  match a with
  | 0 => k 0
  | m+1 => k (m+1)

def gN : Nat := 10^80

def shN (yl yh y2l y2h : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Box × Box × Box
  | 0, _, al, ah, bl, bh, pl, ph, ml, mh =>
    (⟨al, ah⟩, ⟨bl, bh⟩, ⟨(pl:Int) - (mh:Int), (ph:Int) - (ml:Int)⟩)
  | n+1, m, al, ah, bl, bh, pl, ph, ml, mh =>
    nforce (4*m+1) fun k =>
    nforce (k*k*gN) fun kk =>
    nforce (kk/16 + y2l) fun dl =>
    nforce ((kk+15)/16 + y2h) fun dh =>
    nforce (k*gN) fun kg =>
    nforce (kg/4 * gN / dh) fun tl =>
    nforce (((kg+3)/4 * gN + (dl-1)) / dl) fun th =>
    nforce (yl * gN / dh) fun sl =>
    nforce ((yh * gN + (dl-1)) / dl) fun sh =>
    nforce (al + sl) fun al' => nforce (ah + sh) fun ah' =>
    nforce (bl + tl) fun bl' => nforce (bh + th) fun bh' =>
    nforce (pl + tl*tl/gN) fun pl' => nforce (ph + (th*th + (gN-1))/gN) fun ph' =>
    nforce (ml + sl*sl/gN) fun ml' => nforce (mh + (sh*sh + (gN-1))/gN) fun mh' =>
    shN yl yh y2l y2h n (m+1) al' ah' bl' bh' pl' ph' ml' mh'

/-- Same three boxes as `shAll y y2 128` when `0 ≤ y.lo`. -/
def shNat (y y2 : Box) : Box × Box × Box :=
  shN y.lo.toNat y.hi.toNat y2.lo.toNat y2.hi.toNat 128 0 0 0 0 0 0 0 0 0

end CRALP.Freq
