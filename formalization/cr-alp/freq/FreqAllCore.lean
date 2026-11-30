import FreqPoleCore

/-! All integer ranges of one frequency in one pass: the same operations as `freqCalc`,
`diagCalc` and `poleCalc`, with each shared quantity computed once and every intermediate
result forced. Core Lean only. -/

namespace CRALP.Freq
open CRALP.Pilot

/-- The shift sums of `imPsi` and `psiRe` on common denominators. -/
def shAll (y y2 : Box) : Nat → Box × Box × Box
  | 0 => (⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩)
  | m+1 =>
    match shAll y y2 m with
    | (a, b, c) =>
      forceB a fun a => forceB b fun b => forceB c fun c =>
      forceB (gadd (ofQ ((4*(m:Int)+1)*(4*(m:Int)+1)) 16) y2) fun d =>
      forceB (gdiv (ofQ (4*(m:Int)+1) 4) d) fun t =>
      forceB (gdiv y d) fun s => (gadd a s, gadd b t, gadd c (gsub (gmul t t) (gmul s s)))

/-- `esL` and `e2sL` in one loop. -/
def esAll (v2 : Box) : Nat → Nat → Box → Box → Box → Box × Box
  | 0, _, _, a, b => (a, b)
  | n+1, m, num, a, b =>
    forceB (gadd (ofQ ((4*(m:Int)+1)*(4*(m:Int)+1)) 4) v2) fun d =>
    forceB (gdiv num d) fun t =>
    forceB (gadd a t) fun a' =>
    forceB (gadd b (gdiv t d)) fun b' =>
    forceB (gmul num e4L) fun num' => esAll v2 n (m+1) num' a' b'

def forceT {α : Type} (t : Box × Box × Bool) (k : Box → Box → Bool → α) : α :=
  match t with
  | (s, c, o) => forceB s fun s => forceB c fun c => k s c o

def sum7 (a b c d e f g : Box) : Box :=
  gadd a (gadd b (gadd c (gadd d (gadd e (gadd f g)))))

def pdT (n : Nat) (v s c : Box) : Box :=
  gmul (wL n) (gadd (gmul (gsub (ofQ 11 5) (logL n)) c) (gdiv s v))

def ppT (e : Bool) (n : Nat) (v s c : Box) : Box :=
  gmul (wL n) (gsub (gmul v (gadd (pnB e n) (gmul (b0B e) c))) (gmul (b1B e) s))

/-- The three prime sums `th`, `pd`, `pp` from one set of sines and cosines. -/
def primeAll {α : Type} (e : Bool) (v : Box) (k : Box → Box → Box → Bool → α) : α :=
  forceT (trigB 2 v) fun s2 c2 o2 =>
  forceT (trigB 3 v) fun s3 c3 o3 =>
  forceT (trigB 4 v) fun s4 c4 o4 =>
  forceT (trigB 5 v) fun s5 c5 o5 =>
  forceT (trigB 7 v) fun s7 c7 o7 =>
  forceT (trigB 8 v) fun s8 c8 o8 =>
  forceT (trigB 9 v) fun s9 c9 o9 =>
  forceB (sum7 (gmul (wL 2) s2) (gmul (wL 3) s3) (gmul (wL 4) s4) (gmul (wL 5) s5)
    (gmul (wL 7) s7) (gmul (wL 8) s8) (gmul (wL 9) s9)) fun th =>
  forceB (gmul (ofQ 10 11) (sum7 (pdT 2 v s2 c2) (pdT 3 v s3 c3) (pdT 4 v s4 c4)
    (pdT 5 v s5 c5) (pdT 7 v s7 c7) (pdT 8 v s8 c8) (pdT 9 v s9 c9))) fun pd =>
  forceB (sum7 (ppT e 2 v s2 c2) (ppT e 3 v s3 c3) (ppT e 4 v s4 c4) (ppT e 5 v s5 c5)
    (ppT e 7 v s7 c7) (ppT e 8 v s8 c8) (ppT e 9 v s9 c9)) fun pp =>
  k th pd pp (o2 && o3 && o4 && o5 && o7 && o8 && o9)

/-- `Im psi`, `Re psi`, `Re psi'` at `1/4 + iy`, and the two range checks. -/
def psiAll {α : Type} (y : Box) (k : Box → Box → Box → Bool → Bool → α) : α :=
  forceB (gmul y y) fun y2 =>
  forceB (gadd (ofQ (513*513) 16) y2) fun N =>
  forceB (gdiv (ofQ 513 4) N) fun ur =>
  forceB (gneg (gdiv y N)) fun ui =>
  match cmul ⟨ur, ui⟩ ⟨ur, ui⟩ with
  | ⟨qr, qi⟩ =>
    forceB qr fun qr => forceB qi fun qi =>
    match argB y with
    | (arg, oa) =>
      forceB arg fun arg =>
      match horner ⟨qr, qi⟩ 24 0 with
      | ⟨r0, i0⟩ =>
        forceB r0 fun r0 => forceB i0 fun i0 =>
        match hornerG bernB ⟨qr, qi⟩ 24 0 with
        | ⟨r1, i1⟩ =>
          forceB r1 fun r1 => forceB i1 fun i1 =>
          match lnB N with
          | (ln, ol) =>
            forceB ln fun ln =>
            match shAll y y2 128 with
            | (a, b, c) =>
              forceB a fun a => forceB b fun b => forceB c fun c =>
              forceB (gadd (widen (gsub (gsub arg (divN ui 2)) i0) 1000) a) fun im =>
              forceB (gsub (widen (gsub (gsub (divN ln 2) (divN ur 2)) r0) 1000) b) fun re0 =>
              forceB (gadd (widen (gadd (gadd ur (divN qr 2))
                (gsub (gmul ur r1) (gmul ui i1))) 1000) c) fun re1 =>
              k im re0 re1 oa ol

def bdE (e : Bool) (v v2 im re0 re1 pd es : Box) : Box :=
  forceB (scale 2 (cm2B e v2)) fun c =>
  forceB (gmul v2 es) fun es =>
  forceB (gadd (gsub (gdiv im (scale 4 v)) (divN re1 8)) (if e then es else gneg es)) fun inner =>
  gadd (gsub (if e then c else gneg c) pd) (gsub (gsub re0 logPiL) (gmul kbox inner))

/-- All ranges of frequency `j`: `v`, `AI`, `th`, the diagonal pair and the pole-sine pair. -/
def allK {α : Type} (e : Bool) (j : Nat)
    (k : Box → Box → Box → Box → Box → Box → Box → Bool → α) : α :=
  forceB (vB j) fun v =>
  forceB (divN v 2) fun y =>
  forceB (gmul v v) fun v2 =>
  psiAll y fun im re0 re1 oa ol =>
  primeAll e v fun th pd pp ot =>
  match esAll v2 44 0 e1L ⟨0, 0⟩ ⟨0, 0⟩ with
  | (e1s, e2s) =>
    forceB (widen e1s 1) fun es =>
    forceB (widen e2s 1) fun es2 =>
    forceB (gmul v es) fun ve =>
    forceB (gadd (gadd (divN im 2) (if e then ve else gneg ve)) th) fun a =>
    forceB (bdE e v v2 im re0 re1 pd es2) fun bd =>
    forceB (ofQ (dcapQ j).1 (dcapQ j).2) fun dc =>
    forceB (gsub dc pd) fun cd =>
    forceB (gadd v2 (ofQ 1 4)) fun q =>
    forceB (gmul rootAL q) fun d =>
    forceB (gdiv (scale 2 (gmul v (b0B e))) d) fun cm =>
    forceB (gdiv (scale 2 pp) d) fun pmp =>
    forceB (gsub re0 psiQL) fun lam =>
    forceB (espB e v v2 q im lam) fun esp =>
    forceB (bmpB e v cm pmp lam esp) fun bp =>
    forceB (gsub (gmul dc cm) pmp) fun cp =>
    k v a th bd cd bp cp (oa && ol && ot && divOk v v2 q)

def allCheck (e : Bool) (j : Nat) (v a t bd cd bp cp : Box) : Bool :=
  allK e j fun v' a' t' bd' cd' bp' cp' ok =>
    ok && sameB v' v && sameB a' a && sameB t' t && sameB bd' bd && sameB cd' cd
      && sameB bp' bp && sameB cp' cp

end CRALP.Freq
