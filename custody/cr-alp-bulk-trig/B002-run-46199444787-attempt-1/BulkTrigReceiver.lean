import SignedGridSeries
import ConstPi

/-! Generic per-pair receivers for the bulk trigonometric table.
The argument is the same chain as the accepted signed pilots, stated once. -/
namespace CRALP.BulkTrig
open Finset
open scoped BigOperators
open CRALP.GridTrace CRALP.SignedGridSeries CRALP.DirectedEvaluation CRALP.DirectedInterval
set_option maxRecDepth 200000

def piBox : Grid := ⟨CRALP.ConstPi.L,CRALP.ConstPi.U⟩
def collar : Grid := ⟨22000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 22000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def nu0 : Grid := ⟨14279966607226332902102924469452285837259860906250481004431566328671892755846404539218340115191441218100673120514919575668608384588866282871478906400584005079319473194099720550479816566467949795138099838312777162117879300583980219244485378023960008677934766213288456130047519666582788152760273859733062384486393665070855340370549640740131172, 14279966607226332902102924469452285837259860906250481004431566328671892755846404539218340115191441218100673120514919575668608384588866282871478906400584005079319473194099720550479816566467949795138099838312777162117879300583980219244485378023960008677934766213288456130047519666582788152760273859733062384486393665070855340370549640740134799⟩

theorem collarSound : Encl collar (11/5) := by
  have h := pointSound 11
  have g := pointSound 5
  have hh := divSound h g (show divOK (point 11) (point 5) collar by decide)
  simpa only [Int.cast_ofNat] using hh

theorem nu0Sound : Encl nu0 (Real.pi/(11/5)) :=
  divSound (show Encl piBox Real.pi from CRALP.ConstPi.actual) collarSound (by decide)

theorem reducedSound (j p : ℤ) (nu arg periodic reduced : Grid) {logBox : Grid} {L : ℝ}
    (hlog : Encl logBox L)
    (h1 : mulOK (point j) nu0 nu) (h2 : mulOK nu logBox arg)
    (h3 : mulOK (point (2*p)) piBox periodic) (h4 : reduced = minus arg periodic) :
    Encl reduced ((j:ℝ)*(Real.pi/(11/5))*L - (p:ℝ)*(2*Real.pi)) := by
  have hnu := mulSound (pointSound j) nu0Sound h1
  have harg := mulSound hnu hlog h2
  have hper := mulSound (pointSound (2*p)) (show Encl piBox Real.pi from CRALP.ConstPi.actual) h3
  have he : ((2*p : ℤ):ℝ)*Real.pi = (p:ℝ)*(2*Real.pi) := by
    push_cast
    ring
  rw [he] at hper
  rw [h4]
  exact minusSound harg hper

theorem squareBox {y : ℝ} (reduced q : Grid) (hr : Encl reduced y)
    (hq : mulOK reduced reduced (negative q)) : Encl q (-(y^2)) := by
  have h := mulSound hr hr hq
  have he : negative (negative q) = q := by
    cases q
    simp [negative]
  simpa only [he,pow_two] using negativeSound h

theorem smallBox {y : ℝ} (reduced : Grid) (hr : Encl reduced y)
    (hg : absGuard reduced 4 1) : |y| ≤ 4 := by
  have h := absSound hr hg
  simpa using h

theorem pairSin (p : ℤ) (reduced q out : Grid) (t mid : ℕ → Grid) {x : ℝ}
    (hr : Encl reduced (x - (p:ℝ)*(2*Real.pi)))
    (hq : mulOK reduced reduced (negative q)) (hg : absGuard reduced 4 1)
    (h0 : t 0 = reduced) (hs : ∀ i : Fin 399, trigStep 1 q t mid i)
    (hl : out.lo=(∑ i ∈ range 400, (t i).lo)-1)
    (hu : out.hi=(∑ i ∈ range 400, (t i).hi)+1) :
    Encl out (Real.sin x) :=
  sinPeriodAttach p (sinTrace q t mid out (smallBox reduced hr hg)
    (by rw [h0]; exact hr) (squareBox reduced q hr hq) hs hl hu)

theorem pairCos (p : ℤ) (reduced q out : Grid) (t mid : ℕ → Grid) {x : ℝ}
    (hr : Encl reduced (x - (p:ℝ)*(2*Real.pi)))
    (hq : mulOK reduced reduced (negative q)) (hg : absGuard reduced 4 1)
    (h0 : t 0 = point 1) (hs : ∀ i : Fin 399, trigStep 0 q t mid i)
    (hl : out.lo=(∑ i ∈ range 400, (t i).lo)-1)
    (hu : out.hi=(∑ i ∈ range 400, (t i).hi)+1) :
    Encl out (Real.cos x) :=
  cosPeriodAttach p (cosTrace q t mid out (smallBox reduced hr hg)
    (by rw [h0]; simpa only [Int.cast_one] using pointSound 1) (squareBox reduced q hr hq) hs hl hu)

end CRALP.BulkTrig
#print axioms CRALP.BulkTrig.collarSound
#print axioms CRALP.BulkTrig.nu0Sound
#print axioms CRALP.BulkTrig.reducedSound
#print axioms CRALP.BulkTrig.squareBox
#print axioms CRALP.BulkTrig.smallBox
#print axioms CRALP.BulkTrig.pairSin
#print axioms CRALP.BulkTrig.pairCos
