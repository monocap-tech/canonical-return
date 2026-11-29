import BulkTrigReceiver

/-! Generic receiver for the original 046 shifted arctangent, one statement for every j. -/
namespace CRALP.BulkAtan
open Finset
open scoped BigOperators
open CRALP.GridTrace CRALP.SignedGridSeries CRALP.DirectedEvaluation CRALP.DirectedInterval
set_option maxRecDepth 200000

def shift : Grid := ⟨5122500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 5122500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩

theorem shiftSound : Encl shift (2049/4) := by
  have h := divSound (pointSound 2049) (pointSound 4) (show divOK (point 2049) (point 4) shift by decide)
  simpa only [Int.cast_ofNat] using h

theorem argSound (j : ℤ) (nu half w : Grid)
    (h1 : mulOK (point j) CRALP.BulkTrig.nu0 nu) (h2 : divOK nu (point 2) half)
    (h3 : divOK half shift w) :
    Encl w (((j:ℝ)*(Real.pi/(11/5))/2)/(2049/4)) := by
  have hnu := mulSound (pointSound j) CRALP.BulkTrig.nu0Sound h1
  have hhalf := divSound hnu (pointSound 2) h2
  have h := divSound hhalf shiftSound h3
  simpa only [Int.cast_ofNat] using h

theorem atanPair (j : ℤ) (nu half w v out : Grid) (t term : ℕ → Grid)
    (h1 : mulOK (point j) CRALP.BulkTrig.nu0 nu) (h2 : divOK nu (point 2) half)
    (h3 : divOK half shift w)
    (hv : mulOK w w (negative v)) (hg : absGuard w 1 3)
    (h0 : t 0 = w) (hs : ∀ i : Fin 400, logStep v t term i)
    (hl : out.lo=(∑ i ∈ range 400, (term i).lo)-1)
    (hu : out.hi=(∑ i ∈ range 400, (term i).hi)+1) :
    Encl out (Real.arctan (((j:ℝ)*(Real.pi/(11/5))/2)/(2049/4))) := by
  have hw := argSound j nu half w h1 h2 h3
  have hr : |((j:ℝ)*(Real.pi/(11/5))/2)/(2049/4)| ≤ 1/3 := by
    simpa only [Int.cast_one,Int.cast_ofNat] using absSound hw hg
  exact CRALP.SignedGridSeries.atanTrace v t term out hr (by rw [h0]; exact hw)
    (CRALP.BulkTrig.squareBox w v hw hv) hs hl hu

end CRALP.BulkAtan
#print axioms CRALP.BulkAtan.shiftSound
#print axioms CRALP.BulkAtan.argSound
#print axioms CRALP.BulkAtan.atanPair
