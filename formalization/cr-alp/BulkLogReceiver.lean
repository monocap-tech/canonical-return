import BulkAtanReceiver
import PrimeLogTrace
import Log2Actual

/-! Generic receiver for the original 046 logarithm log((2049/4)^2+(nu_j/2)^2)/2. -/
namespace CRALP.BulkLog
open Finset
open scoped BigOperators
open CRALP.GridTrace CRALP.SignedGridSeries CRALP.DirectedEvaluation CRALP.DirectedInterval
set_option maxRecDepth 200000

def shiftSq : Grid := ⟨2624000625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 2624000625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩

theorem shiftSqSound : Encl shiftSq ((2049/4)^2) := by
  have h := mulSound CRALP.BulkAtan.shiftSound CRALP.BulkAtan.shiftSound
    (show mulOK CRALP.BulkAtan.shift CRALP.BulkAtan.shift shiftSq by decide)
  simpa only [pow_two] using h

theorem logFromSum (k : ℕ) (sum red u v ser full out : Grid) (t term : ℕ → Grid) {X : ℝ}
    (hX : 0 < X) (hsum : Encl sum X)
    (hred : divOK sum (point (2^k)) red)
    (hu : divOK (minus red (point 1)) (plus red (point 1)) u) (hg : absGuard u 7 20)
    (hv : mulOK u u v) (h0 : t 0 = u) (hs : ∀ i : Fin 400, logStep v t term i)
    (hl : ser.lo=2*(∑ i ∈ range 400, (term i).lo)-1)
    (hh : ser.hi=2*(∑ i ∈ range 400, (term i).hi)+1)
    (hfl : full.lo=ser.lo+(k:ℤ)*CRALP.Log2Actual.L)
    (hfu : full.hi=ser.hi+(k:ℤ)*CRALP.Log2Actual.U)
    (ho : divOK full (point 2) out) :
    Encl out (Real.log X/2) := by
  have hR : 0 < X/(2:ℝ)^k := div_pos hX (pow_pos two_pos k)
  have hr : Encl red (X/(2:ℝ)^k) := by
    have h := divSound hsum (pointSound (2^k)) hred
    simpa only [Int.cast_pow,Int.cast_ofNat] using h
  have hone : Encl (point 1) (1:ℝ) := by simpa only [Int.cast_one] using pointSound 1
  have hU : Encl u ((X/(2:ℝ)^k-1)/(X/(2:ℝ)^k+1)) :=
    divSound (minusSound hr hone) (plusSound hr hone) hu
  have habs : |(X/(2:ℝ)^k-1)/(X/(2:ℝ)^k+1)| ≤ 7/20 := by
    simpa only [Int.cast_ofNat] using absSound hU hg
  have hV : Encl v (((X/(2:ℝ)^k-1)/(X/(2:ℝ)^k+1))^2) := by
    simpa only [pow_two] using mulSound hU hU hv
  have hser : Encl ser (Real.log (X/(2:ℝ)^k)) :=
    CRALP.GridTrace.logTrace v t term ser hR habs (by rw [h0]; exact hU) hV hs hl hh
  have hfull : Encl full (Real.log X) :=
    CRALP.PrimeLogTrace.scaleTrace X (X/(2:ℝ)^k) k ser.lo ser.hi
      CRALP.Log2Actual.L CRALP.Log2Actual.U full.lo full.hi hX rfl hser
      CRALP.Log2Actual.actualLog2 hfl hfu
  have h := divSound hfull (pointSound 2) ho
  simpa only [Int.cast_ofNat] using h

theorem logPair (j : ℤ) (k : ℕ) (nu half ysq sum red u v ser full out : Grid) (t term : ℕ → Grid)
    (h1 : mulOK (point j) CRALP.BulkTrig.nu0 nu) (h2 : divOK nu (point 2) half)
    (hy : mulOK half half ysq) (hsum : sum = plus shiftSq ysq)
    (hred : divOK sum (point (2^k)) red)
    (hu : divOK (minus red (point 1)) (plus red (point 1)) u) (hg : absGuard u 7 20)
    (hv : mulOK u u v) (h0 : t 0 = u) (hs : ∀ i : Fin 400, logStep v t term i)
    (hl : ser.lo=2*(∑ i ∈ range 400, (term i).lo)-1)
    (hh : ser.hi=2*(∑ i ∈ range 400, (term i).hi)+1)
    (hfl : full.lo=ser.lo+(k:ℤ)*CRALP.Log2Actual.L)
    (hfu : full.hi=ser.hi+(k:ℤ)*CRALP.Log2Actual.U)
    (ho : divOK full (point 2) out) :
    Encl out (Real.log ((2049/4)^2+(((j:ℝ)*(Real.pi/(11/5)))/2)^2)/2) := by
  have hnu := mulSound (pointSound j) CRALP.BulkTrig.nu0Sound h1
  have hhalf : Encl half (((j:ℝ)*(Real.pi/(11/5)))/2) := by
    simpa only [Int.cast_ofNat] using divSound hnu (pointSound 2) h2
  have hysq : Encl ysq ((((j:ℝ)*(Real.pi/(11/5)))/2)^2) := by
    simpa only [pow_two] using mulSound hhalf hhalf hy
  have hS : Encl sum ((2049/4)^2+(((j:ℝ)*(Real.pi/(11/5)))/2)^2) := by
    rw [hsum]
    exact plusSound shiftSqSound hysq
  have hX : (0:ℝ) < (2049/4)^2+(((j:ℝ)*(Real.pi/(11/5)))/2)^2 := by positivity
  exact logFromSum k sum red u v ser full out t term hX hS hred hu hg hv h0 hs hl hh hfl hfu ho

end CRALP.BulkLog
#print axioms CRALP.BulkLog.shiftSqSound
#print axioms CRALP.BulkLog.logFromSum
#print axioms CRALP.BulkLog.logPair
