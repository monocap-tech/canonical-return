import FrequencyBoxes
import LogPiActual
import DigReal
import DigJ001
import DigJ002
import DigJ003
import DigJ004
import DigJ005
import DigJ006
import DigJ007
import DigJ008
import DigJ009
import DigJ010
import DigJ011
import DigJ012
import DigJ013
import DigJ014
import DigJ015
import DigJ016
import DigJ017
import DigJ018
import DigJ019
import DigJ020
import DigJ021
import DigJ022
import DigJ023
import DigJ024
import DigJ025
import DigJ026
import DigJ027
import DigJ028
import DigJ029
import DigJ030
import DigJ031
import DigJ032
import DigJ033
import DigJ034
import DigJ035
import DigJ036
import DigJ037
import DigJ038
import DigJ039
import DigJ040
import DigJ041
import DigJ042
import DigJ043
import DigJ044
import DigJ045
import DigJ046
import DigJ047
import DigJ048
import DigJ049
import DigJ050
import DigJ051
import DigJ052
import DigJ053
import DigJ054
import DigJ055
import DigJ056
import DigJ057
import DigJ058
import DigJ059
import DigJ060
import DigJ061
import DigJ062
import DigJ063
import DigJ064
import DigJ065
import DigJ066
import DigJ067
import DigJ068
import DigJ069
import DigJ070
import DigJ071
import DigJ072
import DigJ073
import DigJ074
import DigJ075
import DigJ076
import DigJ077
import DigJ078
import DigJ079
import DigJ080
import DigJ081
import DigJ082
import DigJ083
import DigJ084
import DigJ085

/-!
# Digamma boxes at the 85 low frequencies

The accepted Nov 29 enclosures (`CRALP.DigammaFinal.J<j>.digammaActual`, batch D001, regenerated
here from compact custody and checked against the reviewed hash manifests) enclose the real and
imaginary parts of `Complex.digamma (1/4 + i ν_j/2)` and the real part of its derivative, with
`ν_j = j π/(11/5)`. This file restates them at `CoefficientSeries.zv (GammaSine.v j)` and builds
boxes for the three entry functions that use digamma:

* `gammaBracket (v j)`  (`gb<j>`), from the real part and the accepted `log π` box;
* `GammaEntries.Rs (v j)`  (`rs<j>`), from the imaginary part and the frequency box;
* `GammaEntries.R2s (v j)` (`r2s<j>`), from the imaginary part and the derivative;
* `gammaBracket 0` (`gb0`), from the real-argument enclosure at 1/4.

Positivity of each denominator box is checked by evaluation. No entry of 046 is assembled here.
-/

namespace CRALP.DigammaBoxes

open CRALP.GridTrace CRALP.ResolventEnclosure CRALP.FrequencyBoxes

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- Boxes for digamma and its derivative at `zv (v j)`. -/
structure DigAt (j : ℕ) where
  re : Grid
  im : Grid
  tr : Grid
  hre : Encl re (Complex.digamma (CRALP.Coefficients.zv (CRALP.GammaSine.v j))).re
  him : Encl im (Complex.digamma (CRALP.Coefficients.zv (CRALP.GammaSine.v j))).im
  htr : Encl tr (deriv Complex.digamma (CRALP.Coefficients.zv (CRALP.GammaSine.v j))).re

theorem vY (j : ℕ) (z : ℤ) (hz : (j : ℤ) = z) :
    CRALP.GammaSine.v j / 2 = (((z : ℤ) : ℝ) * (Real.pi / (11/5))) / 2 := by
  subst hz
  unfold CRALP.GammaSine.v CRALP.Assembly.a
  push_cast <;> ring

theorem zv_eq {j : ℕ} {Y : ℝ} (hY : CRALP.GammaSine.v j / 2 = Y) :
    CRALP.Coefficients.zv (CRALP.GammaSine.v j) = (1/4 : ℂ) + ((Y : ℝ) : ℂ) * Complex.I := by
  subst hY
  unfold CRALP.Coefficients.zv
  push_cast <;> ring

def mk {j : ℕ} {Y : ℝ} (hY : CRALP.GammaSine.v j / 2 = Y) (re im tr : Grid)
    (h : Encl re (Complex.digamma ((1/4 : ℂ) + ((Y : ℝ) : ℂ) * Complex.I)).re ∧
      Encl im (Complex.digamma ((1/4 : ℂ) + ((Y : ℝ) : ℂ) * Complex.I)).im ∧
      Encl tr (deriv Complex.digamma ((1/4 : ℂ) + ((Y : ℝ) : ℂ) * Complex.I)).re) : DigAt j :=
  ⟨re, im, tr, by rw [zv_eq hY]; exact h.1, by rw [zv_eq hY]; exact h.2.1,
    by rw [zv_eq hY]; exact h.2.2⟩

theorem gb_eq (r : ℝ) : CRALP.Assembly.gammaBracket r
    = (Complex.digamma (CRALP.Coefficients.zv r)).re - Real.log Real.pi := by
  have h : (1/4 + Complex.I * (r : ℂ) / 2 : ℂ) = CRALP.Coefficients.zv r := by
    unfold CRALP.Coefficients.zv
    push_cast <;> ring
  unfold CRALP.Assembly.gammaBracket
  rw [h]

def logPiBox : Grid := CRALP.LogPiActual.actualBox

theorem gb_box {j : ℕ} (d : DigAt j) :
    Encl (minus d.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v j)) := by
  rw [gb_eq]
  exact minusSound d.hre CRALP.LogPiActual.actual

def twoV (j : ℕ) : Grid := gmul (point 2) (vBox j)

theorem rs_box {j : ℕ} (d : DigAt j) (hp : 0 < (twoV j).lo) :
    Encl (gdiv d.im (twoV j)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v j)) := by
  have hv : Encl (twoV j) (((2 : ℤ) : ℝ) * CRALP.GammaSine.v j) :=
    gmulSound (pointSound 2) (vBox_encl j)
  have h := gdivSound d.him hv ⟨hp, hi_pos hv hp⟩
  have e : ((2 : ℤ) : ℝ) * CRALP.GammaSine.v j = 2 * CRALP.GammaSine.v j := by norm_num
  rw [e] at h
  unfold CRALP.GammaEntries.Rs
  exact h

def v2 (j : ℕ) : Grid := gmul (vBox j) (vBox j)
def den4 (j : ℕ) : Grid := gmul (point 4) (gmul (v2 j) (vBox j))
def den8 (j : ℕ) : Grid := gmul (point 8) (v2 j)
def r2sBox (j : ℕ) (d : DigAt j) : Grid := minus (gdiv d.im (den4 j)) (gdiv d.tr (den8 j))

theorem r2s_box {j : ℕ} (d : DigAt j) (h4 : 0 < (den4 j).lo) (h8 : 0 < (den8 j).lo) :
    Encl (r2sBox j d) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v j)) := by
  have hv := vBox_encl j
  have hv2 : Encl (v2 j) (CRALP.GammaSine.v j * CRALP.GammaSine.v j) := gmulSound hv hv
  have hd4 : Encl (den4 j) (((4 : ℤ) : ℝ) *
      (CRALP.GammaSine.v j * CRALP.GammaSine.v j * CRALP.GammaSine.v j)) :=
    gmulSound (pointSound 4) (gmulSound hv2 hv)
  have hd8 : Encl (den8 j) (((8 : ℤ) : ℝ) * (CRALP.GammaSine.v j * CRALP.GammaSine.v j)) :=
    gmulSound (pointSound 8) hv2
  have ha := gdivSound d.him hd4 ⟨h4, hi_pos hd4 h4⟩
  have hb := gdivSound d.htr hd8 ⟨h8, hi_pos hd8 h8⟩
  have e4 : ((4 : ℤ) : ℝ) * (CRALP.GammaSine.v j * CRALP.GammaSine.v j * CRALP.GammaSine.v j)
      = 4 * CRALP.GammaSine.v j ^ 3 := by norm_num <;> ring
  have e8 : ((8 : ℤ) : ℝ) * (CRALP.GammaSine.v j * CRALP.GammaSine.v j)
      = 8 * CRALP.GammaSine.v j ^ 2 := by norm_num <;> ring
  rw [e4] at ha
  rw [e8] at hb
  unfold CRALP.GammaEntries.R2s
  exact minusSound ha hb

theorem gb0 : Encl (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
    (CRALP.Assembly.gammaBracket 0) := by
  have e : CRALP.Coefficients.zv 0 = (((1 : ℤ) : ℂ) / 4) := by
    unfold CRALP.Coefficients.zv
    norm_num
  rw [gb_eq, e]
  exact minusSound CRALP.DigammaFinal.RealArgs.digammaA1 CRALP.LogPiActual.actual

noncomputable def d001 : DigAt 1 :=
  mk (vY 1 1 (by norm_num)) CRALP.DigammaFinal.J001.outRe CRALP.DigammaFinal.J001.outIm CRALP.DigammaFinal.J001.outTr CRALP.DigammaFinal.J001.digammaActual
theorem gb001 : Encl (minus d001.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 1)) :=
  gb_box d001
theorem rs001 : Encl (gdiv d001.im (twoV 1)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 1)) :=
  rs_box d001 (by decide +kernel)
theorem r2s001 : Encl (r2sBox 1 d001) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 1)) :=
  r2s_box d001 (by decide +kernel) (by decide +kernel)

noncomputable def d002 : DigAt 2 :=
  mk (vY 2 2 (by norm_num)) CRALP.DigammaFinal.J002.outRe CRALP.DigammaFinal.J002.outIm CRALP.DigammaFinal.J002.outTr CRALP.DigammaFinal.J002.digammaActual
theorem gb002 : Encl (minus d002.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 2)) :=
  gb_box d002
theorem rs002 : Encl (gdiv d002.im (twoV 2)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 2)) :=
  rs_box d002 (by decide +kernel)
theorem r2s002 : Encl (r2sBox 2 d002) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 2)) :=
  r2s_box d002 (by decide +kernel) (by decide +kernel)

noncomputable def d003 : DigAt 3 :=
  mk (vY 3 3 (by norm_num)) CRALP.DigammaFinal.J003.outRe CRALP.DigammaFinal.J003.outIm CRALP.DigammaFinal.J003.outTr CRALP.DigammaFinal.J003.digammaActual
theorem gb003 : Encl (minus d003.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 3)) :=
  gb_box d003
theorem rs003 : Encl (gdiv d003.im (twoV 3)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 3)) :=
  rs_box d003 (by decide +kernel)
theorem r2s003 : Encl (r2sBox 3 d003) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 3)) :=
  r2s_box d003 (by decide +kernel) (by decide +kernel)

noncomputable def d004 : DigAt 4 :=
  mk (vY 4 4 (by norm_num)) CRALP.DigammaFinal.J004.outRe CRALP.DigammaFinal.J004.outIm CRALP.DigammaFinal.J004.outTr CRALP.DigammaFinal.J004.digammaActual
theorem gb004 : Encl (minus d004.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 4)) :=
  gb_box d004
theorem rs004 : Encl (gdiv d004.im (twoV 4)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 4)) :=
  rs_box d004 (by decide +kernel)
theorem r2s004 : Encl (r2sBox 4 d004) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 4)) :=
  r2s_box d004 (by decide +kernel) (by decide +kernel)

noncomputable def d005 : DigAt 5 :=
  mk (vY 5 5 (by norm_num)) CRALP.DigammaFinal.J005.outRe CRALP.DigammaFinal.J005.outIm CRALP.DigammaFinal.J005.outTr CRALP.DigammaFinal.J005.digammaActual
theorem gb005 : Encl (minus d005.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 5)) :=
  gb_box d005
theorem rs005 : Encl (gdiv d005.im (twoV 5)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 5)) :=
  rs_box d005 (by decide +kernel)
theorem r2s005 : Encl (r2sBox 5 d005) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 5)) :=
  r2s_box d005 (by decide +kernel) (by decide +kernel)

noncomputable def d006 : DigAt 6 :=
  mk (vY 6 6 (by norm_num)) CRALP.DigammaFinal.J006.outRe CRALP.DigammaFinal.J006.outIm CRALP.DigammaFinal.J006.outTr CRALP.DigammaFinal.J006.digammaActual
theorem gb006 : Encl (minus d006.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 6)) :=
  gb_box d006
theorem rs006 : Encl (gdiv d006.im (twoV 6)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 6)) :=
  rs_box d006 (by decide +kernel)
theorem r2s006 : Encl (r2sBox 6 d006) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 6)) :=
  r2s_box d006 (by decide +kernel) (by decide +kernel)

noncomputable def d007 : DigAt 7 :=
  mk (vY 7 7 (by norm_num)) CRALP.DigammaFinal.J007.outRe CRALP.DigammaFinal.J007.outIm CRALP.DigammaFinal.J007.outTr CRALP.DigammaFinal.J007.digammaActual
theorem gb007 : Encl (minus d007.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 7)) :=
  gb_box d007
theorem rs007 : Encl (gdiv d007.im (twoV 7)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 7)) :=
  rs_box d007 (by decide +kernel)
theorem r2s007 : Encl (r2sBox 7 d007) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 7)) :=
  r2s_box d007 (by decide +kernel) (by decide +kernel)

noncomputable def d008 : DigAt 8 :=
  mk (vY 8 8 (by norm_num)) CRALP.DigammaFinal.J008.outRe CRALP.DigammaFinal.J008.outIm CRALP.DigammaFinal.J008.outTr CRALP.DigammaFinal.J008.digammaActual
theorem gb008 : Encl (minus d008.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 8)) :=
  gb_box d008
theorem rs008 : Encl (gdiv d008.im (twoV 8)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 8)) :=
  rs_box d008 (by decide +kernel)
theorem r2s008 : Encl (r2sBox 8 d008) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 8)) :=
  r2s_box d008 (by decide +kernel) (by decide +kernel)

noncomputable def d009 : DigAt 9 :=
  mk (vY 9 9 (by norm_num)) CRALP.DigammaFinal.J009.outRe CRALP.DigammaFinal.J009.outIm CRALP.DigammaFinal.J009.outTr CRALP.DigammaFinal.J009.digammaActual
theorem gb009 : Encl (minus d009.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 9)) :=
  gb_box d009
theorem rs009 : Encl (gdiv d009.im (twoV 9)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 9)) :=
  rs_box d009 (by decide +kernel)
theorem r2s009 : Encl (r2sBox 9 d009) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 9)) :=
  r2s_box d009 (by decide +kernel) (by decide +kernel)

noncomputable def d010 : DigAt 10 :=
  mk (vY 10 10 (by norm_num)) CRALP.DigammaFinal.J010.outRe CRALP.DigammaFinal.J010.outIm CRALP.DigammaFinal.J010.outTr CRALP.DigammaFinal.J010.digammaActual
theorem gb010 : Encl (minus d010.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 10)) :=
  gb_box d010
theorem rs010 : Encl (gdiv d010.im (twoV 10)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 10)) :=
  rs_box d010 (by decide +kernel)
theorem r2s010 : Encl (r2sBox 10 d010) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 10)) :=
  r2s_box d010 (by decide +kernel) (by decide +kernel)

noncomputable def d011 : DigAt 11 :=
  mk (vY 11 11 (by norm_num)) CRALP.DigammaFinal.J011.outRe CRALP.DigammaFinal.J011.outIm CRALP.DigammaFinal.J011.outTr CRALP.DigammaFinal.J011.digammaActual
theorem gb011 : Encl (minus d011.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 11)) :=
  gb_box d011
theorem rs011 : Encl (gdiv d011.im (twoV 11)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 11)) :=
  rs_box d011 (by decide +kernel)
theorem r2s011 : Encl (r2sBox 11 d011) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 11)) :=
  r2s_box d011 (by decide +kernel) (by decide +kernel)

noncomputable def d012 : DigAt 12 :=
  mk (vY 12 12 (by norm_num)) CRALP.DigammaFinal.J012.outRe CRALP.DigammaFinal.J012.outIm CRALP.DigammaFinal.J012.outTr CRALP.DigammaFinal.J012.digammaActual
theorem gb012 : Encl (minus d012.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 12)) :=
  gb_box d012
theorem rs012 : Encl (gdiv d012.im (twoV 12)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 12)) :=
  rs_box d012 (by decide +kernel)
theorem r2s012 : Encl (r2sBox 12 d012) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 12)) :=
  r2s_box d012 (by decide +kernel) (by decide +kernel)

noncomputable def d013 : DigAt 13 :=
  mk (vY 13 13 (by norm_num)) CRALP.DigammaFinal.J013.outRe CRALP.DigammaFinal.J013.outIm CRALP.DigammaFinal.J013.outTr CRALP.DigammaFinal.J013.digammaActual
theorem gb013 : Encl (minus d013.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 13)) :=
  gb_box d013
theorem rs013 : Encl (gdiv d013.im (twoV 13)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 13)) :=
  rs_box d013 (by decide +kernel)
theorem r2s013 : Encl (r2sBox 13 d013) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 13)) :=
  r2s_box d013 (by decide +kernel) (by decide +kernel)

noncomputable def d014 : DigAt 14 :=
  mk (vY 14 14 (by norm_num)) CRALP.DigammaFinal.J014.outRe CRALP.DigammaFinal.J014.outIm CRALP.DigammaFinal.J014.outTr CRALP.DigammaFinal.J014.digammaActual
theorem gb014 : Encl (minus d014.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 14)) :=
  gb_box d014
theorem rs014 : Encl (gdiv d014.im (twoV 14)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 14)) :=
  rs_box d014 (by decide +kernel)
theorem r2s014 : Encl (r2sBox 14 d014) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 14)) :=
  r2s_box d014 (by decide +kernel) (by decide +kernel)

noncomputable def d015 : DigAt 15 :=
  mk (vY 15 15 (by norm_num)) CRALP.DigammaFinal.J015.outRe CRALP.DigammaFinal.J015.outIm CRALP.DigammaFinal.J015.outTr CRALP.DigammaFinal.J015.digammaActual
theorem gb015 : Encl (minus d015.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 15)) :=
  gb_box d015
theorem rs015 : Encl (gdiv d015.im (twoV 15)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 15)) :=
  rs_box d015 (by decide +kernel)
theorem r2s015 : Encl (r2sBox 15 d015) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 15)) :=
  r2s_box d015 (by decide +kernel) (by decide +kernel)

noncomputable def d016 : DigAt 16 :=
  mk (vY 16 16 (by norm_num)) CRALP.DigammaFinal.J016.outRe CRALP.DigammaFinal.J016.outIm CRALP.DigammaFinal.J016.outTr CRALP.DigammaFinal.J016.digammaActual
theorem gb016 : Encl (minus d016.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 16)) :=
  gb_box d016
theorem rs016 : Encl (gdiv d016.im (twoV 16)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 16)) :=
  rs_box d016 (by decide +kernel)
theorem r2s016 : Encl (r2sBox 16 d016) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 16)) :=
  r2s_box d016 (by decide +kernel) (by decide +kernel)

noncomputable def d017 : DigAt 17 :=
  mk (vY 17 17 (by norm_num)) CRALP.DigammaFinal.J017.outRe CRALP.DigammaFinal.J017.outIm CRALP.DigammaFinal.J017.outTr CRALP.DigammaFinal.J017.digammaActual
theorem gb017 : Encl (minus d017.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 17)) :=
  gb_box d017
theorem rs017 : Encl (gdiv d017.im (twoV 17)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 17)) :=
  rs_box d017 (by decide +kernel)
theorem r2s017 : Encl (r2sBox 17 d017) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 17)) :=
  r2s_box d017 (by decide +kernel) (by decide +kernel)

noncomputable def d018 : DigAt 18 :=
  mk (vY 18 18 (by norm_num)) CRALP.DigammaFinal.J018.outRe CRALP.DigammaFinal.J018.outIm CRALP.DigammaFinal.J018.outTr CRALP.DigammaFinal.J018.digammaActual
theorem gb018 : Encl (minus d018.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 18)) :=
  gb_box d018
theorem rs018 : Encl (gdiv d018.im (twoV 18)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 18)) :=
  rs_box d018 (by decide +kernel)
theorem r2s018 : Encl (r2sBox 18 d018) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 18)) :=
  r2s_box d018 (by decide +kernel) (by decide +kernel)

noncomputable def d019 : DigAt 19 :=
  mk (vY 19 19 (by norm_num)) CRALP.DigammaFinal.J019.outRe CRALP.DigammaFinal.J019.outIm CRALP.DigammaFinal.J019.outTr CRALP.DigammaFinal.J019.digammaActual
theorem gb019 : Encl (minus d019.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 19)) :=
  gb_box d019
theorem rs019 : Encl (gdiv d019.im (twoV 19)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 19)) :=
  rs_box d019 (by decide +kernel)
theorem r2s019 : Encl (r2sBox 19 d019) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 19)) :=
  r2s_box d019 (by decide +kernel) (by decide +kernel)

noncomputable def d020 : DigAt 20 :=
  mk (vY 20 20 (by norm_num)) CRALP.DigammaFinal.J020.outRe CRALP.DigammaFinal.J020.outIm CRALP.DigammaFinal.J020.outTr CRALP.DigammaFinal.J020.digammaActual
theorem gb020 : Encl (minus d020.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 20)) :=
  gb_box d020
theorem rs020 : Encl (gdiv d020.im (twoV 20)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 20)) :=
  rs_box d020 (by decide +kernel)
theorem r2s020 : Encl (r2sBox 20 d020) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 20)) :=
  r2s_box d020 (by decide +kernel) (by decide +kernel)

noncomputable def d021 : DigAt 21 :=
  mk (vY 21 21 (by norm_num)) CRALP.DigammaFinal.J021.outRe CRALP.DigammaFinal.J021.outIm CRALP.DigammaFinal.J021.outTr CRALP.DigammaFinal.J021.digammaActual
theorem gb021 : Encl (minus d021.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 21)) :=
  gb_box d021
theorem rs021 : Encl (gdiv d021.im (twoV 21)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 21)) :=
  rs_box d021 (by decide +kernel)
theorem r2s021 : Encl (r2sBox 21 d021) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 21)) :=
  r2s_box d021 (by decide +kernel) (by decide +kernel)

noncomputable def d022 : DigAt 22 :=
  mk (vY 22 22 (by norm_num)) CRALP.DigammaFinal.J022.outRe CRALP.DigammaFinal.J022.outIm CRALP.DigammaFinal.J022.outTr CRALP.DigammaFinal.J022.digammaActual
theorem gb022 : Encl (minus d022.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 22)) :=
  gb_box d022
theorem rs022 : Encl (gdiv d022.im (twoV 22)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 22)) :=
  rs_box d022 (by decide +kernel)
theorem r2s022 : Encl (r2sBox 22 d022) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 22)) :=
  r2s_box d022 (by decide +kernel) (by decide +kernel)

noncomputable def d023 : DigAt 23 :=
  mk (vY 23 23 (by norm_num)) CRALP.DigammaFinal.J023.outRe CRALP.DigammaFinal.J023.outIm CRALP.DigammaFinal.J023.outTr CRALP.DigammaFinal.J023.digammaActual
theorem gb023 : Encl (minus d023.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 23)) :=
  gb_box d023
theorem rs023 : Encl (gdiv d023.im (twoV 23)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 23)) :=
  rs_box d023 (by decide +kernel)
theorem r2s023 : Encl (r2sBox 23 d023) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 23)) :=
  r2s_box d023 (by decide +kernel) (by decide +kernel)

noncomputable def d024 : DigAt 24 :=
  mk (vY 24 24 (by norm_num)) CRALP.DigammaFinal.J024.outRe CRALP.DigammaFinal.J024.outIm CRALP.DigammaFinal.J024.outTr CRALP.DigammaFinal.J024.digammaActual
theorem gb024 : Encl (minus d024.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 24)) :=
  gb_box d024
theorem rs024 : Encl (gdiv d024.im (twoV 24)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 24)) :=
  rs_box d024 (by decide +kernel)
theorem r2s024 : Encl (r2sBox 24 d024) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 24)) :=
  r2s_box d024 (by decide +kernel) (by decide +kernel)

noncomputable def d025 : DigAt 25 :=
  mk (vY 25 25 (by norm_num)) CRALP.DigammaFinal.J025.outRe CRALP.DigammaFinal.J025.outIm CRALP.DigammaFinal.J025.outTr CRALP.DigammaFinal.J025.digammaActual
theorem gb025 : Encl (minus d025.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 25)) :=
  gb_box d025
theorem rs025 : Encl (gdiv d025.im (twoV 25)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 25)) :=
  rs_box d025 (by decide +kernel)
theorem r2s025 : Encl (r2sBox 25 d025) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 25)) :=
  r2s_box d025 (by decide +kernel) (by decide +kernel)

noncomputable def d026 : DigAt 26 :=
  mk (vY 26 26 (by norm_num)) CRALP.DigammaFinal.J026.outRe CRALP.DigammaFinal.J026.outIm CRALP.DigammaFinal.J026.outTr CRALP.DigammaFinal.J026.digammaActual
theorem gb026 : Encl (minus d026.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 26)) :=
  gb_box d026
theorem rs026 : Encl (gdiv d026.im (twoV 26)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 26)) :=
  rs_box d026 (by decide +kernel)
theorem r2s026 : Encl (r2sBox 26 d026) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 26)) :=
  r2s_box d026 (by decide +kernel) (by decide +kernel)

noncomputable def d027 : DigAt 27 :=
  mk (vY 27 27 (by norm_num)) CRALP.DigammaFinal.J027.outRe CRALP.DigammaFinal.J027.outIm CRALP.DigammaFinal.J027.outTr CRALP.DigammaFinal.J027.digammaActual
theorem gb027 : Encl (minus d027.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 27)) :=
  gb_box d027
theorem rs027 : Encl (gdiv d027.im (twoV 27)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 27)) :=
  rs_box d027 (by decide +kernel)
theorem r2s027 : Encl (r2sBox 27 d027) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 27)) :=
  r2s_box d027 (by decide +kernel) (by decide +kernel)

noncomputable def d028 : DigAt 28 :=
  mk (vY 28 28 (by norm_num)) CRALP.DigammaFinal.J028.outRe CRALP.DigammaFinal.J028.outIm CRALP.DigammaFinal.J028.outTr CRALP.DigammaFinal.J028.digammaActual
theorem gb028 : Encl (minus d028.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 28)) :=
  gb_box d028
theorem rs028 : Encl (gdiv d028.im (twoV 28)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 28)) :=
  rs_box d028 (by decide +kernel)
theorem r2s028 : Encl (r2sBox 28 d028) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 28)) :=
  r2s_box d028 (by decide +kernel) (by decide +kernel)

noncomputable def d029 : DigAt 29 :=
  mk (vY 29 29 (by norm_num)) CRALP.DigammaFinal.J029.outRe CRALP.DigammaFinal.J029.outIm CRALP.DigammaFinal.J029.outTr CRALP.DigammaFinal.J029.digammaActual
theorem gb029 : Encl (minus d029.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 29)) :=
  gb_box d029
theorem rs029 : Encl (gdiv d029.im (twoV 29)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 29)) :=
  rs_box d029 (by decide +kernel)
theorem r2s029 : Encl (r2sBox 29 d029) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 29)) :=
  r2s_box d029 (by decide +kernel) (by decide +kernel)

noncomputable def d030 : DigAt 30 :=
  mk (vY 30 30 (by norm_num)) CRALP.DigammaFinal.J030.outRe CRALP.DigammaFinal.J030.outIm CRALP.DigammaFinal.J030.outTr CRALP.DigammaFinal.J030.digammaActual
theorem gb030 : Encl (minus d030.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 30)) :=
  gb_box d030
theorem rs030 : Encl (gdiv d030.im (twoV 30)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 30)) :=
  rs_box d030 (by decide +kernel)
theorem r2s030 : Encl (r2sBox 30 d030) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 30)) :=
  r2s_box d030 (by decide +kernel) (by decide +kernel)

noncomputable def d031 : DigAt 31 :=
  mk (vY 31 31 (by norm_num)) CRALP.DigammaFinal.J031.outRe CRALP.DigammaFinal.J031.outIm CRALP.DigammaFinal.J031.outTr CRALP.DigammaFinal.J031.digammaActual
theorem gb031 : Encl (minus d031.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 31)) :=
  gb_box d031
theorem rs031 : Encl (gdiv d031.im (twoV 31)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 31)) :=
  rs_box d031 (by decide +kernel)
theorem r2s031 : Encl (r2sBox 31 d031) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 31)) :=
  r2s_box d031 (by decide +kernel) (by decide +kernel)

noncomputable def d032 : DigAt 32 :=
  mk (vY 32 32 (by norm_num)) CRALP.DigammaFinal.J032.outRe CRALP.DigammaFinal.J032.outIm CRALP.DigammaFinal.J032.outTr CRALP.DigammaFinal.J032.digammaActual
theorem gb032 : Encl (minus d032.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 32)) :=
  gb_box d032
theorem rs032 : Encl (gdiv d032.im (twoV 32)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 32)) :=
  rs_box d032 (by decide +kernel)
theorem r2s032 : Encl (r2sBox 32 d032) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 32)) :=
  r2s_box d032 (by decide +kernel) (by decide +kernel)

noncomputable def d033 : DigAt 33 :=
  mk (vY 33 33 (by norm_num)) CRALP.DigammaFinal.J033.outRe CRALP.DigammaFinal.J033.outIm CRALP.DigammaFinal.J033.outTr CRALP.DigammaFinal.J033.digammaActual
theorem gb033 : Encl (minus d033.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 33)) :=
  gb_box d033
theorem rs033 : Encl (gdiv d033.im (twoV 33)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 33)) :=
  rs_box d033 (by decide +kernel)
theorem r2s033 : Encl (r2sBox 33 d033) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 33)) :=
  r2s_box d033 (by decide +kernel) (by decide +kernel)

noncomputable def d034 : DigAt 34 :=
  mk (vY 34 34 (by norm_num)) CRALP.DigammaFinal.J034.outRe CRALP.DigammaFinal.J034.outIm CRALP.DigammaFinal.J034.outTr CRALP.DigammaFinal.J034.digammaActual
theorem gb034 : Encl (minus d034.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 34)) :=
  gb_box d034
theorem rs034 : Encl (gdiv d034.im (twoV 34)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 34)) :=
  rs_box d034 (by decide +kernel)
theorem r2s034 : Encl (r2sBox 34 d034) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 34)) :=
  r2s_box d034 (by decide +kernel) (by decide +kernel)

noncomputable def d035 : DigAt 35 :=
  mk (vY 35 35 (by norm_num)) CRALP.DigammaFinal.J035.outRe CRALP.DigammaFinal.J035.outIm CRALP.DigammaFinal.J035.outTr CRALP.DigammaFinal.J035.digammaActual
theorem gb035 : Encl (minus d035.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 35)) :=
  gb_box d035
theorem rs035 : Encl (gdiv d035.im (twoV 35)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 35)) :=
  rs_box d035 (by decide +kernel)
theorem r2s035 : Encl (r2sBox 35 d035) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 35)) :=
  r2s_box d035 (by decide +kernel) (by decide +kernel)

noncomputable def d036 : DigAt 36 :=
  mk (vY 36 36 (by norm_num)) CRALP.DigammaFinal.J036.outRe CRALP.DigammaFinal.J036.outIm CRALP.DigammaFinal.J036.outTr CRALP.DigammaFinal.J036.digammaActual
theorem gb036 : Encl (minus d036.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 36)) :=
  gb_box d036
theorem rs036 : Encl (gdiv d036.im (twoV 36)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 36)) :=
  rs_box d036 (by decide +kernel)
theorem r2s036 : Encl (r2sBox 36 d036) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 36)) :=
  r2s_box d036 (by decide +kernel) (by decide +kernel)

noncomputable def d037 : DigAt 37 :=
  mk (vY 37 37 (by norm_num)) CRALP.DigammaFinal.J037.outRe CRALP.DigammaFinal.J037.outIm CRALP.DigammaFinal.J037.outTr CRALP.DigammaFinal.J037.digammaActual
theorem gb037 : Encl (minus d037.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 37)) :=
  gb_box d037
theorem rs037 : Encl (gdiv d037.im (twoV 37)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 37)) :=
  rs_box d037 (by decide +kernel)
theorem r2s037 : Encl (r2sBox 37 d037) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 37)) :=
  r2s_box d037 (by decide +kernel) (by decide +kernel)

noncomputable def d038 : DigAt 38 :=
  mk (vY 38 38 (by norm_num)) CRALP.DigammaFinal.J038.outRe CRALP.DigammaFinal.J038.outIm CRALP.DigammaFinal.J038.outTr CRALP.DigammaFinal.J038.digammaActual
theorem gb038 : Encl (minus d038.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 38)) :=
  gb_box d038
theorem rs038 : Encl (gdiv d038.im (twoV 38)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 38)) :=
  rs_box d038 (by decide +kernel)
theorem r2s038 : Encl (r2sBox 38 d038) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 38)) :=
  r2s_box d038 (by decide +kernel) (by decide +kernel)

noncomputable def d039 : DigAt 39 :=
  mk (vY 39 39 (by norm_num)) CRALP.DigammaFinal.J039.outRe CRALP.DigammaFinal.J039.outIm CRALP.DigammaFinal.J039.outTr CRALP.DigammaFinal.J039.digammaActual
theorem gb039 : Encl (minus d039.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 39)) :=
  gb_box d039
theorem rs039 : Encl (gdiv d039.im (twoV 39)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 39)) :=
  rs_box d039 (by decide +kernel)
theorem r2s039 : Encl (r2sBox 39 d039) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 39)) :=
  r2s_box d039 (by decide +kernel) (by decide +kernel)

noncomputable def d040 : DigAt 40 :=
  mk (vY 40 40 (by norm_num)) CRALP.DigammaFinal.J040.outRe CRALP.DigammaFinal.J040.outIm CRALP.DigammaFinal.J040.outTr CRALP.DigammaFinal.J040.digammaActual
theorem gb040 : Encl (minus d040.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 40)) :=
  gb_box d040
theorem rs040 : Encl (gdiv d040.im (twoV 40)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 40)) :=
  rs_box d040 (by decide +kernel)
theorem r2s040 : Encl (r2sBox 40 d040) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 40)) :=
  r2s_box d040 (by decide +kernel) (by decide +kernel)

noncomputable def d041 : DigAt 41 :=
  mk (vY 41 41 (by norm_num)) CRALP.DigammaFinal.J041.outRe CRALP.DigammaFinal.J041.outIm CRALP.DigammaFinal.J041.outTr CRALP.DigammaFinal.J041.digammaActual
theorem gb041 : Encl (minus d041.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 41)) :=
  gb_box d041
theorem rs041 : Encl (gdiv d041.im (twoV 41)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 41)) :=
  rs_box d041 (by decide +kernel)
theorem r2s041 : Encl (r2sBox 41 d041) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 41)) :=
  r2s_box d041 (by decide +kernel) (by decide +kernel)

noncomputable def d042 : DigAt 42 :=
  mk (vY 42 42 (by norm_num)) CRALP.DigammaFinal.J042.outRe CRALP.DigammaFinal.J042.outIm CRALP.DigammaFinal.J042.outTr CRALP.DigammaFinal.J042.digammaActual
theorem gb042 : Encl (minus d042.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 42)) :=
  gb_box d042
theorem rs042 : Encl (gdiv d042.im (twoV 42)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 42)) :=
  rs_box d042 (by decide +kernel)
theorem r2s042 : Encl (r2sBox 42 d042) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 42)) :=
  r2s_box d042 (by decide +kernel) (by decide +kernel)

noncomputable def d043 : DigAt 43 :=
  mk (vY 43 43 (by norm_num)) CRALP.DigammaFinal.J043.outRe CRALP.DigammaFinal.J043.outIm CRALP.DigammaFinal.J043.outTr CRALP.DigammaFinal.J043.digammaActual
theorem gb043 : Encl (minus d043.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 43)) :=
  gb_box d043
theorem rs043 : Encl (gdiv d043.im (twoV 43)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 43)) :=
  rs_box d043 (by decide +kernel)
theorem r2s043 : Encl (r2sBox 43 d043) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 43)) :=
  r2s_box d043 (by decide +kernel) (by decide +kernel)

noncomputable def d044 : DigAt 44 :=
  mk (vY 44 44 (by norm_num)) CRALP.DigammaFinal.J044.outRe CRALP.DigammaFinal.J044.outIm CRALP.DigammaFinal.J044.outTr CRALP.DigammaFinal.J044.digammaActual
theorem gb044 : Encl (minus d044.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 44)) :=
  gb_box d044
theorem rs044 : Encl (gdiv d044.im (twoV 44)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 44)) :=
  rs_box d044 (by decide +kernel)
theorem r2s044 : Encl (r2sBox 44 d044) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 44)) :=
  r2s_box d044 (by decide +kernel) (by decide +kernel)

noncomputable def d045 : DigAt 45 :=
  mk (vY 45 45 (by norm_num)) CRALP.DigammaFinal.J045.outRe CRALP.DigammaFinal.J045.outIm CRALP.DigammaFinal.J045.outTr CRALP.DigammaFinal.J045.digammaActual
theorem gb045 : Encl (minus d045.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 45)) :=
  gb_box d045
theorem rs045 : Encl (gdiv d045.im (twoV 45)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 45)) :=
  rs_box d045 (by decide +kernel)
theorem r2s045 : Encl (r2sBox 45 d045) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 45)) :=
  r2s_box d045 (by decide +kernel) (by decide +kernel)

noncomputable def d046 : DigAt 46 :=
  mk (vY 46 46 (by norm_num)) CRALP.DigammaFinal.J046.outRe CRALP.DigammaFinal.J046.outIm CRALP.DigammaFinal.J046.outTr CRALP.DigammaFinal.J046.digammaActual
theorem gb046 : Encl (minus d046.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 46)) :=
  gb_box d046
theorem rs046 : Encl (gdiv d046.im (twoV 46)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 46)) :=
  rs_box d046 (by decide +kernel)
theorem r2s046 : Encl (r2sBox 46 d046) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 46)) :=
  r2s_box d046 (by decide +kernel) (by decide +kernel)

noncomputable def d047 : DigAt 47 :=
  mk (vY 47 47 (by norm_num)) CRALP.DigammaFinal.J047.outRe CRALP.DigammaFinal.J047.outIm CRALP.DigammaFinal.J047.outTr CRALP.DigammaFinal.J047.digammaActual
theorem gb047 : Encl (minus d047.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 47)) :=
  gb_box d047
theorem rs047 : Encl (gdiv d047.im (twoV 47)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 47)) :=
  rs_box d047 (by decide +kernel)
theorem r2s047 : Encl (r2sBox 47 d047) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 47)) :=
  r2s_box d047 (by decide +kernel) (by decide +kernel)

noncomputable def d048 : DigAt 48 :=
  mk (vY 48 48 (by norm_num)) CRALP.DigammaFinal.J048.outRe CRALP.DigammaFinal.J048.outIm CRALP.DigammaFinal.J048.outTr CRALP.DigammaFinal.J048.digammaActual
theorem gb048 : Encl (minus d048.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 48)) :=
  gb_box d048
theorem rs048 : Encl (gdiv d048.im (twoV 48)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 48)) :=
  rs_box d048 (by decide +kernel)
theorem r2s048 : Encl (r2sBox 48 d048) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 48)) :=
  r2s_box d048 (by decide +kernel) (by decide +kernel)

noncomputable def d049 : DigAt 49 :=
  mk (vY 49 49 (by norm_num)) CRALP.DigammaFinal.J049.outRe CRALP.DigammaFinal.J049.outIm CRALP.DigammaFinal.J049.outTr CRALP.DigammaFinal.J049.digammaActual
theorem gb049 : Encl (minus d049.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 49)) :=
  gb_box d049
theorem rs049 : Encl (gdiv d049.im (twoV 49)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 49)) :=
  rs_box d049 (by decide +kernel)
theorem r2s049 : Encl (r2sBox 49 d049) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 49)) :=
  r2s_box d049 (by decide +kernel) (by decide +kernel)

noncomputable def d050 : DigAt 50 :=
  mk (vY 50 50 (by norm_num)) CRALP.DigammaFinal.J050.outRe CRALP.DigammaFinal.J050.outIm CRALP.DigammaFinal.J050.outTr CRALP.DigammaFinal.J050.digammaActual
theorem gb050 : Encl (minus d050.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 50)) :=
  gb_box d050
theorem rs050 : Encl (gdiv d050.im (twoV 50)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 50)) :=
  rs_box d050 (by decide +kernel)
theorem r2s050 : Encl (r2sBox 50 d050) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 50)) :=
  r2s_box d050 (by decide +kernel) (by decide +kernel)

noncomputable def d051 : DigAt 51 :=
  mk (vY 51 51 (by norm_num)) CRALP.DigammaFinal.J051.outRe CRALP.DigammaFinal.J051.outIm CRALP.DigammaFinal.J051.outTr CRALP.DigammaFinal.J051.digammaActual
theorem gb051 : Encl (minus d051.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 51)) :=
  gb_box d051
theorem rs051 : Encl (gdiv d051.im (twoV 51)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 51)) :=
  rs_box d051 (by decide +kernel)
theorem r2s051 : Encl (r2sBox 51 d051) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 51)) :=
  r2s_box d051 (by decide +kernel) (by decide +kernel)

noncomputable def d052 : DigAt 52 :=
  mk (vY 52 52 (by norm_num)) CRALP.DigammaFinal.J052.outRe CRALP.DigammaFinal.J052.outIm CRALP.DigammaFinal.J052.outTr CRALP.DigammaFinal.J052.digammaActual
theorem gb052 : Encl (minus d052.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 52)) :=
  gb_box d052
theorem rs052 : Encl (gdiv d052.im (twoV 52)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 52)) :=
  rs_box d052 (by decide +kernel)
theorem r2s052 : Encl (r2sBox 52 d052) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 52)) :=
  r2s_box d052 (by decide +kernel) (by decide +kernel)

noncomputable def d053 : DigAt 53 :=
  mk (vY 53 53 (by norm_num)) CRALP.DigammaFinal.J053.outRe CRALP.DigammaFinal.J053.outIm CRALP.DigammaFinal.J053.outTr CRALP.DigammaFinal.J053.digammaActual
theorem gb053 : Encl (minus d053.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 53)) :=
  gb_box d053
theorem rs053 : Encl (gdiv d053.im (twoV 53)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 53)) :=
  rs_box d053 (by decide +kernel)
theorem r2s053 : Encl (r2sBox 53 d053) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 53)) :=
  r2s_box d053 (by decide +kernel) (by decide +kernel)

noncomputable def d054 : DigAt 54 :=
  mk (vY 54 54 (by norm_num)) CRALP.DigammaFinal.J054.outRe CRALP.DigammaFinal.J054.outIm CRALP.DigammaFinal.J054.outTr CRALP.DigammaFinal.J054.digammaActual
theorem gb054 : Encl (minus d054.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 54)) :=
  gb_box d054
theorem rs054 : Encl (gdiv d054.im (twoV 54)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 54)) :=
  rs_box d054 (by decide +kernel)
theorem r2s054 : Encl (r2sBox 54 d054) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 54)) :=
  r2s_box d054 (by decide +kernel) (by decide +kernel)

noncomputable def d055 : DigAt 55 :=
  mk (vY 55 55 (by norm_num)) CRALP.DigammaFinal.J055.outRe CRALP.DigammaFinal.J055.outIm CRALP.DigammaFinal.J055.outTr CRALP.DigammaFinal.J055.digammaActual
theorem gb055 : Encl (minus d055.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 55)) :=
  gb_box d055
theorem rs055 : Encl (gdiv d055.im (twoV 55)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 55)) :=
  rs_box d055 (by decide +kernel)
theorem r2s055 : Encl (r2sBox 55 d055) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 55)) :=
  r2s_box d055 (by decide +kernel) (by decide +kernel)

noncomputable def d056 : DigAt 56 :=
  mk (vY 56 56 (by norm_num)) CRALP.DigammaFinal.J056.outRe CRALP.DigammaFinal.J056.outIm CRALP.DigammaFinal.J056.outTr CRALP.DigammaFinal.J056.digammaActual
theorem gb056 : Encl (minus d056.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 56)) :=
  gb_box d056
theorem rs056 : Encl (gdiv d056.im (twoV 56)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 56)) :=
  rs_box d056 (by decide +kernel)
theorem r2s056 : Encl (r2sBox 56 d056) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 56)) :=
  r2s_box d056 (by decide +kernel) (by decide +kernel)

noncomputable def d057 : DigAt 57 :=
  mk (vY 57 57 (by norm_num)) CRALP.DigammaFinal.J057.outRe CRALP.DigammaFinal.J057.outIm CRALP.DigammaFinal.J057.outTr CRALP.DigammaFinal.J057.digammaActual
theorem gb057 : Encl (minus d057.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 57)) :=
  gb_box d057
theorem rs057 : Encl (gdiv d057.im (twoV 57)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 57)) :=
  rs_box d057 (by decide +kernel)
theorem r2s057 : Encl (r2sBox 57 d057) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 57)) :=
  r2s_box d057 (by decide +kernel) (by decide +kernel)

noncomputable def d058 : DigAt 58 :=
  mk (vY 58 58 (by norm_num)) CRALP.DigammaFinal.J058.outRe CRALP.DigammaFinal.J058.outIm CRALP.DigammaFinal.J058.outTr CRALP.DigammaFinal.J058.digammaActual
theorem gb058 : Encl (minus d058.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 58)) :=
  gb_box d058
theorem rs058 : Encl (gdiv d058.im (twoV 58)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 58)) :=
  rs_box d058 (by decide +kernel)
theorem r2s058 : Encl (r2sBox 58 d058) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 58)) :=
  r2s_box d058 (by decide +kernel) (by decide +kernel)

noncomputable def d059 : DigAt 59 :=
  mk (vY 59 59 (by norm_num)) CRALP.DigammaFinal.J059.outRe CRALP.DigammaFinal.J059.outIm CRALP.DigammaFinal.J059.outTr CRALP.DigammaFinal.J059.digammaActual
theorem gb059 : Encl (minus d059.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 59)) :=
  gb_box d059
theorem rs059 : Encl (gdiv d059.im (twoV 59)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 59)) :=
  rs_box d059 (by decide +kernel)
theorem r2s059 : Encl (r2sBox 59 d059) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 59)) :=
  r2s_box d059 (by decide +kernel) (by decide +kernel)

noncomputable def d060 : DigAt 60 :=
  mk (vY 60 60 (by norm_num)) CRALP.DigammaFinal.J060.outRe CRALP.DigammaFinal.J060.outIm CRALP.DigammaFinal.J060.outTr CRALP.DigammaFinal.J060.digammaActual
theorem gb060 : Encl (minus d060.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 60)) :=
  gb_box d060
theorem rs060 : Encl (gdiv d060.im (twoV 60)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 60)) :=
  rs_box d060 (by decide +kernel)
theorem r2s060 : Encl (r2sBox 60 d060) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 60)) :=
  r2s_box d060 (by decide +kernel) (by decide +kernel)

noncomputable def d061 : DigAt 61 :=
  mk (vY 61 61 (by norm_num)) CRALP.DigammaFinal.J061.outRe CRALP.DigammaFinal.J061.outIm CRALP.DigammaFinal.J061.outTr CRALP.DigammaFinal.J061.digammaActual
theorem gb061 : Encl (minus d061.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 61)) :=
  gb_box d061
theorem rs061 : Encl (gdiv d061.im (twoV 61)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 61)) :=
  rs_box d061 (by decide +kernel)
theorem r2s061 : Encl (r2sBox 61 d061) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 61)) :=
  r2s_box d061 (by decide +kernel) (by decide +kernel)

noncomputable def d062 : DigAt 62 :=
  mk (vY 62 62 (by norm_num)) CRALP.DigammaFinal.J062.outRe CRALP.DigammaFinal.J062.outIm CRALP.DigammaFinal.J062.outTr CRALP.DigammaFinal.J062.digammaActual
theorem gb062 : Encl (minus d062.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 62)) :=
  gb_box d062
theorem rs062 : Encl (gdiv d062.im (twoV 62)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 62)) :=
  rs_box d062 (by decide +kernel)
theorem r2s062 : Encl (r2sBox 62 d062) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 62)) :=
  r2s_box d062 (by decide +kernel) (by decide +kernel)

noncomputable def d063 : DigAt 63 :=
  mk (vY 63 63 (by norm_num)) CRALP.DigammaFinal.J063.outRe CRALP.DigammaFinal.J063.outIm CRALP.DigammaFinal.J063.outTr CRALP.DigammaFinal.J063.digammaActual
theorem gb063 : Encl (minus d063.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 63)) :=
  gb_box d063
theorem rs063 : Encl (gdiv d063.im (twoV 63)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 63)) :=
  rs_box d063 (by decide +kernel)
theorem r2s063 : Encl (r2sBox 63 d063) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 63)) :=
  r2s_box d063 (by decide +kernel) (by decide +kernel)

noncomputable def d064 : DigAt 64 :=
  mk (vY 64 64 (by norm_num)) CRALP.DigammaFinal.J064.outRe CRALP.DigammaFinal.J064.outIm CRALP.DigammaFinal.J064.outTr CRALP.DigammaFinal.J064.digammaActual
theorem gb064 : Encl (minus d064.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 64)) :=
  gb_box d064
theorem rs064 : Encl (gdiv d064.im (twoV 64)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 64)) :=
  rs_box d064 (by decide +kernel)
theorem r2s064 : Encl (r2sBox 64 d064) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 64)) :=
  r2s_box d064 (by decide +kernel) (by decide +kernel)

noncomputable def d065 : DigAt 65 :=
  mk (vY 65 65 (by norm_num)) CRALP.DigammaFinal.J065.outRe CRALP.DigammaFinal.J065.outIm CRALP.DigammaFinal.J065.outTr CRALP.DigammaFinal.J065.digammaActual
theorem gb065 : Encl (minus d065.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 65)) :=
  gb_box d065
theorem rs065 : Encl (gdiv d065.im (twoV 65)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 65)) :=
  rs_box d065 (by decide +kernel)
theorem r2s065 : Encl (r2sBox 65 d065) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 65)) :=
  r2s_box d065 (by decide +kernel) (by decide +kernel)

noncomputable def d066 : DigAt 66 :=
  mk (vY 66 66 (by norm_num)) CRALP.DigammaFinal.J066.outRe CRALP.DigammaFinal.J066.outIm CRALP.DigammaFinal.J066.outTr CRALP.DigammaFinal.J066.digammaActual
theorem gb066 : Encl (minus d066.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 66)) :=
  gb_box d066
theorem rs066 : Encl (gdiv d066.im (twoV 66)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 66)) :=
  rs_box d066 (by decide +kernel)
theorem r2s066 : Encl (r2sBox 66 d066) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 66)) :=
  r2s_box d066 (by decide +kernel) (by decide +kernel)

noncomputable def d067 : DigAt 67 :=
  mk (vY 67 67 (by norm_num)) CRALP.DigammaFinal.J067.outRe CRALP.DigammaFinal.J067.outIm CRALP.DigammaFinal.J067.outTr CRALP.DigammaFinal.J067.digammaActual
theorem gb067 : Encl (minus d067.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 67)) :=
  gb_box d067
theorem rs067 : Encl (gdiv d067.im (twoV 67)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 67)) :=
  rs_box d067 (by decide +kernel)
theorem r2s067 : Encl (r2sBox 67 d067) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 67)) :=
  r2s_box d067 (by decide +kernel) (by decide +kernel)

noncomputable def d068 : DigAt 68 :=
  mk (vY 68 68 (by norm_num)) CRALP.DigammaFinal.J068.outRe CRALP.DigammaFinal.J068.outIm CRALP.DigammaFinal.J068.outTr CRALP.DigammaFinal.J068.digammaActual
theorem gb068 : Encl (minus d068.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 68)) :=
  gb_box d068
theorem rs068 : Encl (gdiv d068.im (twoV 68)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 68)) :=
  rs_box d068 (by decide +kernel)
theorem r2s068 : Encl (r2sBox 68 d068) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 68)) :=
  r2s_box d068 (by decide +kernel) (by decide +kernel)

noncomputable def d069 : DigAt 69 :=
  mk (vY 69 69 (by norm_num)) CRALP.DigammaFinal.J069.outRe CRALP.DigammaFinal.J069.outIm CRALP.DigammaFinal.J069.outTr CRALP.DigammaFinal.J069.digammaActual
theorem gb069 : Encl (minus d069.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 69)) :=
  gb_box d069
theorem rs069 : Encl (gdiv d069.im (twoV 69)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 69)) :=
  rs_box d069 (by decide +kernel)
theorem r2s069 : Encl (r2sBox 69 d069) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 69)) :=
  r2s_box d069 (by decide +kernel) (by decide +kernel)

noncomputable def d070 : DigAt 70 :=
  mk (vY 70 70 (by norm_num)) CRALP.DigammaFinal.J070.outRe CRALP.DigammaFinal.J070.outIm CRALP.DigammaFinal.J070.outTr CRALP.DigammaFinal.J070.digammaActual
theorem gb070 : Encl (minus d070.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 70)) :=
  gb_box d070
theorem rs070 : Encl (gdiv d070.im (twoV 70)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 70)) :=
  rs_box d070 (by decide +kernel)
theorem r2s070 : Encl (r2sBox 70 d070) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 70)) :=
  r2s_box d070 (by decide +kernel) (by decide +kernel)

noncomputable def d071 : DigAt 71 :=
  mk (vY 71 71 (by norm_num)) CRALP.DigammaFinal.J071.outRe CRALP.DigammaFinal.J071.outIm CRALP.DigammaFinal.J071.outTr CRALP.DigammaFinal.J071.digammaActual
theorem gb071 : Encl (minus d071.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 71)) :=
  gb_box d071
theorem rs071 : Encl (gdiv d071.im (twoV 71)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 71)) :=
  rs_box d071 (by decide +kernel)
theorem r2s071 : Encl (r2sBox 71 d071) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 71)) :=
  r2s_box d071 (by decide +kernel) (by decide +kernel)

noncomputable def d072 : DigAt 72 :=
  mk (vY 72 72 (by norm_num)) CRALP.DigammaFinal.J072.outRe CRALP.DigammaFinal.J072.outIm CRALP.DigammaFinal.J072.outTr CRALP.DigammaFinal.J072.digammaActual
theorem gb072 : Encl (minus d072.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 72)) :=
  gb_box d072
theorem rs072 : Encl (gdiv d072.im (twoV 72)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 72)) :=
  rs_box d072 (by decide +kernel)
theorem r2s072 : Encl (r2sBox 72 d072) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 72)) :=
  r2s_box d072 (by decide +kernel) (by decide +kernel)

noncomputable def d073 : DigAt 73 :=
  mk (vY 73 73 (by norm_num)) CRALP.DigammaFinal.J073.outRe CRALP.DigammaFinal.J073.outIm CRALP.DigammaFinal.J073.outTr CRALP.DigammaFinal.J073.digammaActual
theorem gb073 : Encl (minus d073.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 73)) :=
  gb_box d073
theorem rs073 : Encl (gdiv d073.im (twoV 73)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 73)) :=
  rs_box d073 (by decide +kernel)
theorem r2s073 : Encl (r2sBox 73 d073) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 73)) :=
  r2s_box d073 (by decide +kernel) (by decide +kernel)

noncomputable def d074 : DigAt 74 :=
  mk (vY 74 74 (by norm_num)) CRALP.DigammaFinal.J074.outRe CRALP.DigammaFinal.J074.outIm CRALP.DigammaFinal.J074.outTr CRALP.DigammaFinal.J074.digammaActual
theorem gb074 : Encl (minus d074.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 74)) :=
  gb_box d074
theorem rs074 : Encl (gdiv d074.im (twoV 74)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 74)) :=
  rs_box d074 (by decide +kernel)
theorem r2s074 : Encl (r2sBox 74 d074) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 74)) :=
  r2s_box d074 (by decide +kernel) (by decide +kernel)

noncomputable def d075 : DigAt 75 :=
  mk (vY 75 75 (by norm_num)) CRALP.DigammaFinal.J075.outRe CRALP.DigammaFinal.J075.outIm CRALP.DigammaFinal.J075.outTr CRALP.DigammaFinal.J075.digammaActual
theorem gb075 : Encl (minus d075.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 75)) :=
  gb_box d075
theorem rs075 : Encl (gdiv d075.im (twoV 75)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 75)) :=
  rs_box d075 (by decide +kernel)
theorem r2s075 : Encl (r2sBox 75 d075) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 75)) :=
  r2s_box d075 (by decide +kernel) (by decide +kernel)

noncomputable def d076 : DigAt 76 :=
  mk (vY 76 76 (by norm_num)) CRALP.DigammaFinal.J076.outRe CRALP.DigammaFinal.J076.outIm CRALP.DigammaFinal.J076.outTr CRALP.DigammaFinal.J076.digammaActual
theorem gb076 : Encl (minus d076.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 76)) :=
  gb_box d076
theorem rs076 : Encl (gdiv d076.im (twoV 76)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 76)) :=
  rs_box d076 (by decide +kernel)
theorem r2s076 : Encl (r2sBox 76 d076) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 76)) :=
  r2s_box d076 (by decide +kernel) (by decide +kernel)

noncomputable def d077 : DigAt 77 :=
  mk (vY 77 77 (by norm_num)) CRALP.DigammaFinal.J077.outRe CRALP.DigammaFinal.J077.outIm CRALP.DigammaFinal.J077.outTr CRALP.DigammaFinal.J077.digammaActual
theorem gb077 : Encl (minus d077.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 77)) :=
  gb_box d077
theorem rs077 : Encl (gdiv d077.im (twoV 77)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 77)) :=
  rs_box d077 (by decide +kernel)
theorem r2s077 : Encl (r2sBox 77 d077) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 77)) :=
  r2s_box d077 (by decide +kernel) (by decide +kernel)

noncomputable def d078 : DigAt 78 :=
  mk (vY 78 78 (by norm_num)) CRALP.DigammaFinal.J078.outRe CRALP.DigammaFinal.J078.outIm CRALP.DigammaFinal.J078.outTr CRALP.DigammaFinal.J078.digammaActual
theorem gb078 : Encl (minus d078.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 78)) :=
  gb_box d078
theorem rs078 : Encl (gdiv d078.im (twoV 78)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 78)) :=
  rs_box d078 (by decide +kernel)
theorem r2s078 : Encl (r2sBox 78 d078) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 78)) :=
  r2s_box d078 (by decide +kernel) (by decide +kernel)

noncomputable def d079 : DigAt 79 :=
  mk (vY 79 79 (by norm_num)) CRALP.DigammaFinal.J079.outRe CRALP.DigammaFinal.J079.outIm CRALP.DigammaFinal.J079.outTr CRALP.DigammaFinal.J079.digammaActual
theorem gb079 : Encl (minus d079.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 79)) :=
  gb_box d079
theorem rs079 : Encl (gdiv d079.im (twoV 79)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 79)) :=
  rs_box d079 (by decide +kernel)
theorem r2s079 : Encl (r2sBox 79 d079) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 79)) :=
  r2s_box d079 (by decide +kernel) (by decide +kernel)

noncomputable def d080 : DigAt 80 :=
  mk (vY 80 80 (by norm_num)) CRALP.DigammaFinal.J080.outRe CRALP.DigammaFinal.J080.outIm CRALP.DigammaFinal.J080.outTr CRALP.DigammaFinal.J080.digammaActual
theorem gb080 : Encl (minus d080.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 80)) :=
  gb_box d080
theorem rs080 : Encl (gdiv d080.im (twoV 80)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 80)) :=
  rs_box d080 (by decide +kernel)
theorem r2s080 : Encl (r2sBox 80 d080) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 80)) :=
  r2s_box d080 (by decide +kernel) (by decide +kernel)

noncomputable def d081 : DigAt 81 :=
  mk (vY 81 81 (by norm_num)) CRALP.DigammaFinal.J081.outRe CRALP.DigammaFinal.J081.outIm CRALP.DigammaFinal.J081.outTr CRALP.DigammaFinal.J081.digammaActual
theorem gb081 : Encl (minus d081.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 81)) :=
  gb_box d081
theorem rs081 : Encl (gdiv d081.im (twoV 81)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 81)) :=
  rs_box d081 (by decide +kernel)
theorem r2s081 : Encl (r2sBox 81 d081) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 81)) :=
  r2s_box d081 (by decide +kernel) (by decide +kernel)

noncomputable def d082 : DigAt 82 :=
  mk (vY 82 82 (by norm_num)) CRALP.DigammaFinal.J082.outRe CRALP.DigammaFinal.J082.outIm CRALP.DigammaFinal.J082.outTr CRALP.DigammaFinal.J082.digammaActual
theorem gb082 : Encl (minus d082.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 82)) :=
  gb_box d082
theorem rs082 : Encl (gdiv d082.im (twoV 82)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 82)) :=
  rs_box d082 (by decide +kernel)
theorem r2s082 : Encl (r2sBox 82 d082) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 82)) :=
  r2s_box d082 (by decide +kernel) (by decide +kernel)

noncomputable def d083 : DigAt 83 :=
  mk (vY 83 83 (by norm_num)) CRALP.DigammaFinal.J083.outRe CRALP.DigammaFinal.J083.outIm CRALP.DigammaFinal.J083.outTr CRALP.DigammaFinal.J083.digammaActual
theorem gb083 : Encl (minus d083.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 83)) :=
  gb_box d083
theorem rs083 : Encl (gdiv d083.im (twoV 83)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 83)) :=
  rs_box d083 (by decide +kernel)
theorem r2s083 : Encl (r2sBox 83 d083) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 83)) :=
  r2s_box d083 (by decide +kernel) (by decide +kernel)

noncomputable def d084 : DigAt 84 :=
  mk (vY 84 84 (by norm_num)) CRALP.DigammaFinal.J084.outRe CRALP.DigammaFinal.J084.outIm CRALP.DigammaFinal.J084.outTr CRALP.DigammaFinal.J084.digammaActual
theorem gb084 : Encl (minus d084.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 84)) :=
  gb_box d084
theorem rs084 : Encl (gdiv d084.im (twoV 84)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 84)) :=
  rs_box d084 (by decide +kernel)
theorem r2s084 : Encl (r2sBox 84 d084) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 84)) :=
  r2s_box d084 (by decide +kernel) (by decide +kernel)

noncomputable def d085 : DigAt 85 :=
  mk (vY 85 85 (by norm_num)) CRALP.DigammaFinal.J085.outRe CRALP.DigammaFinal.J085.outIm CRALP.DigammaFinal.J085.outTr CRALP.DigammaFinal.J085.digammaActual
theorem gb085 : Encl (minus d085.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v 85)) :=
  gb_box d085
theorem rs085 : Encl (gdiv d085.im (twoV 85)) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v 85)) :=
  rs_box d085 (by decide +kernel)
theorem r2s085 : Encl (r2sBox 85 d085) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v 85)) :=
  r2s_box d085 (by decide +kernel) (by decide +kernel)

end CRALP.DigammaBoxes

#print axioms CRALP.DigammaBoxes.vY
#print axioms CRALP.DigammaBoxes.zv_eq
#print axioms CRALP.DigammaBoxes.gb_eq
#print axioms CRALP.DigammaBoxes.gb_box
#print axioms CRALP.DigammaBoxes.rs_box
#print axioms CRALP.DigammaBoxes.r2s_box
#print axioms CRALP.DigammaBoxes.gb0
#print axioms CRALP.DigammaBoxes.gb001
#print axioms CRALP.DigammaBoxes.rs001
#print axioms CRALP.DigammaBoxes.r2s001
#print axioms CRALP.DigammaBoxes.gb002
#print axioms CRALP.DigammaBoxes.rs002
#print axioms CRALP.DigammaBoxes.r2s002
#print axioms CRALP.DigammaBoxes.gb003
#print axioms CRALP.DigammaBoxes.rs003
#print axioms CRALP.DigammaBoxes.r2s003
#print axioms CRALP.DigammaBoxes.gb004
#print axioms CRALP.DigammaBoxes.rs004
#print axioms CRALP.DigammaBoxes.r2s004
#print axioms CRALP.DigammaBoxes.gb005
#print axioms CRALP.DigammaBoxes.rs005
#print axioms CRALP.DigammaBoxes.r2s005
#print axioms CRALP.DigammaBoxes.gb006
#print axioms CRALP.DigammaBoxes.rs006
#print axioms CRALP.DigammaBoxes.r2s006
#print axioms CRALP.DigammaBoxes.gb007
#print axioms CRALP.DigammaBoxes.rs007
#print axioms CRALP.DigammaBoxes.r2s007
#print axioms CRALP.DigammaBoxes.gb008
#print axioms CRALP.DigammaBoxes.rs008
#print axioms CRALP.DigammaBoxes.r2s008
#print axioms CRALP.DigammaBoxes.gb009
#print axioms CRALP.DigammaBoxes.rs009
#print axioms CRALP.DigammaBoxes.r2s009
#print axioms CRALP.DigammaBoxes.gb010
#print axioms CRALP.DigammaBoxes.rs010
#print axioms CRALP.DigammaBoxes.r2s010
#print axioms CRALP.DigammaBoxes.gb011
#print axioms CRALP.DigammaBoxes.rs011
#print axioms CRALP.DigammaBoxes.r2s011
#print axioms CRALP.DigammaBoxes.gb012
#print axioms CRALP.DigammaBoxes.rs012
#print axioms CRALP.DigammaBoxes.r2s012
#print axioms CRALP.DigammaBoxes.gb013
#print axioms CRALP.DigammaBoxes.rs013
#print axioms CRALP.DigammaBoxes.r2s013
#print axioms CRALP.DigammaBoxes.gb014
#print axioms CRALP.DigammaBoxes.rs014
#print axioms CRALP.DigammaBoxes.r2s014
#print axioms CRALP.DigammaBoxes.gb015
#print axioms CRALP.DigammaBoxes.rs015
#print axioms CRALP.DigammaBoxes.r2s015
#print axioms CRALP.DigammaBoxes.gb016
#print axioms CRALP.DigammaBoxes.rs016
#print axioms CRALP.DigammaBoxes.r2s016
#print axioms CRALP.DigammaBoxes.gb017
#print axioms CRALP.DigammaBoxes.rs017
#print axioms CRALP.DigammaBoxes.r2s017
#print axioms CRALP.DigammaBoxes.gb018
#print axioms CRALP.DigammaBoxes.rs018
#print axioms CRALP.DigammaBoxes.r2s018
#print axioms CRALP.DigammaBoxes.gb019
#print axioms CRALP.DigammaBoxes.rs019
#print axioms CRALP.DigammaBoxes.r2s019
#print axioms CRALP.DigammaBoxes.gb020
#print axioms CRALP.DigammaBoxes.rs020
#print axioms CRALP.DigammaBoxes.r2s020
#print axioms CRALP.DigammaBoxes.gb021
#print axioms CRALP.DigammaBoxes.rs021
#print axioms CRALP.DigammaBoxes.r2s021
#print axioms CRALP.DigammaBoxes.gb022
#print axioms CRALP.DigammaBoxes.rs022
#print axioms CRALP.DigammaBoxes.r2s022
#print axioms CRALP.DigammaBoxes.gb023
#print axioms CRALP.DigammaBoxes.rs023
#print axioms CRALP.DigammaBoxes.r2s023
#print axioms CRALP.DigammaBoxes.gb024
#print axioms CRALP.DigammaBoxes.rs024
#print axioms CRALP.DigammaBoxes.r2s024
#print axioms CRALP.DigammaBoxes.gb025
#print axioms CRALP.DigammaBoxes.rs025
#print axioms CRALP.DigammaBoxes.r2s025
#print axioms CRALP.DigammaBoxes.gb026
#print axioms CRALP.DigammaBoxes.rs026
#print axioms CRALP.DigammaBoxes.r2s026
#print axioms CRALP.DigammaBoxes.gb027
#print axioms CRALP.DigammaBoxes.rs027
#print axioms CRALP.DigammaBoxes.r2s027
#print axioms CRALP.DigammaBoxes.gb028
#print axioms CRALP.DigammaBoxes.rs028
#print axioms CRALP.DigammaBoxes.r2s028
#print axioms CRALP.DigammaBoxes.gb029
#print axioms CRALP.DigammaBoxes.rs029
#print axioms CRALP.DigammaBoxes.r2s029
#print axioms CRALP.DigammaBoxes.gb030
#print axioms CRALP.DigammaBoxes.rs030
#print axioms CRALP.DigammaBoxes.r2s030
#print axioms CRALP.DigammaBoxes.gb031
#print axioms CRALP.DigammaBoxes.rs031
#print axioms CRALP.DigammaBoxes.r2s031
#print axioms CRALP.DigammaBoxes.gb032
#print axioms CRALP.DigammaBoxes.rs032
#print axioms CRALP.DigammaBoxes.r2s032
#print axioms CRALP.DigammaBoxes.gb033
#print axioms CRALP.DigammaBoxes.rs033
#print axioms CRALP.DigammaBoxes.r2s033
#print axioms CRALP.DigammaBoxes.gb034
#print axioms CRALP.DigammaBoxes.rs034
#print axioms CRALP.DigammaBoxes.r2s034
#print axioms CRALP.DigammaBoxes.gb035
#print axioms CRALP.DigammaBoxes.rs035
#print axioms CRALP.DigammaBoxes.r2s035
#print axioms CRALP.DigammaBoxes.gb036
#print axioms CRALP.DigammaBoxes.rs036
#print axioms CRALP.DigammaBoxes.r2s036
#print axioms CRALP.DigammaBoxes.gb037
#print axioms CRALP.DigammaBoxes.rs037
#print axioms CRALP.DigammaBoxes.r2s037
#print axioms CRALP.DigammaBoxes.gb038
#print axioms CRALP.DigammaBoxes.rs038
#print axioms CRALP.DigammaBoxes.r2s038
#print axioms CRALP.DigammaBoxes.gb039
#print axioms CRALP.DigammaBoxes.rs039
#print axioms CRALP.DigammaBoxes.r2s039
#print axioms CRALP.DigammaBoxes.gb040
#print axioms CRALP.DigammaBoxes.rs040
#print axioms CRALP.DigammaBoxes.r2s040
#print axioms CRALP.DigammaBoxes.gb041
#print axioms CRALP.DigammaBoxes.rs041
#print axioms CRALP.DigammaBoxes.r2s041
#print axioms CRALP.DigammaBoxes.gb042
#print axioms CRALP.DigammaBoxes.rs042
#print axioms CRALP.DigammaBoxes.r2s042
#print axioms CRALP.DigammaBoxes.gb043
#print axioms CRALP.DigammaBoxes.rs043
#print axioms CRALP.DigammaBoxes.r2s043
#print axioms CRALP.DigammaBoxes.gb044
#print axioms CRALP.DigammaBoxes.rs044
#print axioms CRALP.DigammaBoxes.r2s044
#print axioms CRALP.DigammaBoxes.gb045
#print axioms CRALP.DigammaBoxes.rs045
#print axioms CRALP.DigammaBoxes.r2s045
#print axioms CRALP.DigammaBoxes.gb046
#print axioms CRALP.DigammaBoxes.rs046
#print axioms CRALP.DigammaBoxes.r2s046
#print axioms CRALP.DigammaBoxes.gb047
#print axioms CRALP.DigammaBoxes.rs047
#print axioms CRALP.DigammaBoxes.r2s047
#print axioms CRALP.DigammaBoxes.gb048
#print axioms CRALP.DigammaBoxes.rs048
#print axioms CRALP.DigammaBoxes.r2s048
#print axioms CRALP.DigammaBoxes.gb049
#print axioms CRALP.DigammaBoxes.rs049
#print axioms CRALP.DigammaBoxes.r2s049
#print axioms CRALP.DigammaBoxes.gb050
#print axioms CRALP.DigammaBoxes.rs050
#print axioms CRALP.DigammaBoxes.r2s050
#print axioms CRALP.DigammaBoxes.gb051
#print axioms CRALP.DigammaBoxes.rs051
#print axioms CRALP.DigammaBoxes.r2s051
#print axioms CRALP.DigammaBoxes.gb052
#print axioms CRALP.DigammaBoxes.rs052
#print axioms CRALP.DigammaBoxes.r2s052
#print axioms CRALP.DigammaBoxes.gb053
#print axioms CRALP.DigammaBoxes.rs053
#print axioms CRALP.DigammaBoxes.r2s053
#print axioms CRALP.DigammaBoxes.gb054
#print axioms CRALP.DigammaBoxes.rs054
#print axioms CRALP.DigammaBoxes.r2s054
#print axioms CRALP.DigammaBoxes.gb055
#print axioms CRALP.DigammaBoxes.rs055
#print axioms CRALP.DigammaBoxes.r2s055
#print axioms CRALP.DigammaBoxes.gb056
#print axioms CRALP.DigammaBoxes.rs056
#print axioms CRALP.DigammaBoxes.r2s056
#print axioms CRALP.DigammaBoxes.gb057
#print axioms CRALP.DigammaBoxes.rs057
#print axioms CRALP.DigammaBoxes.r2s057
#print axioms CRALP.DigammaBoxes.gb058
#print axioms CRALP.DigammaBoxes.rs058
#print axioms CRALP.DigammaBoxes.r2s058
#print axioms CRALP.DigammaBoxes.gb059
#print axioms CRALP.DigammaBoxes.rs059
#print axioms CRALP.DigammaBoxes.r2s059
#print axioms CRALP.DigammaBoxes.gb060
#print axioms CRALP.DigammaBoxes.rs060
#print axioms CRALP.DigammaBoxes.r2s060
#print axioms CRALP.DigammaBoxes.gb061
#print axioms CRALP.DigammaBoxes.rs061
#print axioms CRALP.DigammaBoxes.r2s061
#print axioms CRALP.DigammaBoxes.gb062
#print axioms CRALP.DigammaBoxes.rs062
#print axioms CRALP.DigammaBoxes.r2s062
#print axioms CRALP.DigammaBoxes.gb063
#print axioms CRALP.DigammaBoxes.rs063
#print axioms CRALP.DigammaBoxes.r2s063
#print axioms CRALP.DigammaBoxes.gb064
#print axioms CRALP.DigammaBoxes.rs064
#print axioms CRALP.DigammaBoxes.r2s064
#print axioms CRALP.DigammaBoxes.gb065
#print axioms CRALP.DigammaBoxes.rs065
#print axioms CRALP.DigammaBoxes.r2s065
#print axioms CRALP.DigammaBoxes.gb066
#print axioms CRALP.DigammaBoxes.rs066
#print axioms CRALP.DigammaBoxes.r2s066
#print axioms CRALP.DigammaBoxes.gb067
#print axioms CRALP.DigammaBoxes.rs067
#print axioms CRALP.DigammaBoxes.r2s067
#print axioms CRALP.DigammaBoxes.gb068
#print axioms CRALP.DigammaBoxes.rs068
#print axioms CRALP.DigammaBoxes.r2s068
#print axioms CRALP.DigammaBoxes.gb069
#print axioms CRALP.DigammaBoxes.rs069
#print axioms CRALP.DigammaBoxes.r2s069
#print axioms CRALP.DigammaBoxes.gb070
#print axioms CRALP.DigammaBoxes.rs070
#print axioms CRALP.DigammaBoxes.r2s070
#print axioms CRALP.DigammaBoxes.gb071
#print axioms CRALP.DigammaBoxes.rs071
#print axioms CRALP.DigammaBoxes.r2s071
#print axioms CRALP.DigammaBoxes.gb072
#print axioms CRALP.DigammaBoxes.rs072
#print axioms CRALP.DigammaBoxes.r2s072
#print axioms CRALP.DigammaBoxes.gb073
#print axioms CRALP.DigammaBoxes.rs073
#print axioms CRALP.DigammaBoxes.r2s073
#print axioms CRALP.DigammaBoxes.gb074
#print axioms CRALP.DigammaBoxes.rs074
#print axioms CRALP.DigammaBoxes.r2s074
#print axioms CRALP.DigammaBoxes.gb075
#print axioms CRALP.DigammaBoxes.rs075
#print axioms CRALP.DigammaBoxes.r2s075
#print axioms CRALP.DigammaBoxes.gb076
#print axioms CRALP.DigammaBoxes.rs076
#print axioms CRALP.DigammaBoxes.r2s076
#print axioms CRALP.DigammaBoxes.gb077
#print axioms CRALP.DigammaBoxes.rs077
#print axioms CRALP.DigammaBoxes.r2s077
#print axioms CRALP.DigammaBoxes.gb078
#print axioms CRALP.DigammaBoxes.rs078
#print axioms CRALP.DigammaBoxes.r2s078
#print axioms CRALP.DigammaBoxes.gb079
#print axioms CRALP.DigammaBoxes.rs079
#print axioms CRALP.DigammaBoxes.r2s079
#print axioms CRALP.DigammaBoxes.gb080
#print axioms CRALP.DigammaBoxes.rs080
#print axioms CRALP.DigammaBoxes.r2s080
#print axioms CRALP.DigammaBoxes.gb081
#print axioms CRALP.DigammaBoxes.rs081
#print axioms CRALP.DigammaBoxes.r2s081
#print axioms CRALP.DigammaBoxes.gb082
#print axioms CRALP.DigammaBoxes.rs082
#print axioms CRALP.DigammaBoxes.r2s082
#print axioms CRALP.DigammaBoxes.gb083
#print axioms CRALP.DigammaBoxes.rs083
#print axioms CRALP.DigammaBoxes.r2s083
#print axioms CRALP.DigammaBoxes.gb084
#print axioms CRALP.DigammaBoxes.rs084
#print axioms CRALP.DigammaBoxes.r2s084
#print axioms CRALP.DigammaBoxes.gb085
#print axioms CRALP.DigammaBoxes.rs085
#print axioms CRALP.DigammaBoxes.r2s085
