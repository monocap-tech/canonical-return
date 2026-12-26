#!/usr/bin/env python3
"""Write DigammaBoxes.lean: the Nov 29 digamma enclosures (DigammaFinal, batch D001) at the
frequencies of GammaSine.v, turned into boxes for gammaBracket, Rs and R2s at j=1..85, and
gammaBracket at 0.

Usage: generate_digamma_boxes.py OUT_FILE
"""
import sys
from pathlib import Path
JS=range(1,86)
head='''import FrequencyBoxes
import LogPiActual
import DigReal
'''+"".join(f"import DigJ{j:03d}\n" for j in JS)+'''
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
'''
body=""
names=["vY","zv_eq","gb_eq","gb_box","rs_box","r2s_box","gb0"]
for j in JS:
    t=f"{j:03d}";D=f"CRALP.DigammaFinal.J{t}"
    body+=f'''
noncomputable def d{t} : DigAt {j} :=
  mk (vY {j} {j} (by norm_num)) {D}.outRe {D}.outIm {D}.outTr {D}.digammaActual
theorem gb{t} : Encl (minus d{t}.re logPiBox) (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v {j})) :=
  gb_box d{t}
theorem rs{t} : Encl (gdiv d{t}.im (twoV {j})) (CRALP.GammaEntries.Rs (CRALP.GammaSine.v {j})) :=
  rs_box d{t} (by decide +kernel)
theorem r2s{t} : Encl (r2sBox {j} d{t}) (CRALP.GammaEntries.R2s (CRALP.GammaSine.v {j})) :=
  r2s_box d{t} (by decide +kernel) (by decide +kernel)
'''
    names+=[f"gb{t}",f"rs{t}",f"r2s{t}"]
text=head+body+"\nend CRALP.DigammaBoxes\n\n"+"".join(f"#print axioms CRALP.DigammaBoxes.{n}\n" for n in names)
Path(sys.argv[1]).write_text(text)
print(len(names),"audited declarations")
