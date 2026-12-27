import NativeFormAttachment
import PoleSeries

/-!
# Boxes for 046's energy-matrix entries at the 85 low modes

Each mode j sits in its own parity frame: odd j with e = true, even j with e = false.

* `ai<j>`: a box for `GammaEntries.AI e j`;
* `hssD<j>`: a box for the diagonal entry `NativeFormAttachment.hss046 e j j`;
* `hb<j>`: a box for the mode-pole entry `hb046 e j`;
* `hbbT`, `hbbF`: boxes for the pole-pole entry `hbb046 e`.

The rank-one pole term that `hss046`, `hb046`, `hbb046` remove from the literal entries is
removed symbolically, so it costs no width. Off-diagonal entries are in `EntryPairs`.
-/

namespace CRALP.EntryBoxes

open CRALP.GridTrace CRALP.DirectedInterval CRALP.DirectedEvaluation CRALP.ResolventEnclosure
  CRALP.FrequencyBoxes CRALP.PrimeBoxes CRALP.PoleBoxes CRALP.DigammaBoxes CRALP.PoleConst
  CRALP.PoleSeries

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def twoAinv : Grid := gdiv (point 2) aBox

theorem twoAinv_encl : Encl twoAinv (2 / CRALP.Assembly.a) := by
  have h := gdivSound (pointSound 2) aBox_encl aBox_pos
  rw [show ((2 : ℤ) : ℝ) = 2 by norm_num] at h
  exact h

def gb0B : Grid := minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox

/-! ## AI e j -/

def aiBox (e : Bool) (j : ℕ) (rsB thB : Grid) : Grid :=
  plus (gmul (vBox j) (minus rsB (gmul (negative (sgBox e)) (esBox (vBox j))))) thB

theorem ai_box (e : Bool) {j : ℕ} {rsB thB : Grid} (hrs : Encl rsB (CRALP.GammaEntries.Rs (CRALP.GammaSine.v j)))
    (hth : Encl thB (CRALP.GammaEntries.th j)) : Encl (aiBox e j rsB thB) (CRALP.GammaEntries.AI e j) := by
  have h := plusSound (gmulSound (vBox_encl j) (minusSound hrs
    (gmulSound (negativeSound (sg_encl e)) (es_at j)))) hth
  convert h using 1
  · rfl
  · (unfold CRALP.GammaEntries.AI; try push_cast) <;> ring

/-! ## The diagonal entry -/

def hssDBox (e : Bool) (j : ℕ) (pdB gbB r2B : Grid) : Grid :=
  plus (negative pdB) (minus gbB (gmul (gmul twoAinv (gmul (vBox j) (vBox j)))
    (minus r2B (gmul (negative (sgBox e)) (e2sBox (vBox j))))))

theorem hssD_box (e : Bool) {j : ℕ} {pdB gbB r2B : Grid} (hpd : Encl pdB (CRALP.Assemble.pD j))
    (hgb : Encl gbB (CRALP.Assembly.gammaBracket (CRALP.GammaSine.v j))) (hr2 : Encl r2B (CRALP.GammaEntries.R2s (CRALP.GammaSine.v j))) :
    Encl (hssDBox e j pdB gbB r2B) (CRALP.NativeFormAttachment.hss046 e j j) := by
  have hD : CRALP.NativeFormAttachment.hss046 e j j = CRALP.Assemble.bD e j
      - 2 * CRALP.Entries.sg e * CRALP.GammaEntries.cm e j * CRALP.GammaEntries.cm e j := by
    simp [CRALP.NativeFormAttachment.hss046, CRALP.Assemble.bE]
  have h := plusSound (negativeSound hpd) (minusSound hgb (gmulSound (gmulSound twoAinv_encl
    (gmulSound (vBox_encl j) (vBox_encl j))) (minusSound hr2
      (gmulSound (negativeSound (sg_encl e)) (e2s_at j)))))
  rw [hD]
  convert h using 1
  · rfl
  · (unfold CRALP.Assemble.bD CRALP.Assemble.pD; try push_cast) <;> ring

/-! ## The mode-pole entry -/

def hbBox (e : Bool) (j : ℕ) (cmB pmpB lamB esPB : Grid) : Grid :=
  plus (negative pmpB) (minus (plus (gmul gb0B cmB)
      (gmul lamB (minus cmB (gdiv (pNeg e) (gmul sqA (vBox j))))))
    (gmul (gdiv (gmul (point 2) (vBox j)) sqA) esPB))

theorem hb_box (e : Bool) {j : ℕ} {cmB pmpB lamB esPB : Grid} (hcm : Encl cmB (CRALP.GammaEntries.cm e j))
    (hpmp : Encl pmpB (CRALP.Assemble.pMP e j)) (hlam : Encl lamB (CRALP.PoleGamma.Lam j))
    (hes : Encl esPB (CRALP.PoleGamma.EsP e j)) (hsv : 0 < (gmul sqA (vBox j)).lo) :
    Encl (hbBox e j cmB pmpB lamB esPB) (CRALP.NativeFormAttachment.hb046 e j) := by
  have hD : CRALP.NativeFormAttachment.hb046 e j = CRALP.Assemble.bMP e j
      - 2 * CRALP.Entries.sg e * CRALP.GammaEntries.cm e j * CRALP.PoleGamma.Bm e := by
    simp [CRALP.NativeFormAttachment.hb046, CRALP.Assemble.bE]
  have hsvE := gmulSound sqA_encl (vBox_encl j)
  have h := plusSound (negativeSound hpmp) (minusSound (plusSound (gmulSound gb0 hcm)
      (gmulSound hlam (minusSound hcm (gdivSound (b0_encl e) hsvE ⟨hsv, hi_pos hsvE hsv⟩))))
    (gmulSound (gdivSound (gmulSound (pointSound 2) (vBox_encl j)) sqA_encl sqA_pos) hes))
  rw [hD]
  convert h using 1
  · rfl
  · (unfold CRALP.Assemble.bMP CRALP.Assemble.pMP; try push_cast) <;> ring

/-! ## The pole-pole entry -/

def hbbBox (e : Bool) : Grid :=
  plus (negative (pppBox e)) (plus (plus (gmul gb0B (bmBox e))
    (minus (gmul (point 4) (bmBox e)) (khBox e))) (jtB e))

theorem hbb_box (e : Bool) : Encl (hbbBox e) (CRALP.NativeFormAttachment.hbb046 e) := by
  have hD : CRALP.NativeFormAttachment.hbb046 e = CRALP.Assemble.bPP e
      - 2 * CRALP.Entries.sg e * CRALP.PoleGamma.Bm e * CRALP.PoleGamma.Bm e := by
    simp [CRALP.NativeFormAttachment.hbb046, CRALP.Assemble.bE]
  have h := plusSound (negativeSound (ppp_box e)) (plusSound (plusSound (gmulSound gb0 (bm_encl e))
    (minusSound (gmulSound (pointSound 4) (bm_encl e)) (kh_encl e))) (jt_encl e))
  rw [hD]
  convert h using 1
  · rfl
  · (unfold CRALP.Assemble.bPP CRALP.Assemble.pPP; try push_cast) <;> ring

theorem hbbT : Encl (hbbBox true) (CRALP.NativeFormAttachment.hbb046 true) := hbb_box true
theorem hbbF : Encl (hbbBox false) (CRALP.NativeFormAttachment.hbb046 false) := hbb_box false

/-! ## Per mode -/

noncomputable def rsB001 : Grid := gdiv d001.im (twoV 1)
def thB001 : Grid := thBox CRALP.BulkTrig.J001N2.Sin.out CRALP.BulkTrig.J001N3.Sin.out CRALP.BulkTrig.J001N4.Sin.out CRALP.BulkTrig.J001N5.Sin.out CRALP.BulkTrig.J001N7.Sin.out CRALP.BulkTrig.J001N8.Sin.out CRALP.BulkTrig.J001N9.Sin.out
noncomputable def aiB001 : Grid := aiBox true 1 rsB001 thB001
theorem ai001 : Encl aiB001 (CRALP.GammaEntries.AI true 1) := ai_box true rs001 th001
theorem hssD001 : Encl (hssDBox true 1 (pdBox 1 CRALP.BulkTrig.J001N2.Sin.out CRALP.BulkTrig.J001N3.Sin.out CRALP.BulkTrig.J001N4.Sin.out CRALP.BulkTrig.J001N5.Sin.out CRALP.BulkTrig.J001N7.Sin.out CRALP.BulkTrig.J001N8.Sin.out CRALP.BulkTrig.J001N9.Sin.out CRALP.BulkTrig.J001N2.Cos.out CRALP.BulkTrig.J001N3.Cos.out CRALP.BulkTrig.J001N4.Cos.out CRALP.BulkTrig.J001N5.Cos.out CRALP.BulkTrig.J001N7.Cos.out CRALP.BulkTrig.J001N8.Cos.out CRALP.BulkTrig.J001N9.Cos.out) (minus d001.re logPiBox) (r2sBox 1 d001))
    (CRALP.NativeFormAttachment.hss046 true 1 1) := hssD_box true pd001 gb001 r2s001
theorem hb001 : Encl (hbBox true 1 (cmBox true 1) (pmpBox true 1 CRALP.BulkTrig.J001N2.Cos.out CRALP.BulkTrig.J001N3.Cos.out CRALP.BulkTrig.J001N4.Cos.out CRALP.BulkTrig.J001N5.Cos.out CRALP.BulkTrig.J001N7.Cos.out CRALP.BulkTrig.J001N8.Cos.out CRALP.BulkTrig.J001N9.Cos.out CRALP.BulkTrig.J001N2.Sin.out CRALP.BulkTrig.J001N3.Sin.out CRALP.BulkTrig.J001N4.Sin.out CRALP.BulkTrig.J001N5.Sin.out CRALP.BulkTrig.J001N7.Sin.out CRALP.BulkTrig.J001N8.Sin.out CRALP.BulkTrig.J001N9.Sin.out) lamBox001
    (esB true 1 (gdiv d001.im (twoV 1)) lamBox001)) (CRALP.NativeFormAttachment.hb046 true 1) :=
  hb_box true cmT001 pmpT001 lam001 esT001 (by decide +kernel)
noncomputable def rsB002 : Grid := gdiv d002.im (twoV 2)
def thB002 : Grid := thBox CRALP.BulkTrig.J002N2.Sin.out CRALP.BulkTrig.J002N3.Sin.out CRALP.BulkTrig.J002N4.Sin.out CRALP.BulkTrig.J002N5.Sin.out CRALP.BulkTrig.J002N7.Sin.out CRALP.BulkTrig.J002N8.Sin.out CRALP.BulkTrig.J002N9.Sin.out
noncomputable def aiB002 : Grid := aiBox false 2 rsB002 thB002
theorem ai002 : Encl aiB002 (CRALP.GammaEntries.AI false 2) := ai_box false rs002 th002
theorem hssD002 : Encl (hssDBox false 2 (pdBox 2 CRALP.BulkTrig.J002N2.Sin.out CRALP.BulkTrig.J002N3.Sin.out CRALP.BulkTrig.J002N4.Sin.out CRALP.BulkTrig.J002N5.Sin.out CRALP.BulkTrig.J002N7.Sin.out CRALP.BulkTrig.J002N8.Sin.out CRALP.BulkTrig.J002N9.Sin.out CRALP.BulkTrig.J002N2.Cos.out CRALP.BulkTrig.J002N3.Cos.out CRALP.BulkTrig.J002N4.Cos.out CRALP.BulkTrig.J002N5.Cos.out CRALP.BulkTrig.J002N7.Cos.out CRALP.BulkTrig.J002N8.Cos.out CRALP.BulkTrig.J002N9.Cos.out) (minus d002.re logPiBox) (r2sBox 2 d002))
    (CRALP.NativeFormAttachment.hss046 false 2 2) := hssD_box false pd002 gb002 r2s002
theorem hb002 : Encl (hbBox false 2 (cmBox false 2) (pmpBox false 2 CRALP.BulkTrig.J002N2.Cos.out CRALP.BulkTrig.J002N3.Cos.out CRALP.BulkTrig.J002N4.Cos.out CRALP.BulkTrig.J002N5.Cos.out CRALP.BulkTrig.J002N7.Cos.out CRALP.BulkTrig.J002N8.Cos.out CRALP.BulkTrig.J002N9.Cos.out CRALP.BulkTrig.J002N2.Sin.out CRALP.BulkTrig.J002N3.Sin.out CRALP.BulkTrig.J002N4.Sin.out CRALP.BulkTrig.J002N5.Sin.out CRALP.BulkTrig.J002N7.Sin.out CRALP.BulkTrig.J002N8.Sin.out CRALP.BulkTrig.J002N9.Sin.out) lamBox002
    (esB false 2 (gdiv d002.im (twoV 2)) lamBox002)) (CRALP.NativeFormAttachment.hb046 false 2) :=
  hb_box false cmF002 pmpF002 lam002 esF002 (by decide +kernel)
noncomputable def rsB003 : Grid := gdiv d003.im (twoV 3)
def thB003 : Grid := thBox CRALP.BulkTrig.J003N2.Sin.out CRALP.BulkTrig.J003N3.Sin.out CRALP.BulkTrig.J003N4.Sin.out CRALP.BulkTrig.J003N5.Sin.out CRALP.BulkTrig.J003N7.Sin.out CRALP.BulkTrig.J003N8.Sin.out CRALP.BulkTrig.J003N9.Sin.out
noncomputable def aiB003 : Grid := aiBox true 3 rsB003 thB003
theorem ai003 : Encl aiB003 (CRALP.GammaEntries.AI true 3) := ai_box true rs003 th003
theorem hssD003 : Encl (hssDBox true 3 (pdBox 3 CRALP.BulkTrig.J003N2.Sin.out CRALP.BulkTrig.J003N3.Sin.out CRALP.BulkTrig.J003N4.Sin.out CRALP.BulkTrig.J003N5.Sin.out CRALP.BulkTrig.J003N7.Sin.out CRALP.BulkTrig.J003N8.Sin.out CRALP.BulkTrig.J003N9.Sin.out CRALP.BulkTrig.J003N2.Cos.out CRALP.BulkTrig.J003N3.Cos.out CRALP.BulkTrig.J003N4.Cos.out CRALP.BulkTrig.J003N5.Cos.out CRALP.BulkTrig.J003N7.Cos.out CRALP.BulkTrig.J003N8.Cos.out CRALP.BulkTrig.J003N9.Cos.out) (minus d003.re logPiBox) (r2sBox 3 d003))
    (CRALP.NativeFormAttachment.hss046 true 3 3) := hssD_box true pd003 gb003 r2s003
theorem hb003 : Encl (hbBox true 3 (cmBox true 3) (pmpBox true 3 CRALP.BulkTrig.J003N2.Cos.out CRALP.BulkTrig.J003N3.Cos.out CRALP.BulkTrig.J003N4.Cos.out CRALP.BulkTrig.J003N5.Cos.out CRALP.BulkTrig.J003N7.Cos.out CRALP.BulkTrig.J003N8.Cos.out CRALP.BulkTrig.J003N9.Cos.out CRALP.BulkTrig.J003N2.Sin.out CRALP.BulkTrig.J003N3.Sin.out CRALP.BulkTrig.J003N4.Sin.out CRALP.BulkTrig.J003N5.Sin.out CRALP.BulkTrig.J003N7.Sin.out CRALP.BulkTrig.J003N8.Sin.out CRALP.BulkTrig.J003N9.Sin.out) lamBox003
    (esB true 3 (gdiv d003.im (twoV 3)) lamBox003)) (CRALP.NativeFormAttachment.hb046 true 3) :=
  hb_box true cmT003 pmpT003 lam003 esT003 (by decide +kernel)
noncomputable def rsB004 : Grid := gdiv d004.im (twoV 4)
def thB004 : Grid := thBox CRALP.BulkTrig.J004N2.Sin.out CRALP.BulkTrig.J004N3.Sin.out CRALP.BulkTrig.J004N4.Sin.out CRALP.BulkTrig.J004N5.Sin.out CRALP.BulkTrig.J004N7.Sin.out CRALP.BulkTrig.J004N8.Sin.out CRALP.BulkTrig.J004N9.Sin.out
noncomputable def aiB004 : Grid := aiBox false 4 rsB004 thB004
theorem ai004 : Encl aiB004 (CRALP.GammaEntries.AI false 4) := ai_box false rs004 th004
theorem hssD004 : Encl (hssDBox false 4 (pdBox 4 CRALP.BulkTrig.J004N2.Sin.out CRALP.BulkTrig.J004N3.Sin.out CRALP.BulkTrig.J004N4.Sin.out CRALP.BulkTrig.J004N5.Sin.out CRALP.BulkTrig.J004N7.Sin.out CRALP.BulkTrig.J004N8.Sin.out CRALP.BulkTrig.J004N9.Sin.out CRALP.BulkTrig.J004N2.Cos.out CRALP.BulkTrig.J004N3.Cos.out CRALP.BulkTrig.J004N4.Cos.out CRALP.BulkTrig.J004N5.Cos.out CRALP.BulkTrig.J004N7.Cos.out CRALP.BulkTrig.J004N8.Cos.out CRALP.BulkTrig.J004N9.Cos.out) (minus d004.re logPiBox) (r2sBox 4 d004))
    (CRALP.NativeFormAttachment.hss046 false 4 4) := hssD_box false pd004 gb004 r2s004
theorem hb004 : Encl (hbBox false 4 (cmBox false 4) (pmpBox false 4 CRALP.BulkTrig.J004N2.Cos.out CRALP.BulkTrig.J004N3.Cos.out CRALP.BulkTrig.J004N4.Cos.out CRALP.BulkTrig.J004N5.Cos.out CRALP.BulkTrig.J004N7.Cos.out CRALP.BulkTrig.J004N8.Cos.out CRALP.BulkTrig.J004N9.Cos.out CRALP.BulkTrig.J004N2.Sin.out CRALP.BulkTrig.J004N3.Sin.out CRALP.BulkTrig.J004N4.Sin.out CRALP.BulkTrig.J004N5.Sin.out CRALP.BulkTrig.J004N7.Sin.out CRALP.BulkTrig.J004N8.Sin.out CRALP.BulkTrig.J004N9.Sin.out) lamBox004
    (esB false 4 (gdiv d004.im (twoV 4)) lamBox004)) (CRALP.NativeFormAttachment.hb046 false 4) :=
  hb_box false cmF004 pmpF004 lam004 esF004 (by decide +kernel)
noncomputable def rsB005 : Grid := gdiv d005.im (twoV 5)
def thB005 : Grid := thBox CRALP.BulkTrig.J005N2.Sin.out CRALP.BulkTrig.J005N3.Sin.out CRALP.BulkTrig.J005N4.Sin.out CRALP.BulkTrig.J005N5.Sin.out CRALP.BulkTrig.J005N7.Sin.out CRALP.BulkTrig.J005N8.Sin.out CRALP.BulkTrig.J005N9.Sin.out
noncomputable def aiB005 : Grid := aiBox true 5 rsB005 thB005
theorem ai005 : Encl aiB005 (CRALP.GammaEntries.AI true 5) := ai_box true rs005 th005
theorem hssD005 : Encl (hssDBox true 5 (pdBox 5 CRALP.BulkTrig.J005N2.Sin.out CRALP.BulkTrig.J005N3.Sin.out CRALP.BulkTrig.J005N4.Sin.out CRALP.BulkTrig.J005N5.Sin.out CRALP.BulkTrig.J005N7.Sin.out CRALP.BulkTrig.J005N8.Sin.out CRALP.BulkTrig.J005N9.Sin.out CRALP.BulkTrig.J005N2.Cos.out CRALP.BulkTrig.J005N3.Cos.out CRALP.BulkTrig.J005N4.Cos.out CRALP.BulkTrig.J005N5.Cos.out CRALP.BulkTrig.J005N7.Cos.out CRALP.BulkTrig.J005N8.Cos.out CRALP.BulkTrig.J005N9.Cos.out) (minus d005.re logPiBox) (r2sBox 5 d005))
    (CRALP.NativeFormAttachment.hss046 true 5 5) := hssD_box true pd005 gb005 r2s005
theorem hb005 : Encl (hbBox true 5 (cmBox true 5) (pmpBox true 5 CRALP.BulkTrig.J005N2.Cos.out CRALP.BulkTrig.J005N3.Cos.out CRALP.BulkTrig.J005N4.Cos.out CRALP.BulkTrig.J005N5.Cos.out CRALP.BulkTrig.J005N7.Cos.out CRALP.BulkTrig.J005N8.Cos.out CRALP.BulkTrig.J005N9.Cos.out CRALP.BulkTrig.J005N2.Sin.out CRALP.BulkTrig.J005N3.Sin.out CRALP.BulkTrig.J005N4.Sin.out CRALP.BulkTrig.J005N5.Sin.out CRALP.BulkTrig.J005N7.Sin.out CRALP.BulkTrig.J005N8.Sin.out CRALP.BulkTrig.J005N9.Sin.out) lamBox005
    (esB true 5 (gdiv d005.im (twoV 5)) lamBox005)) (CRALP.NativeFormAttachment.hb046 true 5) :=
  hb_box true cmT005 pmpT005 lam005 esT005 (by decide +kernel)
noncomputable def rsB006 : Grid := gdiv d006.im (twoV 6)
def thB006 : Grid := thBox CRALP.BulkTrig.J006N2.Sin.out CRALP.BulkTrig.J006N3.Sin.out CRALP.BulkTrig.J006N4.Sin.out CRALP.BulkTrig.J006N5.Sin.out CRALP.BulkTrig.J006N7.Sin.out CRALP.BulkTrig.J006N8.Sin.out CRALP.BulkTrig.J006N9.Sin.out
noncomputable def aiB006 : Grid := aiBox false 6 rsB006 thB006
theorem ai006 : Encl aiB006 (CRALP.GammaEntries.AI false 6) := ai_box false rs006 th006
theorem hssD006 : Encl (hssDBox false 6 (pdBox 6 CRALP.BulkTrig.J006N2.Sin.out CRALP.BulkTrig.J006N3.Sin.out CRALP.BulkTrig.J006N4.Sin.out CRALP.BulkTrig.J006N5.Sin.out CRALP.BulkTrig.J006N7.Sin.out CRALP.BulkTrig.J006N8.Sin.out CRALP.BulkTrig.J006N9.Sin.out CRALP.BulkTrig.J006N2.Cos.out CRALP.BulkTrig.J006N3.Cos.out CRALP.BulkTrig.J006N4.Cos.out CRALP.BulkTrig.J006N5.Cos.out CRALP.BulkTrig.J006N7.Cos.out CRALP.BulkTrig.J006N8.Cos.out CRALP.BulkTrig.J006N9.Cos.out) (minus d006.re logPiBox) (r2sBox 6 d006))
    (CRALP.NativeFormAttachment.hss046 false 6 6) := hssD_box false pd006 gb006 r2s006
theorem hb006 : Encl (hbBox false 6 (cmBox false 6) (pmpBox false 6 CRALP.BulkTrig.J006N2.Cos.out CRALP.BulkTrig.J006N3.Cos.out CRALP.BulkTrig.J006N4.Cos.out CRALP.BulkTrig.J006N5.Cos.out CRALP.BulkTrig.J006N7.Cos.out CRALP.BulkTrig.J006N8.Cos.out CRALP.BulkTrig.J006N9.Cos.out CRALP.BulkTrig.J006N2.Sin.out CRALP.BulkTrig.J006N3.Sin.out CRALP.BulkTrig.J006N4.Sin.out CRALP.BulkTrig.J006N5.Sin.out CRALP.BulkTrig.J006N7.Sin.out CRALP.BulkTrig.J006N8.Sin.out CRALP.BulkTrig.J006N9.Sin.out) lamBox006
    (esB false 6 (gdiv d006.im (twoV 6)) lamBox006)) (CRALP.NativeFormAttachment.hb046 false 6) :=
  hb_box false cmF006 pmpF006 lam006 esF006 (by decide +kernel)
noncomputable def rsB007 : Grid := gdiv d007.im (twoV 7)
def thB007 : Grid := thBox CRALP.BulkTrig.J007N2.Sin.out CRALP.BulkTrig.J007N3.Sin.out CRALP.BulkTrig.J007N4.Sin.out CRALP.BulkTrig.J007N5.Sin.out CRALP.BulkTrig.J007N7.Sin.out CRALP.BulkTrig.J007N8.Sin.out CRALP.BulkTrig.J007N9.Sin.out
noncomputable def aiB007 : Grid := aiBox true 7 rsB007 thB007
theorem ai007 : Encl aiB007 (CRALP.GammaEntries.AI true 7) := ai_box true rs007 th007
theorem hssD007 : Encl (hssDBox true 7 (pdBox 7 CRALP.BulkTrig.J007N2.Sin.out CRALP.BulkTrig.J007N3.Sin.out CRALP.BulkTrig.J007N4.Sin.out CRALP.BulkTrig.J007N5.Sin.out CRALP.BulkTrig.J007N7.Sin.out CRALP.BulkTrig.J007N8.Sin.out CRALP.BulkTrig.J007N9.Sin.out CRALP.BulkTrig.J007N2.Cos.out CRALP.BulkTrig.J007N3.Cos.out CRALP.BulkTrig.J007N4.Cos.out CRALP.BulkTrig.J007N5.Cos.out CRALP.BulkTrig.J007N7.Cos.out CRALP.BulkTrig.J007N8.Cos.out CRALP.BulkTrig.J007N9.Cos.out) (minus d007.re logPiBox) (r2sBox 7 d007))
    (CRALP.NativeFormAttachment.hss046 true 7 7) := hssD_box true pd007 gb007 r2s007
theorem hb007 : Encl (hbBox true 7 (cmBox true 7) (pmpBox true 7 CRALP.BulkTrig.J007N2.Cos.out CRALP.BulkTrig.J007N3.Cos.out CRALP.BulkTrig.J007N4.Cos.out CRALP.BulkTrig.J007N5.Cos.out CRALP.BulkTrig.J007N7.Cos.out CRALP.BulkTrig.J007N8.Cos.out CRALP.BulkTrig.J007N9.Cos.out CRALP.BulkTrig.J007N2.Sin.out CRALP.BulkTrig.J007N3.Sin.out CRALP.BulkTrig.J007N4.Sin.out CRALP.BulkTrig.J007N5.Sin.out CRALP.BulkTrig.J007N7.Sin.out CRALP.BulkTrig.J007N8.Sin.out CRALP.BulkTrig.J007N9.Sin.out) lamBox007
    (esB true 7 (gdiv d007.im (twoV 7)) lamBox007)) (CRALP.NativeFormAttachment.hb046 true 7) :=
  hb_box true cmT007 pmpT007 lam007 esT007 (by decide +kernel)
noncomputable def rsB008 : Grid := gdiv d008.im (twoV 8)
def thB008 : Grid := thBox CRALP.BulkTrig.J008N2.Sin.out CRALP.BulkTrig.J008N3.Sin.out CRALP.BulkTrig.J008N4.Sin.out CRALP.BulkTrig.J008N5.Sin.out CRALP.BulkTrig.J008N7.Sin.out CRALP.BulkTrig.J008N8.Sin.out CRALP.BulkTrig.J008N9.Sin.out
noncomputable def aiB008 : Grid := aiBox false 8 rsB008 thB008
theorem ai008 : Encl aiB008 (CRALP.GammaEntries.AI false 8) := ai_box false rs008 th008
theorem hssD008 : Encl (hssDBox false 8 (pdBox 8 CRALP.BulkTrig.J008N2.Sin.out CRALP.BulkTrig.J008N3.Sin.out CRALP.BulkTrig.J008N4.Sin.out CRALP.BulkTrig.J008N5.Sin.out CRALP.BulkTrig.J008N7.Sin.out CRALP.BulkTrig.J008N8.Sin.out CRALP.BulkTrig.J008N9.Sin.out CRALP.BulkTrig.J008N2.Cos.out CRALP.BulkTrig.J008N3.Cos.out CRALP.BulkTrig.J008N4.Cos.out CRALP.BulkTrig.J008N5.Cos.out CRALP.BulkTrig.J008N7.Cos.out CRALP.BulkTrig.J008N8.Cos.out CRALP.BulkTrig.J008N9.Cos.out) (minus d008.re logPiBox) (r2sBox 8 d008))
    (CRALP.NativeFormAttachment.hss046 false 8 8) := hssD_box false pd008 gb008 r2s008
theorem hb008 : Encl (hbBox false 8 (cmBox false 8) (pmpBox false 8 CRALP.BulkTrig.J008N2.Cos.out CRALP.BulkTrig.J008N3.Cos.out CRALP.BulkTrig.J008N4.Cos.out CRALP.BulkTrig.J008N5.Cos.out CRALP.BulkTrig.J008N7.Cos.out CRALP.BulkTrig.J008N8.Cos.out CRALP.BulkTrig.J008N9.Cos.out CRALP.BulkTrig.J008N2.Sin.out CRALP.BulkTrig.J008N3.Sin.out CRALP.BulkTrig.J008N4.Sin.out CRALP.BulkTrig.J008N5.Sin.out CRALP.BulkTrig.J008N7.Sin.out CRALP.BulkTrig.J008N8.Sin.out CRALP.BulkTrig.J008N9.Sin.out) lamBox008
    (esB false 8 (gdiv d008.im (twoV 8)) lamBox008)) (CRALP.NativeFormAttachment.hb046 false 8) :=
  hb_box false cmF008 pmpF008 lam008 esF008 (by decide +kernel)
noncomputable def rsB009 : Grid := gdiv d009.im (twoV 9)
def thB009 : Grid := thBox CRALP.BulkTrig.J009N2.Sin.out CRALP.BulkTrig.J009N3.Sin.out CRALP.BulkTrig.J009N4.Sin.out CRALP.BulkTrig.J009N5.Sin.out CRALP.BulkTrig.J009N7.Sin.out CRALP.BulkTrig.J009N8.Sin.out CRALP.BulkTrig.J009N9.Sin.out
noncomputable def aiB009 : Grid := aiBox true 9 rsB009 thB009
theorem ai009 : Encl aiB009 (CRALP.GammaEntries.AI true 9) := ai_box true rs009 th009
theorem hssD009 : Encl (hssDBox true 9 (pdBox 9 CRALP.BulkTrig.J009N2.Sin.out CRALP.BulkTrig.J009N3.Sin.out CRALP.BulkTrig.J009N4.Sin.out CRALP.BulkTrig.J009N5.Sin.out CRALP.BulkTrig.J009N7.Sin.out CRALP.BulkTrig.J009N8.Sin.out CRALP.BulkTrig.J009N9.Sin.out CRALP.BulkTrig.J009N2.Cos.out CRALP.BulkTrig.J009N3.Cos.out CRALP.BulkTrig.J009N4.Cos.out CRALP.BulkTrig.J009N5.Cos.out CRALP.BulkTrig.J009N7.Cos.out CRALP.BulkTrig.J009N8.Cos.out CRALP.BulkTrig.J009N9.Cos.out) (minus d009.re logPiBox) (r2sBox 9 d009))
    (CRALP.NativeFormAttachment.hss046 true 9 9) := hssD_box true pd009 gb009 r2s009
theorem hb009 : Encl (hbBox true 9 (cmBox true 9) (pmpBox true 9 CRALP.BulkTrig.J009N2.Cos.out CRALP.BulkTrig.J009N3.Cos.out CRALP.BulkTrig.J009N4.Cos.out CRALP.BulkTrig.J009N5.Cos.out CRALP.BulkTrig.J009N7.Cos.out CRALP.BulkTrig.J009N8.Cos.out CRALP.BulkTrig.J009N9.Cos.out CRALP.BulkTrig.J009N2.Sin.out CRALP.BulkTrig.J009N3.Sin.out CRALP.BulkTrig.J009N4.Sin.out CRALP.BulkTrig.J009N5.Sin.out CRALP.BulkTrig.J009N7.Sin.out CRALP.BulkTrig.J009N8.Sin.out CRALP.BulkTrig.J009N9.Sin.out) lamBox009
    (esB true 9 (gdiv d009.im (twoV 9)) lamBox009)) (CRALP.NativeFormAttachment.hb046 true 9) :=
  hb_box true cmT009 pmpT009 lam009 esT009 (by decide +kernel)
noncomputable def rsB010 : Grid := gdiv d010.im (twoV 10)
def thB010 : Grid := thBox CRALP.BulkTrig.J010N2.Sin.out CRALP.BulkTrig.J010N3.Sin.out CRALP.BulkTrig.J010N4.Sin.out CRALP.BulkTrig.J010N5.Sin.out CRALP.BulkTrig.J010N7.Sin.out CRALP.BulkTrig.J010N8.Sin.out CRALP.BulkTrig.J010N9.Sin.out
noncomputable def aiB010 : Grid := aiBox false 10 rsB010 thB010
theorem ai010 : Encl aiB010 (CRALP.GammaEntries.AI false 10) := ai_box false rs010 th010
theorem hssD010 : Encl (hssDBox false 10 (pdBox 10 CRALP.BulkTrig.J010N2.Sin.out CRALP.BulkTrig.J010N3.Sin.out CRALP.BulkTrig.J010N4.Sin.out CRALP.BulkTrig.J010N5.Sin.out CRALP.BulkTrig.J010N7.Sin.out CRALP.BulkTrig.J010N8.Sin.out CRALP.BulkTrig.J010N9.Sin.out CRALP.BulkTrig.J010N2.Cos.out CRALP.BulkTrig.J010N3.Cos.out CRALP.BulkTrig.J010N4.Cos.out CRALP.BulkTrig.J010N5.Cos.out CRALP.BulkTrig.J010N7.Cos.out CRALP.BulkTrig.J010N8.Cos.out CRALP.BulkTrig.J010N9.Cos.out) (minus d010.re logPiBox) (r2sBox 10 d010))
    (CRALP.NativeFormAttachment.hss046 false 10 10) := hssD_box false pd010 gb010 r2s010
theorem hb010 : Encl (hbBox false 10 (cmBox false 10) (pmpBox false 10 CRALP.BulkTrig.J010N2.Cos.out CRALP.BulkTrig.J010N3.Cos.out CRALP.BulkTrig.J010N4.Cos.out CRALP.BulkTrig.J010N5.Cos.out CRALP.BulkTrig.J010N7.Cos.out CRALP.BulkTrig.J010N8.Cos.out CRALP.BulkTrig.J010N9.Cos.out CRALP.BulkTrig.J010N2.Sin.out CRALP.BulkTrig.J010N3.Sin.out CRALP.BulkTrig.J010N4.Sin.out CRALP.BulkTrig.J010N5.Sin.out CRALP.BulkTrig.J010N7.Sin.out CRALP.BulkTrig.J010N8.Sin.out CRALP.BulkTrig.J010N9.Sin.out) lamBox010
    (esB false 10 (gdiv d010.im (twoV 10)) lamBox010)) (CRALP.NativeFormAttachment.hb046 false 10) :=
  hb_box false cmF010 pmpF010 lam010 esF010 (by decide +kernel)
noncomputable def rsB011 : Grid := gdiv d011.im (twoV 11)
def thB011 : Grid := thBox CRALP.BulkTrig.J011N2.Sin.out CRALP.BulkTrig.J011N3.Sin.out CRALP.BulkTrig.J011N4.Sin.out CRALP.BulkTrig.J011N5.Sin.out CRALP.BulkTrig.J011N7.Sin.out CRALP.BulkTrig.J011N8.Sin.out CRALP.BulkTrig.J011N9.Sin.out
noncomputable def aiB011 : Grid := aiBox true 11 rsB011 thB011
theorem ai011 : Encl aiB011 (CRALP.GammaEntries.AI true 11) := ai_box true rs011 th011
theorem hssD011 : Encl (hssDBox true 11 (pdBox 11 CRALP.BulkTrig.J011N2.Sin.out CRALP.BulkTrig.J011N3.Sin.out CRALP.BulkTrig.J011N4.Sin.out CRALP.BulkTrig.J011N5.Sin.out CRALP.BulkTrig.J011N7.Sin.out CRALP.BulkTrig.J011N8.Sin.out CRALP.BulkTrig.J011N9.Sin.out CRALP.BulkTrig.J011N2.Cos.out CRALP.BulkTrig.J011N3.Cos.out CRALP.BulkTrig.J011N4.Cos.out CRALP.BulkTrig.J011N5.Cos.out CRALP.BulkTrig.J011N7.Cos.out CRALP.BulkTrig.J011N8.Cos.out CRALP.BulkTrig.J011N9.Cos.out) (minus d011.re logPiBox) (r2sBox 11 d011))
    (CRALP.NativeFormAttachment.hss046 true 11 11) := hssD_box true pd011 gb011 r2s011
theorem hb011 : Encl (hbBox true 11 (cmBox true 11) (pmpBox true 11 CRALP.BulkTrig.J011N2.Cos.out CRALP.BulkTrig.J011N3.Cos.out CRALP.BulkTrig.J011N4.Cos.out CRALP.BulkTrig.J011N5.Cos.out CRALP.BulkTrig.J011N7.Cos.out CRALP.BulkTrig.J011N8.Cos.out CRALP.BulkTrig.J011N9.Cos.out CRALP.BulkTrig.J011N2.Sin.out CRALP.BulkTrig.J011N3.Sin.out CRALP.BulkTrig.J011N4.Sin.out CRALP.BulkTrig.J011N5.Sin.out CRALP.BulkTrig.J011N7.Sin.out CRALP.BulkTrig.J011N8.Sin.out CRALP.BulkTrig.J011N9.Sin.out) lamBox011
    (esB true 11 (gdiv d011.im (twoV 11)) lamBox011)) (CRALP.NativeFormAttachment.hb046 true 11) :=
  hb_box true cmT011 pmpT011 lam011 esT011 (by decide +kernel)
noncomputable def rsB012 : Grid := gdiv d012.im (twoV 12)
def thB012 : Grid := thBox CRALP.BulkTrig.J012N2.Sin.out CRALP.BulkTrig.J012N3.Sin.out CRALP.BulkTrig.J012N4.Sin.out CRALP.BulkTrig.J012N5.Sin.out CRALP.BulkTrig.J012N7.Sin.out CRALP.BulkTrig.J012N8.Sin.out CRALP.BulkTrig.J012N9.Sin.out
noncomputable def aiB012 : Grid := aiBox false 12 rsB012 thB012
theorem ai012 : Encl aiB012 (CRALP.GammaEntries.AI false 12) := ai_box false rs012 th012
theorem hssD012 : Encl (hssDBox false 12 (pdBox 12 CRALP.BulkTrig.J012N2.Sin.out CRALP.BulkTrig.J012N3.Sin.out CRALP.BulkTrig.J012N4.Sin.out CRALP.BulkTrig.J012N5.Sin.out CRALP.BulkTrig.J012N7.Sin.out CRALP.BulkTrig.J012N8.Sin.out CRALP.BulkTrig.J012N9.Sin.out CRALP.BulkTrig.J012N2.Cos.out CRALP.BulkTrig.J012N3.Cos.out CRALP.BulkTrig.J012N4.Cos.out CRALP.BulkTrig.J012N5.Cos.out CRALP.BulkTrig.J012N7.Cos.out CRALP.BulkTrig.J012N8.Cos.out CRALP.BulkTrig.J012N9.Cos.out) (minus d012.re logPiBox) (r2sBox 12 d012))
    (CRALP.NativeFormAttachment.hss046 false 12 12) := hssD_box false pd012 gb012 r2s012
theorem hb012 : Encl (hbBox false 12 (cmBox false 12) (pmpBox false 12 CRALP.BulkTrig.J012N2.Cos.out CRALP.BulkTrig.J012N3.Cos.out CRALP.BulkTrig.J012N4.Cos.out CRALP.BulkTrig.J012N5.Cos.out CRALP.BulkTrig.J012N7.Cos.out CRALP.BulkTrig.J012N8.Cos.out CRALP.BulkTrig.J012N9.Cos.out CRALP.BulkTrig.J012N2.Sin.out CRALP.BulkTrig.J012N3.Sin.out CRALP.BulkTrig.J012N4.Sin.out CRALP.BulkTrig.J012N5.Sin.out CRALP.BulkTrig.J012N7.Sin.out CRALP.BulkTrig.J012N8.Sin.out CRALP.BulkTrig.J012N9.Sin.out) lamBox012
    (esB false 12 (gdiv d012.im (twoV 12)) lamBox012)) (CRALP.NativeFormAttachment.hb046 false 12) :=
  hb_box false cmF012 pmpF012 lam012 esF012 (by decide +kernel)
noncomputable def rsB013 : Grid := gdiv d013.im (twoV 13)
def thB013 : Grid := thBox CRALP.BulkTrig.J013N2.Sin.out CRALP.BulkTrig.J013N3.Sin.out CRALP.BulkTrig.J013N4.Sin.out CRALP.BulkTrig.J013N5.Sin.out CRALP.BulkTrig.J013N7.Sin.out CRALP.BulkTrig.J013N8.Sin.out CRALP.BulkTrig.J013N9.Sin.out
noncomputable def aiB013 : Grid := aiBox true 13 rsB013 thB013
theorem ai013 : Encl aiB013 (CRALP.GammaEntries.AI true 13) := ai_box true rs013 th013
theorem hssD013 : Encl (hssDBox true 13 (pdBox 13 CRALP.BulkTrig.J013N2.Sin.out CRALP.BulkTrig.J013N3.Sin.out CRALP.BulkTrig.J013N4.Sin.out CRALP.BulkTrig.J013N5.Sin.out CRALP.BulkTrig.J013N7.Sin.out CRALP.BulkTrig.J013N8.Sin.out CRALP.BulkTrig.J013N9.Sin.out CRALP.BulkTrig.J013N2.Cos.out CRALP.BulkTrig.J013N3.Cos.out CRALP.BulkTrig.J013N4.Cos.out CRALP.BulkTrig.J013N5.Cos.out CRALP.BulkTrig.J013N7.Cos.out CRALP.BulkTrig.J013N8.Cos.out CRALP.BulkTrig.J013N9.Cos.out) (minus d013.re logPiBox) (r2sBox 13 d013))
    (CRALP.NativeFormAttachment.hss046 true 13 13) := hssD_box true pd013 gb013 r2s013
theorem hb013 : Encl (hbBox true 13 (cmBox true 13) (pmpBox true 13 CRALP.BulkTrig.J013N2.Cos.out CRALP.BulkTrig.J013N3.Cos.out CRALP.BulkTrig.J013N4.Cos.out CRALP.BulkTrig.J013N5.Cos.out CRALP.BulkTrig.J013N7.Cos.out CRALP.BulkTrig.J013N8.Cos.out CRALP.BulkTrig.J013N9.Cos.out CRALP.BulkTrig.J013N2.Sin.out CRALP.BulkTrig.J013N3.Sin.out CRALP.BulkTrig.J013N4.Sin.out CRALP.BulkTrig.J013N5.Sin.out CRALP.BulkTrig.J013N7.Sin.out CRALP.BulkTrig.J013N8.Sin.out CRALP.BulkTrig.J013N9.Sin.out) lamBox013
    (esB true 13 (gdiv d013.im (twoV 13)) lamBox013)) (CRALP.NativeFormAttachment.hb046 true 13) :=
  hb_box true cmT013 pmpT013 lam013 esT013 (by decide +kernel)
noncomputable def rsB014 : Grid := gdiv d014.im (twoV 14)
def thB014 : Grid := thBox CRALP.BulkTrig.J014N2.Sin.out CRALP.BulkTrig.J014N3.Sin.out CRALP.BulkTrig.J014N4.Sin.out CRALP.BulkTrig.J014N5.Sin.out CRALP.BulkTrig.J014N7.Sin.out CRALP.BulkTrig.J014N8.Sin.out CRALP.BulkTrig.J014N9.Sin.out
noncomputable def aiB014 : Grid := aiBox false 14 rsB014 thB014
theorem ai014 : Encl aiB014 (CRALP.GammaEntries.AI false 14) := ai_box false rs014 th014
theorem hssD014 : Encl (hssDBox false 14 (pdBox 14 CRALP.BulkTrig.J014N2.Sin.out CRALP.BulkTrig.J014N3.Sin.out CRALP.BulkTrig.J014N4.Sin.out CRALP.BulkTrig.J014N5.Sin.out CRALP.BulkTrig.J014N7.Sin.out CRALP.BulkTrig.J014N8.Sin.out CRALP.BulkTrig.J014N9.Sin.out CRALP.BulkTrig.J014N2.Cos.out CRALP.BulkTrig.J014N3.Cos.out CRALP.BulkTrig.J014N4.Cos.out CRALP.BulkTrig.J014N5.Cos.out CRALP.BulkTrig.J014N7.Cos.out CRALP.BulkTrig.J014N8.Cos.out CRALP.BulkTrig.J014N9.Cos.out) (minus d014.re logPiBox) (r2sBox 14 d014))
    (CRALP.NativeFormAttachment.hss046 false 14 14) := hssD_box false pd014 gb014 r2s014
theorem hb014 : Encl (hbBox false 14 (cmBox false 14) (pmpBox false 14 CRALP.BulkTrig.J014N2.Cos.out CRALP.BulkTrig.J014N3.Cos.out CRALP.BulkTrig.J014N4.Cos.out CRALP.BulkTrig.J014N5.Cos.out CRALP.BulkTrig.J014N7.Cos.out CRALP.BulkTrig.J014N8.Cos.out CRALP.BulkTrig.J014N9.Cos.out CRALP.BulkTrig.J014N2.Sin.out CRALP.BulkTrig.J014N3.Sin.out CRALP.BulkTrig.J014N4.Sin.out CRALP.BulkTrig.J014N5.Sin.out CRALP.BulkTrig.J014N7.Sin.out CRALP.BulkTrig.J014N8.Sin.out CRALP.BulkTrig.J014N9.Sin.out) lamBox014
    (esB false 14 (gdiv d014.im (twoV 14)) lamBox014)) (CRALP.NativeFormAttachment.hb046 false 14) :=
  hb_box false cmF014 pmpF014 lam014 esF014 (by decide +kernel)
noncomputable def rsB015 : Grid := gdiv d015.im (twoV 15)
def thB015 : Grid := thBox CRALP.BulkTrig.J015N2.Sin.out CRALP.BulkTrig.J015N3.Sin.out CRALP.BulkTrig.J015N4.Sin.out CRALP.BulkTrig.J015N5.Sin.out CRALP.BulkTrig.J015N7.Sin.out CRALP.BulkTrig.J015N8.Sin.out CRALP.BulkTrig.J015N9.Sin.out
noncomputable def aiB015 : Grid := aiBox true 15 rsB015 thB015
theorem ai015 : Encl aiB015 (CRALP.GammaEntries.AI true 15) := ai_box true rs015 th015
theorem hssD015 : Encl (hssDBox true 15 (pdBox 15 CRALP.BulkTrig.J015N2.Sin.out CRALP.BulkTrig.J015N3.Sin.out CRALP.BulkTrig.J015N4.Sin.out CRALP.BulkTrig.J015N5.Sin.out CRALP.BulkTrig.J015N7.Sin.out CRALP.BulkTrig.J015N8.Sin.out CRALP.BulkTrig.J015N9.Sin.out CRALP.BulkTrig.J015N2.Cos.out CRALP.BulkTrig.J015N3.Cos.out CRALP.BulkTrig.J015N4.Cos.out CRALP.BulkTrig.J015N5.Cos.out CRALP.BulkTrig.J015N7.Cos.out CRALP.BulkTrig.J015N8.Cos.out CRALP.BulkTrig.J015N9.Cos.out) (minus d015.re logPiBox) (r2sBox 15 d015))
    (CRALP.NativeFormAttachment.hss046 true 15 15) := hssD_box true pd015 gb015 r2s015
theorem hb015 : Encl (hbBox true 15 (cmBox true 15) (pmpBox true 15 CRALP.BulkTrig.J015N2.Cos.out CRALP.BulkTrig.J015N3.Cos.out CRALP.BulkTrig.J015N4.Cos.out CRALP.BulkTrig.J015N5.Cos.out CRALP.BulkTrig.J015N7.Cos.out CRALP.BulkTrig.J015N8.Cos.out CRALP.BulkTrig.J015N9.Cos.out CRALP.BulkTrig.J015N2.Sin.out CRALP.BulkTrig.J015N3.Sin.out CRALP.BulkTrig.J015N4.Sin.out CRALP.BulkTrig.J015N5.Sin.out CRALP.BulkTrig.J015N7.Sin.out CRALP.BulkTrig.J015N8.Sin.out CRALP.BulkTrig.J015N9.Sin.out) lamBox015
    (esB true 15 (gdiv d015.im (twoV 15)) lamBox015)) (CRALP.NativeFormAttachment.hb046 true 15) :=
  hb_box true cmT015 pmpT015 lam015 esT015 (by decide +kernel)
noncomputable def rsB016 : Grid := gdiv d016.im (twoV 16)
def thB016 : Grid := thBox CRALP.BulkTrig.J016N2.Sin.out CRALP.BulkTrig.J016N3.Sin.out CRALP.BulkTrig.J016N4.Sin.out CRALP.BulkTrig.J016N5.Sin.out CRALP.BulkTrig.J016N7.Sin.out CRALP.BulkTrig.J016N8.Sin.out CRALP.BulkTrig.J016N9.Sin.out
noncomputable def aiB016 : Grid := aiBox false 16 rsB016 thB016
theorem ai016 : Encl aiB016 (CRALP.GammaEntries.AI false 16) := ai_box false rs016 th016
theorem hssD016 : Encl (hssDBox false 16 (pdBox 16 CRALP.BulkTrig.J016N2.Sin.out CRALP.BulkTrig.J016N3.Sin.out CRALP.BulkTrig.J016N4.Sin.out CRALP.BulkTrig.J016N5.Sin.out CRALP.BulkTrig.J016N7.Sin.out CRALP.BulkTrig.J016N8.Sin.out CRALP.BulkTrig.J016N9.Sin.out CRALP.BulkTrig.J016N2.Cos.out CRALP.BulkTrig.J016N3.Cos.out CRALP.BulkTrig.J016N4.Cos.out CRALP.BulkTrig.J016N5.Cos.out CRALP.BulkTrig.J016N7.Cos.out CRALP.BulkTrig.J016N8.Cos.out CRALP.BulkTrig.J016N9.Cos.out) (minus d016.re logPiBox) (r2sBox 16 d016))
    (CRALP.NativeFormAttachment.hss046 false 16 16) := hssD_box false pd016 gb016 r2s016
theorem hb016 : Encl (hbBox false 16 (cmBox false 16) (pmpBox false 16 CRALP.BulkTrig.J016N2.Cos.out CRALP.BulkTrig.J016N3.Cos.out CRALP.BulkTrig.J016N4.Cos.out CRALP.BulkTrig.J016N5.Cos.out CRALP.BulkTrig.J016N7.Cos.out CRALP.BulkTrig.J016N8.Cos.out CRALP.BulkTrig.J016N9.Cos.out CRALP.BulkTrig.J016N2.Sin.out CRALP.BulkTrig.J016N3.Sin.out CRALP.BulkTrig.J016N4.Sin.out CRALP.BulkTrig.J016N5.Sin.out CRALP.BulkTrig.J016N7.Sin.out CRALP.BulkTrig.J016N8.Sin.out CRALP.BulkTrig.J016N9.Sin.out) lamBox016
    (esB false 16 (gdiv d016.im (twoV 16)) lamBox016)) (CRALP.NativeFormAttachment.hb046 false 16) :=
  hb_box false cmF016 pmpF016 lam016 esF016 (by decide +kernel)
noncomputable def rsB017 : Grid := gdiv d017.im (twoV 17)
def thB017 : Grid := thBox CRALP.BulkTrig.J017N2.Sin.out CRALP.BulkTrig.J017N3.Sin.out CRALP.BulkTrig.J017N4.Sin.out CRALP.BulkTrig.J017N5.Sin.out CRALP.BulkTrig.J017N7.Sin.out CRALP.BulkTrig.J017N8.Sin.out CRALP.BulkTrig.J017N9.Sin.out
noncomputable def aiB017 : Grid := aiBox true 17 rsB017 thB017
theorem ai017 : Encl aiB017 (CRALP.GammaEntries.AI true 17) := ai_box true rs017 th017
theorem hssD017 : Encl (hssDBox true 17 (pdBox 17 CRALP.BulkTrig.J017N2.Sin.out CRALP.BulkTrig.J017N3.Sin.out CRALP.BulkTrig.J017N4.Sin.out CRALP.BulkTrig.J017N5.Sin.out CRALP.BulkTrig.J017N7.Sin.out CRALP.BulkTrig.J017N8.Sin.out CRALP.BulkTrig.J017N9.Sin.out CRALP.BulkTrig.J017N2.Cos.out CRALP.BulkTrig.J017N3.Cos.out CRALP.BulkTrig.J017N4.Cos.out CRALP.BulkTrig.J017N5.Cos.out CRALP.BulkTrig.J017N7.Cos.out CRALP.BulkTrig.J017N8.Cos.out CRALP.BulkTrig.J017N9.Cos.out) (minus d017.re logPiBox) (r2sBox 17 d017))
    (CRALP.NativeFormAttachment.hss046 true 17 17) := hssD_box true pd017 gb017 r2s017
theorem hb017 : Encl (hbBox true 17 (cmBox true 17) (pmpBox true 17 CRALP.BulkTrig.J017N2.Cos.out CRALP.BulkTrig.J017N3.Cos.out CRALP.BulkTrig.J017N4.Cos.out CRALP.BulkTrig.J017N5.Cos.out CRALP.BulkTrig.J017N7.Cos.out CRALP.BulkTrig.J017N8.Cos.out CRALP.BulkTrig.J017N9.Cos.out CRALP.BulkTrig.J017N2.Sin.out CRALP.BulkTrig.J017N3.Sin.out CRALP.BulkTrig.J017N4.Sin.out CRALP.BulkTrig.J017N5.Sin.out CRALP.BulkTrig.J017N7.Sin.out CRALP.BulkTrig.J017N8.Sin.out CRALP.BulkTrig.J017N9.Sin.out) lamBox017
    (esB true 17 (gdiv d017.im (twoV 17)) lamBox017)) (CRALP.NativeFormAttachment.hb046 true 17) :=
  hb_box true cmT017 pmpT017 lam017 esT017 (by decide +kernel)
noncomputable def rsB018 : Grid := gdiv d018.im (twoV 18)
def thB018 : Grid := thBox CRALP.BulkTrig.J018N2.Sin.out CRALP.BulkTrig.J018N3.Sin.out CRALP.BulkTrig.J018N4.Sin.out CRALP.BulkTrig.J018N5.Sin.out CRALP.BulkTrig.J018N7.Sin.out CRALP.BulkTrig.J018N8.Sin.out CRALP.BulkTrig.J018N9.Sin.out
noncomputable def aiB018 : Grid := aiBox false 18 rsB018 thB018
theorem ai018 : Encl aiB018 (CRALP.GammaEntries.AI false 18) := ai_box false rs018 th018
theorem hssD018 : Encl (hssDBox false 18 (pdBox 18 CRALP.BulkTrig.J018N2.Sin.out CRALP.BulkTrig.J018N3.Sin.out CRALP.BulkTrig.J018N4.Sin.out CRALP.BulkTrig.J018N5.Sin.out CRALP.BulkTrig.J018N7.Sin.out CRALP.BulkTrig.J018N8.Sin.out CRALP.BulkTrig.J018N9.Sin.out CRALP.BulkTrig.J018N2.Cos.out CRALP.BulkTrig.J018N3.Cos.out CRALP.BulkTrig.J018N4.Cos.out CRALP.BulkTrig.J018N5.Cos.out CRALP.BulkTrig.J018N7.Cos.out CRALP.BulkTrig.J018N8.Cos.out CRALP.BulkTrig.J018N9.Cos.out) (minus d018.re logPiBox) (r2sBox 18 d018))
    (CRALP.NativeFormAttachment.hss046 false 18 18) := hssD_box false pd018 gb018 r2s018
theorem hb018 : Encl (hbBox false 18 (cmBox false 18) (pmpBox false 18 CRALP.BulkTrig.J018N2.Cos.out CRALP.BulkTrig.J018N3.Cos.out CRALP.BulkTrig.J018N4.Cos.out CRALP.BulkTrig.J018N5.Cos.out CRALP.BulkTrig.J018N7.Cos.out CRALP.BulkTrig.J018N8.Cos.out CRALP.BulkTrig.J018N9.Cos.out CRALP.BulkTrig.J018N2.Sin.out CRALP.BulkTrig.J018N3.Sin.out CRALP.BulkTrig.J018N4.Sin.out CRALP.BulkTrig.J018N5.Sin.out CRALP.BulkTrig.J018N7.Sin.out CRALP.BulkTrig.J018N8.Sin.out CRALP.BulkTrig.J018N9.Sin.out) lamBox018
    (esB false 18 (gdiv d018.im (twoV 18)) lamBox018)) (CRALP.NativeFormAttachment.hb046 false 18) :=
  hb_box false cmF018 pmpF018 lam018 esF018 (by decide +kernel)
noncomputable def rsB019 : Grid := gdiv d019.im (twoV 19)
def thB019 : Grid := thBox CRALP.BulkTrig.J019N2.Sin.out CRALP.BulkTrig.J019N3.Sin.out CRALP.BulkTrig.J019N4.Sin.out CRALP.BulkTrig.J019N5.Sin.out CRALP.BulkTrig.J019N7.Sin.out CRALP.BulkTrig.J019N8.Sin.out CRALP.BulkTrig.J019N9.Sin.out
noncomputable def aiB019 : Grid := aiBox true 19 rsB019 thB019
theorem ai019 : Encl aiB019 (CRALP.GammaEntries.AI true 19) := ai_box true rs019 th019
theorem hssD019 : Encl (hssDBox true 19 (pdBox 19 CRALP.BulkTrig.J019N2.Sin.out CRALP.BulkTrig.J019N3.Sin.out CRALP.BulkTrig.J019N4.Sin.out CRALP.BulkTrig.J019N5.Sin.out CRALP.BulkTrig.J019N7.Sin.out CRALP.BulkTrig.J019N8.Sin.out CRALP.BulkTrig.J019N9.Sin.out CRALP.BulkTrig.J019N2.Cos.out CRALP.BulkTrig.J019N3.Cos.out CRALP.BulkTrig.J019N4.Cos.out CRALP.BulkTrig.J019N5.Cos.out CRALP.BulkTrig.J019N7.Cos.out CRALP.BulkTrig.J019N8.Cos.out CRALP.BulkTrig.J019N9.Cos.out) (minus d019.re logPiBox) (r2sBox 19 d019))
    (CRALP.NativeFormAttachment.hss046 true 19 19) := hssD_box true pd019 gb019 r2s019
theorem hb019 : Encl (hbBox true 19 (cmBox true 19) (pmpBox true 19 CRALP.BulkTrig.J019N2.Cos.out CRALP.BulkTrig.J019N3.Cos.out CRALP.BulkTrig.J019N4.Cos.out CRALP.BulkTrig.J019N5.Cos.out CRALP.BulkTrig.J019N7.Cos.out CRALP.BulkTrig.J019N8.Cos.out CRALP.BulkTrig.J019N9.Cos.out CRALP.BulkTrig.J019N2.Sin.out CRALP.BulkTrig.J019N3.Sin.out CRALP.BulkTrig.J019N4.Sin.out CRALP.BulkTrig.J019N5.Sin.out CRALP.BulkTrig.J019N7.Sin.out CRALP.BulkTrig.J019N8.Sin.out CRALP.BulkTrig.J019N9.Sin.out) lamBox019
    (esB true 19 (gdiv d019.im (twoV 19)) lamBox019)) (CRALP.NativeFormAttachment.hb046 true 19) :=
  hb_box true cmT019 pmpT019 lam019 esT019 (by decide +kernel)
noncomputable def rsB020 : Grid := gdiv d020.im (twoV 20)
def thB020 : Grid := thBox CRALP.BulkTrig.J020N2.Sin.out CRALP.BulkTrig.J020N3.Sin.out CRALP.BulkTrig.J020N4.Sin.out CRALP.BulkTrig.J020N5.Sin.out CRALP.BulkTrig.J020N7.Sin.out CRALP.BulkTrig.J020N8.Sin.out CRALP.BulkTrig.J020N9.Sin.out
noncomputable def aiB020 : Grid := aiBox false 20 rsB020 thB020
theorem ai020 : Encl aiB020 (CRALP.GammaEntries.AI false 20) := ai_box false rs020 th020
theorem hssD020 : Encl (hssDBox false 20 (pdBox 20 CRALP.BulkTrig.J020N2.Sin.out CRALP.BulkTrig.J020N3.Sin.out CRALP.BulkTrig.J020N4.Sin.out CRALP.BulkTrig.J020N5.Sin.out CRALP.BulkTrig.J020N7.Sin.out CRALP.BulkTrig.J020N8.Sin.out CRALP.BulkTrig.J020N9.Sin.out CRALP.BulkTrig.J020N2.Cos.out CRALP.BulkTrig.J020N3.Cos.out CRALP.BulkTrig.J020N4.Cos.out CRALP.BulkTrig.J020N5.Cos.out CRALP.BulkTrig.J020N7.Cos.out CRALP.BulkTrig.J020N8.Cos.out CRALP.BulkTrig.J020N9.Cos.out) (minus d020.re logPiBox) (r2sBox 20 d020))
    (CRALP.NativeFormAttachment.hss046 false 20 20) := hssD_box false pd020 gb020 r2s020
theorem hb020 : Encl (hbBox false 20 (cmBox false 20) (pmpBox false 20 CRALP.BulkTrig.J020N2.Cos.out CRALP.BulkTrig.J020N3.Cos.out CRALP.BulkTrig.J020N4.Cos.out CRALP.BulkTrig.J020N5.Cos.out CRALP.BulkTrig.J020N7.Cos.out CRALP.BulkTrig.J020N8.Cos.out CRALP.BulkTrig.J020N9.Cos.out CRALP.BulkTrig.J020N2.Sin.out CRALP.BulkTrig.J020N3.Sin.out CRALP.BulkTrig.J020N4.Sin.out CRALP.BulkTrig.J020N5.Sin.out CRALP.BulkTrig.J020N7.Sin.out CRALP.BulkTrig.J020N8.Sin.out CRALP.BulkTrig.J020N9.Sin.out) lamBox020
    (esB false 20 (gdiv d020.im (twoV 20)) lamBox020)) (CRALP.NativeFormAttachment.hb046 false 20) :=
  hb_box false cmF020 pmpF020 lam020 esF020 (by decide +kernel)
noncomputable def rsB021 : Grid := gdiv d021.im (twoV 21)
def thB021 : Grid := thBox CRALP.BulkTrig.J021N2.Sin.out CRALP.BulkTrig.J021N3.Sin.out CRALP.BulkTrig.J021N4.Sin.out CRALP.BulkTrig.J021N5.Sin.out CRALP.BulkTrig.J021N7.Sin.out CRALP.BulkTrig.J021N8.Sin.out CRALP.BulkTrig.J021N9.Sin.out
noncomputable def aiB021 : Grid := aiBox true 21 rsB021 thB021
theorem ai021 : Encl aiB021 (CRALP.GammaEntries.AI true 21) := ai_box true rs021 th021
theorem hssD021 : Encl (hssDBox true 21 (pdBox 21 CRALP.BulkTrig.J021N2.Sin.out CRALP.BulkTrig.J021N3.Sin.out CRALP.BulkTrig.J021N4.Sin.out CRALP.BulkTrig.J021N5.Sin.out CRALP.BulkTrig.J021N7.Sin.out CRALP.BulkTrig.J021N8.Sin.out CRALP.BulkTrig.J021N9.Sin.out CRALP.BulkTrig.J021N2.Cos.out CRALP.BulkTrig.J021N3.Cos.out CRALP.BulkTrig.J021N4.Cos.out CRALP.BulkTrig.J021N5.Cos.out CRALP.BulkTrig.J021N7.Cos.out CRALP.BulkTrig.J021N8.Cos.out CRALP.BulkTrig.J021N9.Cos.out) (minus d021.re logPiBox) (r2sBox 21 d021))
    (CRALP.NativeFormAttachment.hss046 true 21 21) := hssD_box true pd021 gb021 r2s021
theorem hb021 : Encl (hbBox true 21 (cmBox true 21) (pmpBox true 21 CRALP.BulkTrig.J021N2.Cos.out CRALP.BulkTrig.J021N3.Cos.out CRALP.BulkTrig.J021N4.Cos.out CRALP.BulkTrig.J021N5.Cos.out CRALP.BulkTrig.J021N7.Cos.out CRALP.BulkTrig.J021N8.Cos.out CRALP.BulkTrig.J021N9.Cos.out CRALP.BulkTrig.J021N2.Sin.out CRALP.BulkTrig.J021N3.Sin.out CRALP.BulkTrig.J021N4.Sin.out CRALP.BulkTrig.J021N5.Sin.out CRALP.BulkTrig.J021N7.Sin.out CRALP.BulkTrig.J021N8.Sin.out CRALP.BulkTrig.J021N9.Sin.out) lamBox021
    (esB true 21 (gdiv d021.im (twoV 21)) lamBox021)) (CRALP.NativeFormAttachment.hb046 true 21) :=
  hb_box true cmT021 pmpT021 lam021 esT021 (by decide +kernel)
noncomputable def rsB022 : Grid := gdiv d022.im (twoV 22)
def thB022 : Grid := thBox CRALP.BulkTrig.J022N2.Sin.out CRALP.BulkTrig.J022N3.Sin.out CRALP.BulkTrig.J022N4.Sin.out CRALP.BulkTrig.J022N5.Sin.out CRALP.BulkTrig.J022N7.Sin.out CRALP.BulkTrig.J022N8.Sin.out CRALP.BulkTrig.J022N9.Sin.out
noncomputable def aiB022 : Grid := aiBox false 22 rsB022 thB022
theorem ai022 : Encl aiB022 (CRALP.GammaEntries.AI false 22) := ai_box false rs022 th022
theorem hssD022 : Encl (hssDBox false 22 (pdBox 22 CRALP.BulkTrig.J022N2.Sin.out CRALP.BulkTrig.J022N3.Sin.out CRALP.BulkTrig.J022N4.Sin.out CRALP.BulkTrig.J022N5.Sin.out CRALP.BulkTrig.J022N7.Sin.out CRALP.BulkTrig.J022N8.Sin.out CRALP.BulkTrig.J022N9.Sin.out CRALP.BulkTrig.J022N2.Cos.out CRALP.BulkTrig.J022N3.Cos.out CRALP.BulkTrig.J022N4.Cos.out CRALP.BulkTrig.J022N5.Cos.out CRALP.BulkTrig.J022N7.Cos.out CRALP.BulkTrig.J022N8.Cos.out CRALP.BulkTrig.J022N9.Cos.out) (minus d022.re logPiBox) (r2sBox 22 d022))
    (CRALP.NativeFormAttachment.hss046 false 22 22) := hssD_box false pd022 gb022 r2s022
theorem hb022 : Encl (hbBox false 22 (cmBox false 22) (pmpBox false 22 CRALP.BulkTrig.J022N2.Cos.out CRALP.BulkTrig.J022N3.Cos.out CRALP.BulkTrig.J022N4.Cos.out CRALP.BulkTrig.J022N5.Cos.out CRALP.BulkTrig.J022N7.Cos.out CRALP.BulkTrig.J022N8.Cos.out CRALP.BulkTrig.J022N9.Cos.out CRALP.BulkTrig.J022N2.Sin.out CRALP.BulkTrig.J022N3.Sin.out CRALP.BulkTrig.J022N4.Sin.out CRALP.BulkTrig.J022N5.Sin.out CRALP.BulkTrig.J022N7.Sin.out CRALP.BulkTrig.J022N8.Sin.out CRALP.BulkTrig.J022N9.Sin.out) lamBox022
    (esB false 22 (gdiv d022.im (twoV 22)) lamBox022)) (CRALP.NativeFormAttachment.hb046 false 22) :=
  hb_box false cmF022 pmpF022 lam022 esF022 (by decide +kernel)
noncomputable def rsB023 : Grid := gdiv d023.im (twoV 23)
def thB023 : Grid := thBox CRALP.BulkTrig.J023N2.Sin.out CRALP.BulkTrig.J023N3.Sin.out CRALP.BulkTrig.J023N4.Sin.out CRALP.BulkTrig.J023N5.Sin.out CRALP.BulkTrig.J023N7.Sin.out CRALP.BulkTrig.J023N8.Sin.out CRALP.BulkTrig.J023N9.Sin.out
noncomputable def aiB023 : Grid := aiBox true 23 rsB023 thB023
theorem ai023 : Encl aiB023 (CRALP.GammaEntries.AI true 23) := ai_box true rs023 th023
theorem hssD023 : Encl (hssDBox true 23 (pdBox 23 CRALP.BulkTrig.J023N2.Sin.out CRALP.BulkTrig.J023N3.Sin.out CRALP.BulkTrig.J023N4.Sin.out CRALP.BulkTrig.J023N5.Sin.out CRALP.BulkTrig.J023N7.Sin.out CRALP.BulkTrig.J023N8.Sin.out CRALP.BulkTrig.J023N9.Sin.out CRALP.BulkTrig.J023N2.Cos.out CRALP.BulkTrig.J023N3.Cos.out CRALP.BulkTrig.J023N4.Cos.out CRALP.BulkTrig.J023N5.Cos.out CRALP.BulkTrig.J023N7.Cos.out CRALP.BulkTrig.J023N8.Cos.out CRALP.BulkTrig.J023N9.Cos.out) (minus d023.re logPiBox) (r2sBox 23 d023))
    (CRALP.NativeFormAttachment.hss046 true 23 23) := hssD_box true pd023 gb023 r2s023
theorem hb023 : Encl (hbBox true 23 (cmBox true 23) (pmpBox true 23 CRALP.BulkTrig.J023N2.Cos.out CRALP.BulkTrig.J023N3.Cos.out CRALP.BulkTrig.J023N4.Cos.out CRALP.BulkTrig.J023N5.Cos.out CRALP.BulkTrig.J023N7.Cos.out CRALP.BulkTrig.J023N8.Cos.out CRALP.BulkTrig.J023N9.Cos.out CRALP.BulkTrig.J023N2.Sin.out CRALP.BulkTrig.J023N3.Sin.out CRALP.BulkTrig.J023N4.Sin.out CRALP.BulkTrig.J023N5.Sin.out CRALP.BulkTrig.J023N7.Sin.out CRALP.BulkTrig.J023N8.Sin.out CRALP.BulkTrig.J023N9.Sin.out) lamBox023
    (esB true 23 (gdiv d023.im (twoV 23)) lamBox023)) (CRALP.NativeFormAttachment.hb046 true 23) :=
  hb_box true cmT023 pmpT023 lam023 esT023 (by decide +kernel)
noncomputable def rsB024 : Grid := gdiv d024.im (twoV 24)
def thB024 : Grid := thBox CRALP.BulkTrig.J024N2.Sin.out CRALP.BulkTrig.J024N3.Sin.out CRALP.BulkTrig.J024N4.Sin.out CRALP.BulkTrig.J024N5.Sin.out CRALP.BulkTrig.J024N7.Sin.out CRALP.BulkTrig.J024N8.Sin.out CRALP.BulkTrig.J024N9.Sin.out
noncomputable def aiB024 : Grid := aiBox false 24 rsB024 thB024
theorem ai024 : Encl aiB024 (CRALP.GammaEntries.AI false 24) := ai_box false rs024 th024
theorem hssD024 : Encl (hssDBox false 24 (pdBox 24 CRALP.BulkTrig.J024N2.Sin.out CRALP.BulkTrig.J024N3.Sin.out CRALP.BulkTrig.J024N4.Sin.out CRALP.BulkTrig.J024N5.Sin.out CRALP.BulkTrig.J024N7.Sin.out CRALP.BulkTrig.J024N8.Sin.out CRALP.BulkTrig.J024N9.Sin.out CRALP.BulkTrig.J024N2.Cos.out CRALP.BulkTrig.J024N3.Cos.out CRALP.BulkTrig.J024N4.Cos.out CRALP.BulkTrig.J024N5.Cos.out CRALP.BulkTrig.J024N7.Cos.out CRALP.BulkTrig.J024N8.Cos.out CRALP.BulkTrig.J024N9.Cos.out) (minus d024.re logPiBox) (r2sBox 24 d024))
    (CRALP.NativeFormAttachment.hss046 false 24 24) := hssD_box false pd024 gb024 r2s024
theorem hb024 : Encl (hbBox false 24 (cmBox false 24) (pmpBox false 24 CRALP.BulkTrig.J024N2.Cos.out CRALP.BulkTrig.J024N3.Cos.out CRALP.BulkTrig.J024N4.Cos.out CRALP.BulkTrig.J024N5.Cos.out CRALP.BulkTrig.J024N7.Cos.out CRALP.BulkTrig.J024N8.Cos.out CRALP.BulkTrig.J024N9.Cos.out CRALP.BulkTrig.J024N2.Sin.out CRALP.BulkTrig.J024N3.Sin.out CRALP.BulkTrig.J024N4.Sin.out CRALP.BulkTrig.J024N5.Sin.out CRALP.BulkTrig.J024N7.Sin.out CRALP.BulkTrig.J024N8.Sin.out CRALP.BulkTrig.J024N9.Sin.out) lamBox024
    (esB false 24 (gdiv d024.im (twoV 24)) lamBox024)) (CRALP.NativeFormAttachment.hb046 false 24) :=
  hb_box false cmF024 pmpF024 lam024 esF024 (by decide +kernel)
noncomputable def rsB025 : Grid := gdiv d025.im (twoV 25)
def thB025 : Grid := thBox CRALP.BulkTrig.J025N2.Sin.out CRALP.BulkTrig.J025N3.Sin.out CRALP.BulkTrig.J025N4.Sin.out CRALP.BulkTrig.J025N5.Sin.out CRALP.BulkTrig.J025N7.Sin.out CRALP.BulkTrig.J025N8.Sin.out CRALP.BulkTrig.J025N9.Sin.out
noncomputable def aiB025 : Grid := aiBox true 25 rsB025 thB025
theorem ai025 : Encl aiB025 (CRALP.GammaEntries.AI true 25) := ai_box true rs025 th025
theorem hssD025 : Encl (hssDBox true 25 (pdBox 25 CRALP.BulkTrig.J025N2.Sin.out CRALP.BulkTrig.J025N3.Sin.out CRALP.BulkTrig.J025N4.Sin.out CRALP.BulkTrig.J025N5.Sin.out CRALP.BulkTrig.J025N7.Sin.out CRALP.BulkTrig.J025N8.Sin.out CRALP.BulkTrig.J025N9.Sin.out CRALP.BulkTrig.J025N2.Cos.out CRALP.BulkTrig.J025N3.Cos.out CRALP.BulkTrig.J025N4.Cos.out CRALP.BulkTrig.J025N5.Cos.out CRALP.BulkTrig.J025N7.Cos.out CRALP.BulkTrig.J025N8.Cos.out CRALP.BulkTrig.J025N9.Cos.out) (minus d025.re logPiBox) (r2sBox 25 d025))
    (CRALP.NativeFormAttachment.hss046 true 25 25) := hssD_box true pd025 gb025 r2s025
theorem hb025 : Encl (hbBox true 25 (cmBox true 25) (pmpBox true 25 CRALP.BulkTrig.J025N2.Cos.out CRALP.BulkTrig.J025N3.Cos.out CRALP.BulkTrig.J025N4.Cos.out CRALP.BulkTrig.J025N5.Cos.out CRALP.BulkTrig.J025N7.Cos.out CRALP.BulkTrig.J025N8.Cos.out CRALP.BulkTrig.J025N9.Cos.out CRALP.BulkTrig.J025N2.Sin.out CRALP.BulkTrig.J025N3.Sin.out CRALP.BulkTrig.J025N4.Sin.out CRALP.BulkTrig.J025N5.Sin.out CRALP.BulkTrig.J025N7.Sin.out CRALP.BulkTrig.J025N8.Sin.out CRALP.BulkTrig.J025N9.Sin.out) lamBox025
    (esB true 25 (gdiv d025.im (twoV 25)) lamBox025)) (CRALP.NativeFormAttachment.hb046 true 25) :=
  hb_box true cmT025 pmpT025 lam025 esT025 (by decide +kernel)
noncomputable def rsB026 : Grid := gdiv d026.im (twoV 26)
def thB026 : Grid := thBox CRALP.BulkTrig.J026N2.Sin.out CRALP.BulkTrig.J026N3.Sin.out CRALP.BulkTrig.J026N4.Sin.out CRALP.BulkTrig.J026N5.Sin.out CRALP.BulkTrig.J026N7.Sin.out CRALP.BulkTrig.J026N8.Sin.out CRALP.BulkTrig.J026N9.Sin.out
noncomputable def aiB026 : Grid := aiBox false 26 rsB026 thB026
theorem ai026 : Encl aiB026 (CRALP.GammaEntries.AI false 26) := ai_box false rs026 th026
theorem hssD026 : Encl (hssDBox false 26 (pdBox 26 CRALP.BulkTrig.J026N2.Sin.out CRALP.BulkTrig.J026N3.Sin.out CRALP.BulkTrig.J026N4.Sin.out CRALP.BulkTrig.J026N5.Sin.out CRALP.BulkTrig.J026N7.Sin.out CRALP.BulkTrig.J026N8.Sin.out CRALP.BulkTrig.J026N9.Sin.out CRALP.BulkTrig.J026N2.Cos.out CRALP.BulkTrig.J026N3.Cos.out CRALP.BulkTrig.J026N4.Cos.out CRALP.BulkTrig.J026N5.Cos.out CRALP.BulkTrig.J026N7.Cos.out CRALP.BulkTrig.J026N8.Cos.out CRALP.BulkTrig.J026N9.Cos.out) (minus d026.re logPiBox) (r2sBox 26 d026))
    (CRALP.NativeFormAttachment.hss046 false 26 26) := hssD_box false pd026 gb026 r2s026
theorem hb026 : Encl (hbBox false 26 (cmBox false 26) (pmpBox false 26 CRALP.BulkTrig.J026N2.Cos.out CRALP.BulkTrig.J026N3.Cos.out CRALP.BulkTrig.J026N4.Cos.out CRALP.BulkTrig.J026N5.Cos.out CRALP.BulkTrig.J026N7.Cos.out CRALP.BulkTrig.J026N8.Cos.out CRALP.BulkTrig.J026N9.Cos.out CRALP.BulkTrig.J026N2.Sin.out CRALP.BulkTrig.J026N3.Sin.out CRALP.BulkTrig.J026N4.Sin.out CRALP.BulkTrig.J026N5.Sin.out CRALP.BulkTrig.J026N7.Sin.out CRALP.BulkTrig.J026N8.Sin.out CRALP.BulkTrig.J026N9.Sin.out) lamBox026
    (esB false 26 (gdiv d026.im (twoV 26)) lamBox026)) (CRALP.NativeFormAttachment.hb046 false 26) :=
  hb_box false cmF026 pmpF026 lam026 esF026 (by decide +kernel)
noncomputable def rsB027 : Grid := gdiv d027.im (twoV 27)
def thB027 : Grid := thBox CRALP.BulkTrig.J027N2.Sin.out CRALP.BulkTrig.J027N3.Sin.out CRALP.BulkTrig.J027N4.Sin.out CRALP.BulkTrig.J027N5.Sin.out CRALP.BulkTrig.J027N7.Sin.out CRALP.BulkTrig.J027N8.Sin.out CRALP.BulkTrig.J027N9.Sin.out
noncomputable def aiB027 : Grid := aiBox true 27 rsB027 thB027
theorem ai027 : Encl aiB027 (CRALP.GammaEntries.AI true 27) := ai_box true rs027 th027
theorem hssD027 : Encl (hssDBox true 27 (pdBox 27 CRALP.BulkTrig.J027N2.Sin.out CRALP.BulkTrig.J027N3.Sin.out CRALP.BulkTrig.J027N4.Sin.out CRALP.BulkTrig.J027N5.Sin.out CRALP.BulkTrig.J027N7.Sin.out CRALP.BulkTrig.J027N8.Sin.out CRALP.BulkTrig.J027N9.Sin.out CRALP.BulkTrig.J027N2.Cos.out CRALP.BulkTrig.J027N3.Cos.out CRALP.BulkTrig.J027N4.Cos.out CRALP.BulkTrig.J027N5.Cos.out CRALP.BulkTrig.J027N7.Cos.out CRALP.BulkTrig.J027N8.Cos.out CRALP.BulkTrig.J027N9.Cos.out) (minus d027.re logPiBox) (r2sBox 27 d027))
    (CRALP.NativeFormAttachment.hss046 true 27 27) := hssD_box true pd027 gb027 r2s027
theorem hb027 : Encl (hbBox true 27 (cmBox true 27) (pmpBox true 27 CRALP.BulkTrig.J027N2.Cos.out CRALP.BulkTrig.J027N3.Cos.out CRALP.BulkTrig.J027N4.Cos.out CRALP.BulkTrig.J027N5.Cos.out CRALP.BulkTrig.J027N7.Cos.out CRALP.BulkTrig.J027N8.Cos.out CRALP.BulkTrig.J027N9.Cos.out CRALP.BulkTrig.J027N2.Sin.out CRALP.BulkTrig.J027N3.Sin.out CRALP.BulkTrig.J027N4.Sin.out CRALP.BulkTrig.J027N5.Sin.out CRALP.BulkTrig.J027N7.Sin.out CRALP.BulkTrig.J027N8.Sin.out CRALP.BulkTrig.J027N9.Sin.out) lamBox027
    (esB true 27 (gdiv d027.im (twoV 27)) lamBox027)) (CRALP.NativeFormAttachment.hb046 true 27) :=
  hb_box true cmT027 pmpT027 lam027 esT027 (by decide +kernel)
noncomputable def rsB028 : Grid := gdiv d028.im (twoV 28)
def thB028 : Grid := thBox CRALP.BulkTrig.J028N2.Sin.out CRALP.BulkTrig.J028N3.Sin.out CRALP.BulkTrig.J028N4.Sin.out CRALP.BulkTrig.J028N5.Sin.out CRALP.BulkTrig.J028N7.Sin.out CRALP.BulkTrig.J028N8.Sin.out CRALP.BulkTrig.J028N9.Sin.out
noncomputable def aiB028 : Grid := aiBox false 28 rsB028 thB028
theorem ai028 : Encl aiB028 (CRALP.GammaEntries.AI false 28) := ai_box false rs028 th028
theorem hssD028 : Encl (hssDBox false 28 (pdBox 28 CRALP.BulkTrig.J028N2.Sin.out CRALP.BulkTrig.J028N3.Sin.out CRALP.BulkTrig.J028N4.Sin.out CRALP.BulkTrig.J028N5.Sin.out CRALP.BulkTrig.J028N7.Sin.out CRALP.BulkTrig.J028N8.Sin.out CRALP.BulkTrig.J028N9.Sin.out CRALP.BulkTrig.J028N2.Cos.out CRALP.BulkTrig.J028N3.Cos.out CRALP.BulkTrig.J028N4.Cos.out CRALP.BulkTrig.J028N5.Cos.out CRALP.BulkTrig.J028N7.Cos.out CRALP.BulkTrig.J028N8.Cos.out CRALP.BulkTrig.J028N9.Cos.out) (minus d028.re logPiBox) (r2sBox 28 d028))
    (CRALP.NativeFormAttachment.hss046 false 28 28) := hssD_box false pd028 gb028 r2s028
theorem hb028 : Encl (hbBox false 28 (cmBox false 28) (pmpBox false 28 CRALP.BulkTrig.J028N2.Cos.out CRALP.BulkTrig.J028N3.Cos.out CRALP.BulkTrig.J028N4.Cos.out CRALP.BulkTrig.J028N5.Cos.out CRALP.BulkTrig.J028N7.Cos.out CRALP.BulkTrig.J028N8.Cos.out CRALP.BulkTrig.J028N9.Cos.out CRALP.BulkTrig.J028N2.Sin.out CRALP.BulkTrig.J028N3.Sin.out CRALP.BulkTrig.J028N4.Sin.out CRALP.BulkTrig.J028N5.Sin.out CRALP.BulkTrig.J028N7.Sin.out CRALP.BulkTrig.J028N8.Sin.out CRALP.BulkTrig.J028N9.Sin.out) lamBox028
    (esB false 28 (gdiv d028.im (twoV 28)) lamBox028)) (CRALP.NativeFormAttachment.hb046 false 28) :=
  hb_box false cmF028 pmpF028 lam028 esF028 (by decide +kernel)
noncomputable def rsB029 : Grid := gdiv d029.im (twoV 29)
def thB029 : Grid := thBox CRALP.BulkTrig.J029N2.Sin.out CRALP.BulkTrig.J029N3.Sin.out CRALP.BulkTrig.J029N4.Sin.out CRALP.BulkTrig.J029N5.Sin.out CRALP.BulkTrig.J029N7.Sin.out CRALP.BulkTrig.J029N8.Sin.out CRALP.BulkTrig.J029N9.Sin.out
noncomputable def aiB029 : Grid := aiBox true 29 rsB029 thB029
theorem ai029 : Encl aiB029 (CRALP.GammaEntries.AI true 29) := ai_box true rs029 th029
theorem hssD029 : Encl (hssDBox true 29 (pdBox 29 CRALP.BulkTrig.J029N2.Sin.out CRALP.BulkTrig.J029N3.Sin.out CRALP.BulkTrig.J029N4.Sin.out CRALP.BulkTrig.J029N5.Sin.out CRALP.BulkTrig.J029N7.Sin.out CRALP.BulkTrig.J029N8.Sin.out CRALP.BulkTrig.J029N9.Sin.out CRALP.BulkTrig.J029N2.Cos.out CRALP.BulkTrig.J029N3.Cos.out CRALP.BulkTrig.J029N4.Cos.out CRALP.BulkTrig.J029N5.Cos.out CRALP.BulkTrig.J029N7.Cos.out CRALP.BulkTrig.J029N8.Cos.out CRALP.BulkTrig.J029N9.Cos.out) (minus d029.re logPiBox) (r2sBox 29 d029))
    (CRALP.NativeFormAttachment.hss046 true 29 29) := hssD_box true pd029 gb029 r2s029
theorem hb029 : Encl (hbBox true 29 (cmBox true 29) (pmpBox true 29 CRALP.BulkTrig.J029N2.Cos.out CRALP.BulkTrig.J029N3.Cos.out CRALP.BulkTrig.J029N4.Cos.out CRALP.BulkTrig.J029N5.Cos.out CRALP.BulkTrig.J029N7.Cos.out CRALP.BulkTrig.J029N8.Cos.out CRALP.BulkTrig.J029N9.Cos.out CRALP.BulkTrig.J029N2.Sin.out CRALP.BulkTrig.J029N3.Sin.out CRALP.BulkTrig.J029N4.Sin.out CRALP.BulkTrig.J029N5.Sin.out CRALP.BulkTrig.J029N7.Sin.out CRALP.BulkTrig.J029N8.Sin.out CRALP.BulkTrig.J029N9.Sin.out) lamBox029
    (esB true 29 (gdiv d029.im (twoV 29)) lamBox029)) (CRALP.NativeFormAttachment.hb046 true 29) :=
  hb_box true cmT029 pmpT029 lam029 esT029 (by decide +kernel)
noncomputable def rsB030 : Grid := gdiv d030.im (twoV 30)
def thB030 : Grid := thBox CRALP.BulkTrig.J030N2.Sin.out CRALP.BulkTrig.J030N3.Sin.out CRALP.BulkTrig.J030N4.Sin.out CRALP.BulkTrig.J030N5.Sin.out CRALP.BulkTrig.J030N7.Sin.out CRALP.BulkTrig.J030N8.Sin.out CRALP.BulkTrig.J030N9.Sin.out
noncomputable def aiB030 : Grid := aiBox false 30 rsB030 thB030
theorem ai030 : Encl aiB030 (CRALP.GammaEntries.AI false 30) := ai_box false rs030 th030
theorem hssD030 : Encl (hssDBox false 30 (pdBox 30 CRALP.BulkTrig.J030N2.Sin.out CRALP.BulkTrig.J030N3.Sin.out CRALP.BulkTrig.J030N4.Sin.out CRALP.BulkTrig.J030N5.Sin.out CRALP.BulkTrig.J030N7.Sin.out CRALP.BulkTrig.J030N8.Sin.out CRALP.BulkTrig.J030N9.Sin.out CRALP.BulkTrig.J030N2.Cos.out CRALP.BulkTrig.J030N3.Cos.out CRALP.BulkTrig.J030N4.Cos.out CRALP.BulkTrig.J030N5.Cos.out CRALP.BulkTrig.J030N7.Cos.out CRALP.BulkTrig.J030N8.Cos.out CRALP.BulkTrig.J030N9.Cos.out) (minus d030.re logPiBox) (r2sBox 30 d030))
    (CRALP.NativeFormAttachment.hss046 false 30 30) := hssD_box false pd030 gb030 r2s030
theorem hb030 : Encl (hbBox false 30 (cmBox false 30) (pmpBox false 30 CRALP.BulkTrig.J030N2.Cos.out CRALP.BulkTrig.J030N3.Cos.out CRALP.BulkTrig.J030N4.Cos.out CRALP.BulkTrig.J030N5.Cos.out CRALP.BulkTrig.J030N7.Cos.out CRALP.BulkTrig.J030N8.Cos.out CRALP.BulkTrig.J030N9.Cos.out CRALP.BulkTrig.J030N2.Sin.out CRALP.BulkTrig.J030N3.Sin.out CRALP.BulkTrig.J030N4.Sin.out CRALP.BulkTrig.J030N5.Sin.out CRALP.BulkTrig.J030N7.Sin.out CRALP.BulkTrig.J030N8.Sin.out CRALP.BulkTrig.J030N9.Sin.out) lamBox030
    (esB false 30 (gdiv d030.im (twoV 30)) lamBox030)) (CRALP.NativeFormAttachment.hb046 false 30) :=
  hb_box false cmF030 pmpF030 lam030 esF030 (by decide +kernel)
noncomputable def rsB031 : Grid := gdiv d031.im (twoV 31)
def thB031 : Grid := thBox CRALP.BulkTrig.J031N2.Sin.out CRALP.BulkTrig.J031N3.Sin.out CRALP.BulkTrig.J031N4.Sin.out CRALP.BulkTrig.J031N5.Sin.out CRALP.BulkTrig.J031N7.Sin.out CRALP.BulkTrig.J031N8.Sin.out CRALP.BulkTrig.J031N9.Sin.out
noncomputable def aiB031 : Grid := aiBox true 31 rsB031 thB031
theorem ai031 : Encl aiB031 (CRALP.GammaEntries.AI true 31) := ai_box true rs031 th031
theorem hssD031 : Encl (hssDBox true 31 (pdBox 31 CRALP.BulkTrig.J031N2.Sin.out CRALP.BulkTrig.J031N3.Sin.out CRALP.BulkTrig.J031N4.Sin.out CRALP.BulkTrig.J031N5.Sin.out CRALP.BulkTrig.J031N7.Sin.out CRALP.BulkTrig.J031N8.Sin.out CRALP.BulkTrig.J031N9.Sin.out CRALP.BulkTrig.J031N2.Cos.out CRALP.BulkTrig.J031N3.Cos.out CRALP.BulkTrig.J031N4.Cos.out CRALP.BulkTrig.J031N5.Cos.out CRALP.BulkTrig.J031N7.Cos.out CRALP.BulkTrig.J031N8.Cos.out CRALP.BulkTrig.J031N9.Cos.out) (minus d031.re logPiBox) (r2sBox 31 d031))
    (CRALP.NativeFormAttachment.hss046 true 31 31) := hssD_box true pd031 gb031 r2s031
theorem hb031 : Encl (hbBox true 31 (cmBox true 31) (pmpBox true 31 CRALP.BulkTrig.J031N2.Cos.out CRALP.BulkTrig.J031N3.Cos.out CRALP.BulkTrig.J031N4.Cos.out CRALP.BulkTrig.J031N5.Cos.out CRALP.BulkTrig.J031N7.Cos.out CRALP.BulkTrig.J031N8.Cos.out CRALP.BulkTrig.J031N9.Cos.out CRALP.BulkTrig.J031N2.Sin.out CRALP.BulkTrig.J031N3.Sin.out CRALP.BulkTrig.J031N4.Sin.out CRALP.BulkTrig.J031N5.Sin.out CRALP.BulkTrig.J031N7.Sin.out CRALP.BulkTrig.J031N8.Sin.out CRALP.BulkTrig.J031N9.Sin.out) lamBox031
    (esB true 31 (gdiv d031.im (twoV 31)) lamBox031)) (CRALP.NativeFormAttachment.hb046 true 31) :=
  hb_box true cmT031 pmpT031 lam031 esT031 (by decide +kernel)
noncomputable def rsB032 : Grid := gdiv d032.im (twoV 32)
def thB032 : Grid := thBox CRALP.BulkTrig.J032N2.Sin.out CRALP.BulkTrig.J032N3.Sin.out CRALP.BulkTrig.J032N4.Sin.out CRALP.BulkTrig.J032N5.Sin.out CRALP.BulkTrig.J032N7.Sin.out CRALP.BulkTrig.J032N8.Sin.out CRALP.BulkTrig.J032N9.Sin.out
noncomputable def aiB032 : Grid := aiBox false 32 rsB032 thB032
theorem ai032 : Encl aiB032 (CRALP.GammaEntries.AI false 32) := ai_box false rs032 th032
theorem hssD032 : Encl (hssDBox false 32 (pdBox 32 CRALP.BulkTrig.J032N2.Sin.out CRALP.BulkTrig.J032N3.Sin.out CRALP.BulkTrig.J032N4.Sin.out CRALP.BulkTrig.J032N5.Sin.out CRALP.BulkTrig.J032N7.Sin.out CRALP.BulkTrig.J032N8.Sin.out CRALP.BulkTrig.J032N9.Sin.out CRALP.BulkTrig.J032N2.Cos.out CRALP.BulkTrig.J032N3.Cos.out CRALP.BulkTrig.J032N4.Cos.out CRALP.BulkTrig.J032N5.Cos.out CRALP.BulkTrig.J032N7.Cos.out CRALP.BulkTrig.J032N8.Cos.out CRALP.BulkTrig.J032N9.Cos.out) (minus d032.re logPiBox) (r2sBox 32 d032))
    (CRALP.NativeFormAttachment.hss046 false 32 32) := hssD_box false pd032 gb032 r2s032
theorem hb032 : Encl (hbBox false 32 (cmBox false 32) (pmpBox false 32 CRALP.BulkTrig.J032N2.Cos.out CRALP.BulkTrig.J032N3.Cos.out CRALP.BulkTrig.J032N4.Cos.out CRALP.BulkTrig.J032N5.Cos.out CRALP.BulkTrig.J032N7.Cos.out CRALP.BulkTrig.J032N8.Cos.out CRALP.BulkTrig.J032N9.Cos.out CRALP.BulkTrig.J032N2.Sin.out CRALP.BulkTrig.J032N3.Sin.out CRALP.BulkTrig.J032N4.Sin.out CRALP.BulkTrig.J032N5.Sin.out CRALP.BulkTrig.J032N7.Sin.out CRALP.BulkTrig.J032N8.Sin.out CRALP.BulkTrig.J032N9.Sin.out) lamBox032
    (esB false 32 (gdiv d032.im (twoV 32)) lamBox032)) (CRALP.NativeFormAttachment.hb046 false 32) :=
  hb_box false cmF032 pmpF032 lam032 esF032 (by decide +kernel)
noncomputable def rsB033 : Grid := gdiv d033.im (twoV 33)
def thB033 : Grid := thBox CRALP.BulkTrig.J033N2.Sin.out CRALP.BulkTrig.J033N3.Sin.out CRALP.BulkTrig.J033N4.Sin.out CRALP.BulkTrig.J033N5.Sin.out CRALP.BulkTrig.J033N7.Sin.out CRALP.BulkTrig.J033N8.Sin.out CRALP.BulkTrig.J033N9.Sin.out
noncomputable def aiB033 : Grid := aiBox true 33 rsB033 thB033
theorem ai033 : Encl aiB033 (CRALP.GammaEntries.AI true 33) := ai_box true rs033 th033
theorem hssD033 : Encl (hssDBox true 33 (pdBox 33 CRALP.BulkTrig.J033N2.Sin.out CRALP.BulkTrig.J033N3.Sin.out CRALP.BulkTrig.J033N4.Sin.out CRALP.BulkTrig.J033N5.Sin.out CRALP.BulkTrig.J033N7.Sin.out CRALP.BulkTrig.J033N8.Sin.out CRALP.BulkTrig.J033N9.Sin.out CRALP.BulkTrig.J033N2.Cos.out CRALP.BulkTrig.J033N3.Cos.out CRALP.BulkTrig.J033N4.Cos.out CRALP.BulkTrig.J033N5.Cos.out CRALP.BulkTrig.J033N7.Cos.out CRALP.BulkTrig.J033N8.Cos.out CRALP.BulkTrig.J033N9.Cos.out) (minus d033.re logPiBox) (r2sBox 33 d033))
    (CRALP.NativeFormAttachment.hss046 true 33 33) := hssD_box true pd033 gb033 r2s033
theorem hb033 : Encl (hbBox true 33 (cmBox true 33) (pmpBox true 33 CRALP.BulkTrig.J033N2.Cos.out CRALP.BulkTrig.J033N3.Cos.out CRALP.BulkTrig.J033N4.Cos.out CRALP.BulkTrig.J033N5.Cos.out CRALP.BulkTrig.J033N7.Cos.out CRALP.BulkTrig.J033N8.Cos.out CRALP.BulkTrig.J033N9.Cos.out CRALP.BulkTrig.J033N2.Sin.out CRALP.BulkTrig.J033N3.Sin.out CRALP.BulkTrig.J033N4.Sin.out CRALP.BulkTrig.J033N5.Sin.out CRALP.BulkTrig.J033N7.Sin.out CRALP.BulkTrig.J033N8.Sin.out CRALP.BulkTrig.J033N9.Sin.out) lamBox033
    (esB true 33 (gdiv d033.im (twoV 33)) lamBox033)) (CRALP.NativeFormAttachment.hb046 true 33) :=
  hb_box true cmT033 pmpT033 lam033 esT033 (by decide +kernel)
noncomputable def rsB034 : Grid := gdiv d034.im (twoV 34)
def thB034 : Grid := thBox CRALP.BulkTrig.J034N2.Sin.out CRALP.BulkTrig.J034N3.Sin.out CRALP.BulkTrig.J034N4.Sin.out CRALP.BulkTrig.J034N5.Sin.out CRALP.BulkTrig.J034N7.Sin.out CRALP.BulkTrig.J034N8.Sin.out CRALP.BulkTrig.J034N9.Sin.out
noncomputable def aiB034 : Grid := aiBox false 34 rsB034 thB034
theorem ai034 : Encl aiB034 (CRALP.GammaEntries.AI false 34) := ai_box false rs034 th034
theorem hssD034 : Encl (hssDBox false 34 (pdBox 34 CRALP.BulkTrig.J034N2.Sin.out CRALP.BulkTrig.J034N3.Sin.out CRALP.BulkTrig.J034N4.Sin.out CRALP.BulkTrig.J034N5.Sin.out CRALP.BulkTrig.J034N7.Sin.out CRALP.BulkTrig.J034N8.Sin.out CRALP.BulkTrig.J034N9.Sin.out CRALP.BulkTrig.J034N2.Cos.out CRALP.BulkTrig.J034N3.Cos.out CRALP.BulkTrig.J034N4.Cos.out CRALP.BulkTrig.J034N5.Cos.out CRALP.BulkTrig.J034N7.Cos.out CRALP.BulkTrig.J034N8.Cos.out CRALP.BulkTrig.J034N9.Cos.out) (minus d034.re logPiBox) (r2sBox 34 d034))
    (CRALP.NativeFormAttachment.hss046 false 34 34) := hssD_box false pd034 gb034 r2s034
theorem hb034 : Encl (hbBox false 34 (cmBox false 34) (pmpBox false 34 CRALP.BulkTrig.J034N2.Cos.out CRALP.BulkTrig.J034N3.Cos.out CRALP.BulkTrig.J034N4.Cos.out CRALP.BulkTrig.J034N5.Cos.out CRALP.BulkTrig.J034N7.Cos.out CRALP.BulkTrig.J034N8.Cos.out CRALP.BulkTrig.J034N9.Cos.out CRALP.BulkTrig.J034N2.Sin.out CRALP.BulkTrig.J034N3.Sin.out CRALP.BulkTrig.J034N4.Sin.out CRALP.BulkTrig.J034N5.Sin.out CRALP.BulkTrig.J034N7.Sin.out CRALP.BulkTrig.J034N8.Sin.out CRALP.BulkTrig.J034N9.Sin.out) lamBox034
    (esB false 34 (gdiv d034.im (twoV 34)) lamBox034)) (CRALP.NativeFormAttachment.hb046 false 34) :=
  hb_box false cmF034 pmpF034 lam034 esF034 (by decide +kernel)
noncomputable def rsB035 : Grid := gdiv d035.im (twoV 35)
def thB035 : Grid := thBox CRALP.BulkTrig.J035N2.Sin.out CRALP.BulkTrig.J035N3.Sin.out CRALP.BulkTrig.J035N4.Sin.out CRALP.BulkTrig.J035N5.Sin.out CRALP.BulkTrig.J035N7.Sin.out CRALP.BulkTrig.J035N8.Sin.out CRALP.BulkTrig.J035N9.Sin.out
noncomputable def aiB035 : Grid := aiBox true 35 rsB035 thB035
theorem ai035 : Encl aiB035 (CRALP.GammaEntries.AI true 35) := ai_box true rs035 th035
theorem hssD035 : Encl (hssDBox true 35 (pdBox 35 CRALP.BulkTrig.J035N2.Sin.out CRALP.BulkTrig.J035N3.Sin.out CRALP.BulkTrig.J035N4.Sin.out CRALP.BulkTrig.J035N5.Sin.out CRALP.BulkTrig.J035N7.Sin.out CRALP.BulkTrig.J035N8.Sin.out CRALP.BulkTrig.J035N9.Sin.out CRALP.BulkTrig.J035N2.Cos.out CRALP.BulkTrig.J035N3.Cos.out CRALP.BulkTrig.J035N4.Cos.out CRALP.BulkTrig.J035N5.Cos.out CRALP.BulkTrig.J035N7.Cos.out CRALP.BulkTrig.J035N8.Cos.out CRALP.BulkTrig.J035N9.Cos.out) (minus d035.re logPiBox) (r2sBox 35 d035))
    (CRALP.NativeFormAttachment.hss046 true 35 35) := hssD_box true pd035 gb035 r2s035
theorem hb035 : Encl (hbBox true 35 (cmBox true 35) (pmpBox true 35 CRALP.BulkTrig.J035N2.Cos.out CRALP.BulkTrig.J035N3.Cos.out CRALP.BulkTrig.J035N4.Cos.out CRALP.BulkTrig.J035N5.Cos.out CRALP.BulkTrig.J035N7.Cos.out CRALP.BulkTrig.J035N8.Cos.out CRALP.BulkTrig.J035N9.Cos.out CRALP.BulkTrig.J035N2.Sin.out CRALP.BulkTrig.J035N3.Sin.out CRALP.BulkTrig.J035N4.Sin.out CRALP.BulkTrig.J035N5.Sin.out CRALP.BulkTrig.J035N7.Sin.out CRALP.BulkTrig.J035N8.Sin.out CRALP.BulkTrig.J035N9.Sin.out) lamBox035
    (esB true 35 (gdiv d035.im (twoV 35)) lamBox035)) (CRALP.NativeFormAttachment.hb046 true 35) :=
  hb_box true cmT035 pmpT035 lam035 esT035 (by decide +kernel)
noncomputable def rsB036 : Grid := gdiv d036.im (twoV 36)
def thB036 : Grid := thBox CRALP.BulkTrig.J036N2.Sin.out CRALP.BulkTrig.J036N3.Sin.out CRALP.BulkTrig.J036N4.Sin.out CRALP.BulkTrig.J036N5.Sin.out CRALP.BulkTrig.J036N7.Sin.out CRALP.BulkTrig.J036N8.Sin.out CRALP.BulkTrig.J036N9.Sin.out
noncomputable def aiB036 : Grid := aiBox false 36 rsB036 thB036
theorem ai036 : Encl aiB036 (CRALP.GammaEntries.AI false 36) := ai_box false rs036 th036
theorem hssD036 : Encl (hssDBox false 36 (pdBox 36 CRALP.BulkTrig.J036N2.Sin.out CRALP.BulkTrig.J036N3.Sin.out CRALP.BulkTrig.J036N4.Sin.out CRALP.BulkTrig.J036N5.Sin.out CRALP.BulkTrig.J036N7.Sin.out CRALP.BulkTrig.J036N8.Sin.out CRALP.BulkTrig.J036N9.Sin.out CRALP.BulkTrig.J036N2.Cos.out CRALP.BulkTrig.J036N3.Cos.out CRALP.BulkTrig.J036N4.Cos.out CRALP.BulkTrig.J036N5.Cos.out CRALP.BulkTrig.J036N7.Cos.out CRALP.BulkTrig.J036N8.Cos.out CRALP.BulkTrig.J036N9.Cos.out) (minus d036.re logPiBox) (r2sBox 36 d036))
    (CRALP.NativeFormAttachment.hss046 false 36 36) := hssD_box false pd036 gb036 r2s036
theorem hb036 : Encl (hbBox false 36 (cmBox false 36) (pmpBox false 36 CRALP.BulkTrig.J036N2.Cos.out CRALP.BulkTrig.J036N3.Cos.out CRALP.BulkTrig.J036N4.Cos.out CRALP.BulkTrig.J036N5.Cos.out CRALP.BulkTrig.J036N7.Cos.out CRALP.BulkTrig.J036N8.Cos.out CRALP.BulkTrig.J036N9.Cos.out CRALP.BulkTrig.J036N2.Sin.out CRALP.BulkTrig.J036N3.Sin.out CRALP.BulkTrig.J036N4.Sin.out CRALP.BulkTrig.J036N5.Sin.out CRALP.BulkTrig.J036N7.Sin.out CRALP.BulkTrig.J036N8.Sin.out CRALP.BulkTrig.J036N9.Sin.out) lamBox036
    (esB false 36 (gdiv d036.im (twoV 36)) lamBox036)) (CRALP.NativeFormAttachment.hb046 false 36) :=
  hb_box false cmF036 pmpF036 lam036 esF036 (by decide +kernel)
noncomputable def rsB037 : Grid := gdiv d037.im (twoV 37)
def thB037 : Grid := thBox CRALP.BulkTrig.J037N2.Sin.out CRALP.BulkTrig.J037N3.Sin.out CRALP.BulkTrig.J037N4.Sin.out CRALP.BulkTrig.J037N5.Sin.out CRALP.BulkTrig.J037N7.Sin.out CRALP.BulkTrig.J037N8.Sin.out CRALP.BulkTrig.J037N9.Sin.out
noncomputable def aiB037 : Grid := aiBox true 37 rsB037 thB037
theorem ai037 : Encl aiB037 (CRALP.GammaEntries.AI true 37) := ai_box true rs037 th037
theorem hssD037 : Encl (hssDBox true 37 (pdBox 37 CRALP.BulkTrig.J037N2.Sin.out CRALP.BulkTrig.J037N3.Sin.out CRALP.BulkTrig.J037N4.Sin.out CRALP.BulkTrig.J037N5.Sin.out CRALP.BulkTrig.J037N7.Sin.out CRALP.BulkTrig.J037N8.Sin.out CRALP.BulkTrig.J037N9.Sin.out CRALP.BulkTrig.J037N2.Cos.out CRALP.BulkTrig.J037N3.Cos.out CRALP.BulkTrig.J037N4.Cos.out CRALP.BulkTrig.J037N5.Cos.out CRALP.BulkTrig.J037N7.Cos.out CRALP.BulkTrig.J037N8.Cos.out CRALP.BulkTrig.J037N9.Cos.out) (minus d037.re logPiBox) (r2sBox 37 d037))
    (CRALP.NativeFormAttachment.hss046 true 37 37) := hssD_box true pd037 gb037 r2s037
theorem hb037 : Encl (hbBox true 37 (cmBox true 37) (pmpBox true 37 CRALP.BulkTrig.J037N2.Cos.out CRALP.BulkTrig.J037N3.Cos.out CRALP.BulkTrig.J037N4.Cos.out CRALP.BulkTrig.J037N5.Cos.out CRALP.BulkTrig.J037N7.Cos.out CRALP.BulkTrig.J037N8.Cos.out CRALP.BulkTrig.J037N9.Cos.out CRALP.BulkTrig.J037N2.Sin.out CRALP.BulkTrig.J037N3.Sin.out CRALP.BulkTrig.J037N4.Sin.out CRALP.BulkTrig.J037N5.Sin.out CRALP.BulkTrig.J037N7.Sin.out CRALP.BulkTrig.J037N8.Sin.out CRALP.BulkTrig.J037N9.Sin.out) lamBox037
    (esB true 37 (gdiv d037.im (twoV 37)) lamBox037)) (CRALP.NativeFormAttachment.hb046 true 37) :=
  hb_box true cmT037 pmpT037 lam037 esT037 (by decide +kernel)
noncomputable def rsB038 : Grid := gdiv d038.im (twoV 38)
def thB038 : Grid := thBox CRALP.BulkTrig.J038N2.Sin.out CRALP.BulkTrig.J038N3.Sin.out CRALP.BulkTrig.J038N4.Sin.out CRALP.BulkTrig.J038N5.Sin.out CRALP.BulkTrig.J038N7.Sin.out CRALP.BulkTrig.J038N8.Sin.out CRALP.BulkTrig.J038N9.Sin.out
noncomputable def aiB038 : Grid := aiBox false 38 rsB038 thB038
theorem ai038 : Encl aiB038 (CRALP.GammaEntries.AI false 38) := ai_box false rs038 th038
theorem hssD038 : Encl (hssDBox false 38 (pdBox 38 CRALP.BulkTrig.J038N2.Sin.out CRALP.BulkTrig.J038N3.Sin.out CRALP.BulkTrig.J038N4.Sin.out CRALP.BulkTrig.J038N5.Sin.out CRALP.BulkTrig.J038N7.Sin.out CRALP.BulkTrig.J038N8.Sin.out CRALP.BulkTrig.J038N9.Sin.out CRALP.BulkTrig.J038N2.Cos.out CRALP.BulkTrig.J038N3.Cos.out CRALP.BulkTrig.J038N4.Cos.out CRALP.BulkTrig.J038N5.Cos.out CRALP.BulkTrig.J038N7.Cos.out CRALP.BulkTrig.J038N8.Cos.out CRALP.BulkTrig.J038N9.Cos.out) (minus d038.re logPiBox) (r2sBox 38 d038))
    (CRALP.NativeFormAttachment.hss046 false 38 38) := hssD_box false pd038 gb038 r2s038
theorem hb038 : Encl (hbBox false 38 (cmBox false 38) (pmpBox false 38 CRALP.BulkTrig.J038N2.Cos.out CRALP.BulkTrig.J038N3.Cos.out CRALP.BulkTrig.J038N4.Cos.out CRALP.BulkTrig.J038N5.Cos.out CRALP.BulkTrig.J038N7.Cos.out CRALP.BulkTrig.J038N8.Cos.out CRALP.BulkTrig.J038N9.Cos.out CRALP.BulkTrig.J038N2.Sin.out CRALP.BulkTrig.J038N3.Sin.out CRALP.BulkTrig.J038N4.Sin.out CRALP.BulkTrig.J038N5.Sin.out CRALP.BulkTrig.J038N7.Sin.out CRALP.BulkTrig.J038N8.Sin.out CRALP.BulkTrig.J038N9.Sin.out) lamBox038
    (esB false 38 (gdiv d038.im (twoV 38)) lamBox038)) (CRALP.NativeFormAttachment.hb046 false 38) :=
  hb_box false cmF038 pmpF038 lam038 esF038 (by decide +kernel)
noncomputable def rsB039 : Grid := gdiv d039.im (twoV 39)
def thB039 : Grid := thBox CRALP.BulkTrig.J039N2.Sin.out CRALP.BulkTrig.J039N3.Sin.out CRALP.BulkTrig.J039N4.Sin.out CRALP.BulkTrig.J039N5.Sin.out CRALP.BulkTrig.J039N7.Sin.out CRALP.BulkTrig.J039N8.Sin.out CRALP.BulkTrig.J039N9.Sin.out
noncomputable def aiB039 : Grid := aiBox true 39 rsB039 thB039
theorem ai039 : Encl aiB039 (CRALP.GammaEntries.AI true 39) := ai_box true rs039 th039
theorem hssD039 : Encl (hssDBox true 39 (pdBox 39 CRALP.BulkTrig.J039N2.Sin.out CRALP.BulkTrig.J039N3.Sin.out CRALP.BulkTrig.J039N4.Sin.out CRALP.BulkTrig.J039N5.Sin.out CRALP.BulkTrig.J039N7.Sin.out CRALP.BulkTrig.J039N8.Sin.out CRALP.BulkTrig.J039N9.Sin.out CRALP.BulkTrig.J039N2.Cos.out CRALP.BulkTrig.J039N3.Cos.out CRALP.BulkTrig.J039N4.Cos.out CRALP.BulkTrig.J039N5.Cos.out CRALP.BulkTrig.J039N7.Cos.out CRALP.BulkTrig.J039N8.Cos.out CRALP.BulkTrig.J039N9.Cos.out) (minus d039.re logPiBox) (r2sBox 39 d039))
    (CRALP.NativeFormAttachment.hss046 true 39 39) := hssD_box true pd039 gb039 r2s039
theorem hb039 : Encl (hbBox true 39 (cmBox true 39) (pmpBox true 39 CRALP.BulkTrig.J039N2.Cos.out CRALP.BulkTrig.J039N3.Cos.out CRALP.BulkTrig.J039N4.Cos.out CRALP.BulkTrig.J039N5.Cos.out CRALP.BulkTrig.J039N7.Cos.out CRALP.BulkTrig.J039N8.Cos.out CRALP.BulkTrig.J039N9.Cos.out CRALP.BulkTrig.J039N2.Sin.out CRALP.BulkTrig.J039N3.Sin.out CRALP.BulkTrig.J039N4.Sin.out CRALP.BulkTrig.J039N5.Sin.out CRALP.BulkTrig.J039N7.Sin.out CRALP.BulkTrig.J039N8.Sin.out CRALP.BulkTrig.J039N9.Sin.out) lamBox039
    (esB true 39 (gdiv d039.im (twoV 39)) lamBox039)) (CRALP.NativeFormAttachment.hb046 true 39) :=
  hb_box true cmT039 pmpT039 lam039 esT039 (by decide +kernel)
noncomputable def rsB040 : Grid := gdiv d040.im (twoV 40)
def thB040 : Grid := thBox CRALP.BulkTrig.J040N2.Sin.out CRALP.BulkTrig.J040N3.Sin.out CRALP.BulkTrig.J040N4.Sin.out CRALP.BulkTrig.J040N5.Sin.out CRALP.BulkTrig.J040N7.Sin.out CRALP.BulkTrig.J040N8.Sin.out CRALP.BulkTrig.J040N9.Sin.out
noncomputable def aiB040 : Grid := aiBox false 40 rsB040 thB040
theorem ai040 : Encl aiB040 (CRALP.GammaEntries.AI false 40) := ai_box false rs040 th040
theorem hssD040 : Encl (hssDBox false 40 (pdBox 40 CRALP.BulkTrig.J040N2.Sin.out CRALP.BulkTrig.J040N3.Sin.out CRALP.BulkTrig.J040N4.Sin.out CRALP.BulkTrig.J040N5.Sin.out CRALP.BulkTrig.J040N7.Sin.out CRALP.BulkTrig.J040N8.Sin.out CRALP.BulkTrig.J040N9.Sin.out CRALP.BulkTrig.J040N2.Cos.out CRALP.BulkTrig.J040N3.Cos.out CRALP.BulkTrig.J040N4.Cos.out CRALP.BulkTrig.J040N5.Cos.out CRALP.BulkTrig.J040N7.Cos.out CRALP.BulkTrig.J040N8.Cos.out CRALP.BulkTrig.J040N9.Cos.out) (minus d040.re logPiBox) (r2sBox 40 d040))
    (CRALP.NativeFormAttachment.hss046 false 40 40) := hssD_box false pd040 gb040 r2s040
theorem hb040 : Encl (hbBox false 40 (cmBox false 40) (pmpBox false 40 CRALP.BulkTrig.J040N2.Cos.out CRALP.BulkTrig.J040N3.Cos.out CRALP.BulkTrig.J040N4.Cos.out CRALP.BulkTrig.J040N5.Cos.out CRALP.BulkTrig.J040N7.Cos.out CRALP.BulkTrig.J040N8.Cos.out CRALP.BulkTrig.J040N9.Cos.out CRALP.BulkTrig.J040N2.Sin.out CRALP.BulkTrig.J040N3.Sin.out CRALP.BulkTrig.J040N4.Sin.out CRALP.BulkTrig.J040N5.Sin.out CRALP.BulkTrig.J040N7.Sin.out CRALP.BulkTrig.J040N8.Sin.out CRALP.BulkTrig.J040N9.Sin.out) lamBox040
    (esB false 40 (gdiv d040.im (twoV 40)) lamBox040)) (CRALP.NativeFormAttachment.hb046 false 40) :=
  hb_box false cmF040 pmpF040 lam040 esF040 (by decide +kernel)
noncomputable def rsB041 : Grid := gdiv d041.im (twoV 41)
def thB041 : Grid := thBox CRALP.BulkTrig.J041N2.Sin.out CRALP.BulkTrig.J041N3.Sin.out CRALP.BulkTrig.J041N4.Sin.out CRALP.BulkTrig.J041N5.Sin.out CRALP.BulkTrig.J041N7.Sin.out CRALP.BulkTrig.J041N8.Sin.out CRALP.BulkTrig.J041N9.Sin.out
noncomputable def aiB041 : Grid := aiBox true 41 rsB041 thB041
theorem ai041 : Encl aiB041 (CRALP.GammaEntries.AI true 41) := ai_box true rs041 th041
theorem hssD041 : Encl (hssDBox true 41 (pdBox 41 CRALP.BulkTrig.J041N2.Sin.out CRALP.BulkTrig.J041N3.Sin.out CRALP.BulkTrig.J041N4.Sin.out CRALP.BulkTrig.J041N5.Sin.out CRALP.BulkTrig.J041N7.Sin.out CRALP.BulkTrig.J041N8.Sin.out CRALP.BulkTrig.J041N9.Sin.out CRALP.BulkTrig.J041N2.Cos.out CRALP.BulkTrig.J041N3.Cos.out CRALP.BulkTrig.J041N4.Cos.out CRALP.BulkTrig.J041N5.Cos.out CRALP.BulkTrig.J041N7.Cos.out CRALP.BulkTrig.J041N8.Cos.out CRALP.BulkTrig.J041N9.Cos.out) (minus d041.re logPiBox) (r2sBox 41 d041))
    (CRALP.NativeFormAttachment.hss046 true 41 41) := hssD_box true pd041 gb041 r2s041
theorem hb041 : Encl (hbBox true 41 (cmBox true 41) (pmpBox true 41 CRALP.BulkTrig.J041N2.Cos.out CRALP.BulkTrig.J041N3.Cos.out CRALP.BulkTrig.J041N4.Cos.out CRALP.BulkTrig.J041N5.Cos.out CRALP.BulkTrig.J041N7.Cos.out CRALP.BulkTrig.J041N8.Cos.out CRALP.BulkTrig.J041N9.Cos.out CRALP.BulkTrig.J041N2.Sin.out CRALP.BulkTrig.J041N3.Sin.out CRALP.BulkTrig.J041N4.Sin.out CRALP.BulkTrig.J041N5.Sin.out CRALP.BulkTrig.J041N7.Sin.out CRALP.BulkTrig.J041N8.Sin.out CRALP.BulkTrig.J041N9.Sin.out) lamBox041
    (esB true 41 (gdiv d041.im (twoV 41)) lamBox041)) (CRALP.NativeFormAttachment.hb046 true 41) :=
  hb_box true cmT041 pmpT041 lam041 esT041 (by decide +kernel)
noncomputable def rsB042 : Grid := gdiv d042.im (twoV 42)
def thB042 : Grid := thBox CRALP.BulkTrig.J042N2.Sin.out CRALP.BulkTrig.J042N3.Sin.out CRALP.BulkTrig.J042N4.Sin.out CRALP.BulkTrig.J042N5.Sin.out CRALP.BulkTrig.J042N7.Sin.out CRALP.BulkTrig.J042N8.Sin.out CRALP.BulkTrig.J042N9.Sin.out
noncomputable def aiB042 : Grid := aiBox false 42 rsB042 thB042
theorem ai042 : Encl aiB042 (CRALP.GammaEntries.AI false 42) := ai_box false rs042 th042
theorem hssD042 : Encl (hssDBox false 42 (pdBox 42 CRALP.BulkTrig.J042N2.Sin.out CRALP.BulkTrig.J042N3.Sin.out CRALP.BulkTrig.J042N4.Sin.out CRALP.BulkTrig.J042N5.Sin.out CRALP.BulkTrig.J042N7.Sin.out CRALP.BulkTrig.J042N8.Sin.out CRALP.BulkTrig.J042N9.Sin.out CRALP.BulkTrig.J042N2.Cos.out CRALP.BulkTrig.J042N3.Cos.out CRALP.BulkTrig.J042N4.Cos.out CRALP.BulkTrig.J042N5.Cos.out CRALP.BulkTrig.J042N7.Cos.out CRALP.BulkTrig.J042N8.Cos.out CRALP.BulkTrig.J042N9.Cos.out) (minus d042.re logPiBox) (r2sBox 42 d042))
    (CRALP.NativeFormAttachment.hss046 false 42 42) := hssD_box false pd042 gb042 r2s042
theorem hb042 : Encl (hbBox false 42 (cmBox false 42) (pmpBox false 42 CRALP.BulkTrig.J042N2.Cos.out CRALP.BulkTrig.J042N3.Cos.out CRALP.BulkTrig.J042N4.Cos.out CRALP.BulkTrig.J042N5.Cos.out CRALP.BulkTrig.J042N7.Cos.out CRALP.BulkTrig.J042N8.Cos.out CRALP.BulkTrig.J042N9.Cos.out CRALP.BulkTrig.J042N2.Sin.out CRALP.BulkTrig.J042N3.Sin.out CRALP.BulkTrig.J042N4.Sin.out CRALP.BulkTrig.J042N5.Sin.out CRALP.BulkTrig.J042N7.Sin.out CRALP.BulkTrig.J042N8.Sin.out CRALP.BulkTrig.J042N9.Sin.out) lamBox042
    (esB false 42 (gdiv d042.im (twoV 42)) lamBox042)) (CRALP.NativeFormAttachment.hb046 false 42) :=
  hb_box false cmF042 pmpF042 lam042 esF042 (by decide +kernel)
noncomputable def rsB043 : Grid := gdiv d043.im (twoV 43)
def thB043 : Grid := thBox CRALP.BulkTrig.J043N2.Sin.out CRALP.BulkTrig.J043N3.Sin.out CRALP.BulkTrig.J043N4.Sin.out CRALP.BulkTrig.J043N5.Sin.out CRALP.BulkTrig.J043N7.Sin.out CRALP.BulkTrig.J043N8.Sin.out CRALP.BulkTrig.J043N9.Sin.out
noncomputable def aiB043 : Grid := aiBox true 43 rsB043 thB043
theorem ai043 : Encl aiB043 (CRALP.GammaEntries.AI true 43) := ai_box true rs043 th043
theorem hssD043 : Encl (hssDBox true 43 (pdBox 43 CRALP.BulkTrig.J043N2.Sin.out CRALP.BulkTrig.J043N3.Sin.out CRALP.BulkTrig.J043N4.Sin.out CRALP.BulkTrig.J043N5.Sin.out CRALP.BulkTrig.J043N7.Sin.out CRALP.BulkTrig.J043N8.Sin.out CRALP.BulkTrig.J043N9.Sin.out CRALP.BulkTrig.J043N2.Cos.out CRALP.BulkTrig.J043N3.Cos.out CRALP.BulkTrig.J043N4.Cos.out CRALP.BulkTrig.J043N5.Cos.out CRALP.BulkTrig.J043N7.Cos.out CRALP.BulkTrig.J043N8.Cos.out CRALP.BulkTrig.J043N9.Cos.out) (minus d043.re logPiBox) (r2sBox 43 d043))
    (CRALP.NativeFormAttachment.hss046 true 43 43) := hssD_box true pd043 gb043 r2s043
theorem hb043 : Encl (hbBox true 43 (cmBox true 43) (pmpBox true 43 CRALP.BulkTrig.J043N2.Cos.out CRALP.BulkTrig.J043N3.Cos.out CRALP.BulkTrig.J043N4.Cos.out CRALP.BulkTrig.J043N5.Cos.out CRALP.BulkTrig.J043N7.Cos.out CRALP.BulkTrig.J043N8.Cos.out CRALP.BulkTrig.J043N9.Cos.out CRALP.BulkTrig.J043N2.Sin.out CRALP.BulkTrig.J043N3.Sin.out CRALP.BulkTrig.J043N4.Sin.out CRALP.BulkTrig.J043N5.Sin.out CRALP.BulkTrig.J043N7.Sin.out CRALP.BulkTrig.J043N8.Sin.out CRALP.BulkTrig.J043N9.Sin.out) lamBox043
    (esB true 43 (gdiv d043.im (twoV 43)) lamBox043)) (CRALP.NativeFormAttachment.hb046 true 43) :=
  hb_box true cmT043 pmpT043 lam043 esT043 (by decide +kernel)
noncomputable def rsB044 : Grid := gdiv d044.im (twoV 44)
def thB044 : Grid := thBox CRALP.BulkTrig.J044N2.Sin.out CRALP.BulkTrig.J044N3.Sin.out CRALP.BulkTrig.J044N4.Sin.out CRALP.BulkTrig.J044N5.Sin.out CRALP.BulkTrig.J044N7.Sin.out CRALP.BulkTrig.J044N8.Sin.out CRALP.BulkTrig.J044N9.Sin.out
noncomputable def aiB044 : Grid := aiBox false 44 rsB044 thB044
theorem ai044 : Encl aiB044 (CRALP.GammaEntries.AI false 44) := ai_box false rs044 th044
theorem hssD044 : Encl (hssDBox false 44 (pdBox 44 CRALP.BulkTrig.J044N2.Sin.out CRALP.BulkTrig.J044N3.Sin.out CRALP.BulkTrig.J044N4.Sin.out CRALP.BulkTrig.J044N5.Sin.out CRALP.BulkTrig.J044N7.Sin.out CRALP.BulkTrig.J044N8.Sin.out CRALP.BulkTrig.J044N9.Sin.out CRALP.BulkTrig.J044N2.Cos.out CRALP.BulkTrig.J044N3.Cos.out CRALP.BulkTrig.J044N4.Cos.out CRALP.BulkTrig.J044N5.Cos.out CRALP.BulkTrig.J044N7.Cos.out CRALP.BulkTrig.J044N8.Cos.out CRALP.BulkTrig.J044N9.Cos.out) (minus d044.re logPiBox) (r2sBox 44 d044))
    (CRALP.NativeFormAttachment.hss046 false 44 44) := hssD_box false pd044 gb044 r2s044
theorem hb044 : Encl (hbBox false 44 (cmBox false 44) (pmpBox false 44 CRALP.BulkTrig.J044N2.Cos.out CRALP.BulkTrig.J044N3.Cos.out CRALP.BulkTrig.J044N4.Cos.out CRALP.BulkTrig.J044N5.Cos.out CRALP.BulkTrig.J044N7.Cos.out CRALP.BulkTrig.J044N8.Cos.out CRALP.BulkTrig.J044N9.Cos.out CRALP.BulkTrig.J044N2.Sin.out CRALP.BulkTrig.J044N3.Sin.out CRALP.BulkTrig.J044N4.Sin.out CRALP.BulkTrig.J044N5.Sin.out CRALP.BulkTrig.J044N7.Sin.out CRALP.BulkTrig.J044N8.Sin.out CRALP.BulkTrig.J044N9.Sin.out) lamBox044
    (esB false 44 (gdiv d044.im (twoV 44)) lamBox044)) (CRALP.NativeFormAttachment.hb046 false 44) :=
  hb_box false cmF044 pmpF044 lam044 esF044 (by decide +kernel)
noncomputable def rsB045 : Grid := gdiv d045.im (twoV 45)
def thB045 : Grid := thBox CRALP.BulkTrig.J045N2.Sin.out CRALP.BulkTrig.J045N3.Sin.out CRALP.BulkTrig.J045N4.Sin.out CRALP.BulkTrig.J045N5.Sin.out CRALP.BulkTrig.J045N7.Sin.out CRALP.BulkTrig.J045N8.Sin.out CRALP.BulkTrig.J045N9.Sin.out
noncomputable def aiB045 : Grid := aiBox true 45 rsB045 thB045
theorem ai045 : Encl aiB045 (CRALP.GammaEntries.AI true 45) := ai_box true rs045 th045
theorem hssD045 : Encl (hssDBox true 45 (pdBox 45 CRALP.BulkTrig.J045N2.Sin.out CRALP.BulkTrig.J045N3.Sin.out CRALP.BulkTrig.J045N4.Sin.out CRALP.BulkTrig.J045N5.Sin.out CRALP.BulkTrig.J045N7.Sin.out CRALP.BulkTrig.J045N8.Sin.out CRALP.BulkTrig.J045N9.Sin.out CRALP.BulkTrig.J045N2.Cos.out CRALP.BulkTrig.J045N3.Cos.out CRALP.BulkTrig.J045N4.Cos.out CRALP.BulkTrig.J045N5.Cos.out CRALP.BulkTrig.J045N7.Cos.out CRALP.BulkTrig.J045N8.Cos.out CRALP.BulkTrig.J045N9.Cos.out) (minus d045.re logPiBox) (r2sBox 45 d045))
    (CRALP.NativeFormAttachment.hss046 true 45 45) := hssD_box true pd045 gb045 r2s045
theorem hb045 : Encl (hbBox true 45 (cmBox true 45) (pmpBox true 45 CRALP.BulkTrig.J045N2.Cos.out CRALP.BulkTrig.J045N3.Cos.out CRALP.BulkTrig.J045N4.Cos.out CRALP.BulkTrig.J045N5.Cos.out CRALP.BulkTrig.J045N7.Cos.out CRALP.BulkTrig.J045N8.Cos.out CRALP.BulkTrig.J045N9.Cos.out CRALP.BulkTrig.J045N2.Sin.out CRALP.BulkTrig.J045N3.Sin.out CRALP.BulkTrig.J045N4.Sin.out CRALP.BulkTrig.J045N5.Sin.out CRALP.BulkTrig.J045N7.Sin.out CRALP.BulkTrig.J045N8.Sin.out CRALP.BulkTrig.J045N9.Sin.out) lamBox045
    (esB true 45 (gdiv d045.im (twoV 45)) lamBox045)) (CRALP.NativeFormAttachment.hb046 true 45) :=
  hb_box true cmT045 pmpT045 lam045 esT045 (by decide +kernel)
noncomputable def rsB046 : Grid := gdiv d046.im (twoV 46)
def thB046 : Grid := thBox CRALP.BulkTrig.J046N2.Sin.out CRALP.BulkTrig.J046N3.Sin.out CRALP.BulkTrig.J046N4.Sin.out CRALP.BulkTrig.J046N5.Sin.out CRALP.BulkTrig.J046N7.Sin.out CRALP.BulkTrig.J046N8.Sin.out CRALP.BulkTrig.J046N9.Sin.out
noncomputable def aiB046 : Grid := aiBox false 46 rsB046 thB046
theorem ai046 : Encl aiB046 (CRALP.GammaEntries.AI false 46) := ai_box false rs046 th046
theorem hssD046 : Encl (hssDBox false 46 (pdBox 46 CRALP.BulkTrig.J046N2.Sin.out CRALP.BulkTrig.J046N3.Sin.out CRALP.BulkTrig.J046N4.Sin.out CRALP.BulkTrig.J046N5.Sin.out CRALP.BulkTrig.J046N7.Sin.out CRALP.BulkTrig.J046N8.Sin.out CRALP.BulkTrig.J046N9.Sin.out CRALP.BulkTrig.J046N2.Cos.out CRALP.BulkTrig.J046N3.Cos.out CRALP.BulkTrig.J046N4.Cos.out CRALP.BulkTrig.J046N5.Cos.out CRALP.BulkTrig.J046N7.Cos.out CRALP.BulkTrig.J046N8.Cos.out CRALP.BulkTrig.J046N9.Cos.out) (minus d046.re logPiBox) (r2sBox 46 d046))
    (CRALP.NativeFormAttachment.hss046 false 46 46) := hssD_box false pd046 gb046 r2s046
theorem hb046 : Encl (hbBox false 46 (cmBox false 46) (pmpBox false 46 CRALP.BulkTrig.J046N2.Cos.out CRALP.BulkTrig.J046N3.Cos.out CRALP.BulkTrig.J046N4.Cos.out CRALP.BulkTrig.J046N5.Cos.out CRALP.BulkTrig.J046N7.Cos.out CRALP.BulkTrig.J046N8.Cos.out CRALP.BulkTrig.J046N9.Cos.out CRALP.BulkTrig.J046N2.Sin.out CRALP.BulkTrig.J046N3.Sin.out CRALP.BulkTrig.J046N4.Sin.out CRALP.BulkTrig.J046N5.Sin.out CRALP.BulkTrig.J046N7.Sin.out CRALP.BulkTrig.J046N8.Sin.out CRALP.BulkTrig.J046N9.Sin.out) lamBox046
    (esB false 46 (gdiv d046.im (twoV 46)) lamBox046)) (CRALP.NativeFormAttachment.hb046 false 46) :=
  hb_box false cmF046 pmpF046 lam046 esF046 (by decide +kernel)
noncomputable def rsB047 : Grid := gdiv d047.im (twoV 47)
def thB047 : Grid := thBox CRALP.BulkTrig.J047N2.Sin.out CRALP.BulkTrig.J047N3.Sin.out CRALP.BulkTrig.J047N4.Sin.out CRALP.BulkTrig.J047N5.Sin.out CRALP.BulkTrig.J047N7.Sin.out CRALP.BulkTrig.J047N8.Sin.out CRALP.BulkTrig.J047N9.Sin.out
noncomputable def aiB047 : Grid := aiBox true 47 rsB047 thB047
theorem ai047 : Encl aiB047 (CRALP.GammaEntries.AI true 47) := ai_box true rs047 th047
theorem hssD047 : Encl (hssDBox true 47 (pdBox 47 CRALP.BulkTrig.J047N2.Sin.out CRALP.BulkTrig.J047N3.Sin.out CRALP.BulkTrig.J047N4.Sin.out CRALP.BulkTrig.J047N5.Sin.out CRALP.BulkTrig.J047N7.Sin.out CRALP.BulkTrig.J047N8.Sin.out CRALP.BulkTrig.J047N9.Sin.out CRALP.BulkTrig.J047N2.Cos.out CRALP.BulkTrig.J047N3.Cos.out CRALP.BulkTrig.J047N4.Cos.out CRALP.BulkTrig.J047N5.Cos.out CRALP.BulkTrig.J047N7.Cos.out CRALP.BulkTrig.J047N8.Cos.out CRALP.BulkTrig.J047N9.Cos.out) (minus d047.re logPiBox) (r2sBox 47 d047))
    (CRALP.NativeFormAttachment.hss046 true 47 47) := hssD_box true pd047 gb047 r2s047
theorem hb047 : Encl (hbBox true 47 (cmBox true 47) (pmpBox true 47 CRALP.BulkTrig.J047N2.Cos.out CRALP.BulkTrig.J047N3.Cos.out CRALP.BulkTrig.J047N4.Cos.out CRALP.BulkTrig.J047N5.Cos.out CRALP.BulkTrig.J047N7.Cos.out CRALP.BulkTrig.J047N8.Cos.out CRALP.BulkTrig.J047N9.Cos.out CRALP.BulkTrig.J047N2.Sin.out CRALP.BulkTrig.J047N3.Sin.out CRALP.BulkTrig.J047N4.Sin.out CRALP.BulkTrig.J047N5.Sin.out CRALP.BulkTrig.J047N7.Sin.out CRALP.BulkTrig.J047N8.Sin.out CRALP.BulkTrig.J047N9.Sin.out) lamBox047
    (esB true 47 (gdiv d047.im (twoV 47)) lamBox047)) (CRALP.NativeFormAttachment.hb046 true 47) :=
  hb_box true cmT047 pmpT047 lam047 esT047 (by decide +kernel)
noncomputable def rsB048 : Grid := gdiv d048.im (twoV 48)
def thB048 : Grid := thBox CRALP.BulkTrig.J048N2.Sin.out CRALP.BulkTrig.J048N3.Sin.out CRALP.BulkTrig.J048N4.Sin.out CRALP.BulkTrig.J048N5.Sin.out CRALP.BulkTrig.J048N7.Sin.out CRALP.BulkTrig.J048N8.Sin.out CRALP.BulkTrig.J048N9.Sin.out
noncomputable def aiB048 : Grid := aiBox false 48 rsB048 thB048
theorem ai048 : Encl aiB048 (CRALP.GammaEntries.AI false 48) := ai_box false rs048 th048
theorem hssD048 : Encl (hssDBox false 48 (pdBox 48 CRALP.BulkTrig.J048N2.Sin.out CRALP.BulkTrig.J048N3.Sin.out CRALP.BulkTrig.J048N4.Sin.out CRALP.BulkTrig.J048N5.Sin.out CRALP.BulkTrig.J048N7.Sin.out CRALP.BulkTrig.J048N8.Sin.out CRALP.BulkTrig.J048N9.Sin.out CRALP.BulkTrig.J048N2.Cos.out CRALP.BulkTrig.J048N3.Cos.out CRALP.BulkTrig.J048N4.Cos.out CRALP.BulkTrig.J048N5.Cos.out CRALP.BulkTrig.J048N7.Cos.out CRALP.BulkTrig.J048N8.Cos.out CRALP.BulkTrig.J048N9.Cos.out) (minus d048.re logPiBox) (r2sBox 48 d048))
    (CRALP.NativeFormAttachment.hss046 false 48 48) := hssD_box false pd048 gb048 r2s048
theorem hb048 : Encl (hbBox false 48 (cmBox false 48) (pmpBox false 48 CRALP.BulkTrig.J048N2.Cos.out CRALP.BulkTrig.J048N3.Cos.out CRALP.BulkTrig.J048N4.Cos.out CRALP.BulkTrig.J048N5.Cos.out CRALP.BulkTrig.J048N7.Cos.out CRALP.BulkTrig.J048N8.Cos.out CRALP.BulkTrig.J048N9.Cos.out CRALP.BulkTrig.J048N2.Sin.out CRALP.BulkTrig.J048N3.Sin.out CRALP.BulkTrig.J048N4.Sin.out CRALP.BulkTrig.J048N5.Sin.out CRALP.BulkTrig.J048N7.Sin.out CRALP.BulkTrig.J048N8.Sin.out CRALP.BulkTrig.J048N9.Sin.out) lamBox048
    (esB false 48 (gdiv d048.im (twoV 48)) lamBox048)) (CRALP.NativeFormAttachment.hb046 false 48) :=
  hb_box false cmF048 pmpF048 lam048 esF048 (by decide +kernel)
noncomputable def rsB049 : Grid := gdiv d049.im (twoV 49)
def thB049 : Grid := thBox CRALP.BulkTrig.J049N2.Sin.out CRALP.BulkTrig.J049N3.Sin.out CRALP.BulkTrig.J049N4.Sin.out CRALP.BulkTrig.J049N5.Sin.out CRALP.BulkTrig.J049N7.Sin.out CRALP.BulkTrig.J049N8.Sin.out CRALP.BulkTrig.J049N9.Sin.out
noncomputable def aiB049 : Grid := aiBox true 49 rsB049 thB049
theorem ai049 : Encl aiB049 (CRALP.GammaEntries.AI true 49) := ai_box true rs049 th049
theorem hssD049 : Encl (hssDBox true 49 (pdBox 49 CRALP.BulkTrig.J049N2.Sin.out CRALP.BulkTrig.J049N3.Sin.out CRALP.BulkTrig.J049N4.Sin.out CRALP.BulkTrig.J049N5.Sin.out CRALP.BulkTrig.J049N7.Sin.out CRALP.BulkTrig.J049N8.Sin.out CRALP.BulkTrig.J049N9.Sin.out CRALP.BulkTrig.J049N2.Cos.out CRALP.BulkTrig.J049N3.Cos.out CRALP.BulkTrig.J049N4.Cos.out CRALP.BulkTrig.J049N5.Cos.out CRALP.BulkTrig.J049N7.Cos.out CRALP.BulkTrig.J049N8.Cos.out CRALP.BulkTrig.J049N9.Cos.out) (minus d049.re logPiBox) (r2sBox 49 d049))
    (CRALP.NativeFormAttachment.hss046 true 49 49) := hssD_box true pd049 gb049 r2s049
theorem hb049 : Encl (hbBox true 49 (cmBox true 49) (pmpBox true 49 CRALP.BulkTrig.J049N2.Cos.out CRALP.BulkTrig.J049N3.Cos.out CRALP.BulkTrig.J049N4.Cos.out CRALP.BulkTrig.J049N5.Cos.out CRALP.BulkTrig.J049N7.Cos.out CRALP.BulkTrig.J049N8.Cos.out CRALP.BulkTrig.J049N9.Cos.out CRALP.BulkTrig.J049N2.Sin.out CRALP.BulkTrig.J049N3.Sin.out CRALP.BulkTrig.J049N4.Sin.out CRALP.BulkTrig.J049N5.Sin.out CRALP.BulkTrig.J049N7.Sin.out CRALP.BulkTrig.J049N8.Sin.out CRALP.BulkTrig.J049N9.Sin.out) lamBox049
    (esB true 49 (gdiv d049.im (twoV 49)) lamBox049)) (CRALP.NativeFormAttachment.hb046 true 49) :=
  hb_box true cmT049 pmpT049 lam049 esT049 (by decide +kernel)
noncomputable def rsB050 : Grid := gdiv d050.im (twoV 50)
def thB050 : Grid := thBox CRALP.BulkTrig.J050N2.Sin.out CRALP.BulkTrig.J050N3.Sin.out CRALP.BulkTrig.J050N4.Sin.out CRALP.BulkTrig.J050N5.Sin.out CRALP.BulkTrig.J050N7.Sin.out CRALP.BulkTrig.J050N8.Sin.out CRALP.BulkTrig.J050N9.Sin.out
noncomputable def aiB050 : Grid := aiBox false 50 rsB050 thB050
theorem ai050 : Encl aiB050 (CRALP.GammaEntries.AI false 50) := ai_box false rs050 th050
theorem hssD050 : Encl (hssDBox false 50 (pdBox 50 CRALP.BulkTrig.J050N2.Sin.out CRALP.BulkTrig.J050N3.Sin.out CRALP.BulkTrig.J050N4.Sin.out CRALP.BulkTrig.J050N5.Sin.out CRALP.BulkTrig.J050N7.Sin.out CRALP.BulkTrig.J050N8.Sin.out CRALP.BulkTrig.J050N9.Sin.out CRALP.BulkTrig.J050N2.Cos.out CRALP.BulkTrig.J050N3.Cos.out CRALP.BulkTrig.J050N4.Cos.out CRALP.BulkTrig.J050N5.Cos.out CRALP.BulkTrig.J050N7.Cos.out CRALP.BulkTrig.J050N8.Cos.out CRALP.BulkTrig.J050N9.Cos.out) (minus d050.re logPiBox) (r2sBox 50 d050))
    (CRALP.NativeFormAttachment.hss046 false 50 50) := hssD_box false pd050 gb050 r2s050
theorem hb050 : Encl (hbBox false 50 (cmBox false 50) (pmpBox false 50 CRALP.BulkTrig.J050N2.Cos.out CRALP.BulkTrig.J050N3.Cos.out CRALP.BulkTrig.J050N4.Cos.out CRALP.BulkTrig.J050N5.Cos.out CRALP.BulkTrig.J050N7.Cos.out CRALP.BulkTrig.J050N8.Cos.out CRALP.BulkTrig.J050N9.Cos.out CRALP.BulkTrig.J050N2.Sin.out CRALP.BulkTrig.J050N3.Sin.out CRALP.BulkTrig.J050N4.Sin.out CRALP.BulkTrig.J050N5.Sin.out CRALP.BulkTrig.J050N7.Sin.out CRALP.BulkTrig.J050N8.Sin.out CRALP.BulkTrig.J050N9.Sin.out) lamBox050
    (esB false 50 (gdiv d050.im (twoV 50)) lamBox050)) (CRALP.NativeFormAttachment.hb046 false 50) :=
  hb_box false cmF050 pmpF050 lam050 esF050 (by decide +kernel)
noncomputable def rsB051 : Grid := gdiv d051.im (twoV 51)
def thB051 : Grid := thBox CRALP.BulkTrig.J051N2.Sin.out CRALP.BulkTrig.J051N3.Sin.out CRALP.BulkTrig.J051N4.Sin.out CRALP.BulkTrig.J051N5.Sin.out CRALP.BulkTrig.J051N7.Sin.out CRALP.BulkTrig.J051N8.Sin.out CRALP.BulkTrig.J051N9.Sin.out
noncomputable def aiB051 : Grid := aiBox true 51 rsB051 thB051
theorem ai051 : Encl aiB051 (CRALP.GammaEntries.AI true 51) := ai_box true rs051 th051
theorem hssD051 : Encl (hssDBox true 51 (pdBox 51 CRALP.BulkTrig.J051N2.Sin.out CRALP.BulkTrig.J051N3.Sin.out CRALP.BulkTrig.J051N4.Sin.out CRALP.BulkTrig.J051N5.Sin.out CRALP.BulkTrig.J051N7.Sin.out CRALP.BulkTrig.J051N8.Sin.out CRALP.BulkTrig.J051N9.Sin.out CRALP.BulkTrig.J051N2.Cos.out CRALP.BulkTrig.J051N3.Cos.out CRALP.BulkTrig.J051N4.Cos.out CRALP.BulkTrig.J051N5.Cos.out CRALP.BulkTrig.J051N7.Cos.out CRALP.BulkTrig.J051N8.Cos.out CRALP.BulkTrig.J051N9.Cos.out) (minus d051.re logPiBox) (r2sBox 51 d051))
    (CRALP.NativeFormAttachment.hss046 true 51 51) := hssD_box true pd051 gb051 r2s051
theorem hb051 : Encl (hbBox true 51 (cmBox true 51) (pmpBox true 51 CRALP.BulkTrig.J051N2.Cos.out CRALP.BulkTrig.J051N3.Cos.out CRALP.BulkTrig.J051N4.Cos.out CRALP.BulkTrig.J051N5.Cos.out CRALP.BulkTrig.J051N7.Cos.out CRALP.BulkTrig.J051N8.Cos.out CRALP.BulkTrig.J051N9.Cos.out CRALP.BulkTrig.J051N2.Sin.out CRALP.BulkTrig.J051N3.Sin.out CRALP.BulkTrig.J051N4.Sin.out CRALP.BulkTrig.J051N5.Sin.out CRALP.BulkTrig.J051N7.Sin.out CRALP.BulkTrig.J051N8.Sin.out CRALP.BulkTrig.J051N9.Sin.out) lamBox051
    (esB true 51 (gdiv d051.im (twoV 51)) lamBox051)) (CRALP.NativeFormAttachment.hb046 true 51) :=
  hb_box true cmT051 pmpT051 lam051 esT051 (by decide +kernel)
noncomputable def rsB052 : Grid := gdiv d052.im (twoV 52)
def thB052 : Grid := thBox CRALP.BulkTrig.J052N2.Sin.out CRALP.BulkTrig.J052N3.Sin.out CRALP.BulkTrig.J052N4.Sin.out CRALP.BulkTrig.J052N5.Sin.out CRALP.BulkTrig.J052N7.Sin.out CRALP.BulkTrig.J052N8.Sin.out CRALP.BulkTrig.J052N9.Sin.out
noncomputable def aiB052 : Grid := aiBox false 52 rsB052 thB052
theorem ai052 : Encl aiB052 (CRALP.GammaEntries.AI false 52) := ai_box false rs052 th052
theorem hssD052 : Encl (hssDBox false 52 (pdBox 52 CRALP.BulkTrig.J052N2.Sin.out CRALP.BulkTrig.J052N3.Sin.out CRALP.BulkTrig.J052N4.Sin.out CRALP.BulkTrig.J052N5.Sin.out CRALP.BulkTrig.J052N7.Sin.out CRALP.BulkTrig.J052N8.Sin.out CRALP.BulkTrig.J052N9.Sin.out CRALP.BulkTrig.J052N2.Cos.out CRALP.BulkTrig.J052N3.Cos.out CRALP.BulkTrig.J052N4.Cos.out CRALP.BulkTrig.J052N5.Cos.out CRALP.BulkTrig.J052N7.Cos.out CRALP.BulkTrig.J052N8.Cos.out CRALP.BulkTrig.J052N9.Cos.out) (minus d052.re logPiBox) (r2sBox 52 d052))
    (CRALP.NativeFormAttachment.hss046 false 52 52) := hssD_box false pd052 gb052 r2s052
theorem hb052 : Encl (hbBox false 52 (cmBox false 52) (pmpBox false 52 CRALP.BulkTrig.J052N2.Cos.out CRALP.BulkTrig.J052N3.Cos.out CRALP.BulkTrig.J052N4.Cos.out CRALP.BulkTrig.J052N5.Cos.out CRALP.BulkTrig.J052N7.Cos.out CRALP.BulkTrig.J052N8.Cos.out CRALP.BulkTrig.J052N9.Cos.out CRALP.BulkTrig.J052N2.Sin.out CRALP.BulkTrig.J052N3.Sin.out CRALP.BulkTrig.J052N4.Sin.out CRALP.BulkTrig.J052N5.Sin.out CRALP.BulkTrig.J052N7.Sin.out CRALP.BulkTrig.J052N8.Sin.out CRALP.BulkTrig.J052N9.Sin.out) lamBox052
    (esB false 52 (gdiv d052.im (twoV 52)) lamBox052)) (CRALP.NativeFormAttachment.hb046 false 52) :=
  hb_box false cmF052 pmpF052 lam052 esF052 (by decide +kernel)
noncomputable def rsB053 : Grid := gdiv d053.im (twoV 53)
def thB053 : Grid := thBox CRALP.BulkTrig.J053N2.Sin.out CRALP.BulkTrig.J053N3.Sin.out CRALP.BulkTrig.J053N4.Sin.out CRALP.BulkTrig.J053N5.Sin.out CRALP.BulkTrig.J053N7.Sin.out CRALP.BulkTrig.J053N8.Sin.out CRALP.BulkTrig.J053N9.Sin.out
noncomputable def aiB053 : Grid := aiBox true 53 rsB053 thB053
theorem ai053 : Encl aiB053 (CRALP.GammaEntries.AI true 53) := ai_box true rs053 th053
theorem hssD053 : Encl (hssDBox true 53 (pdBox 53 CRALP.BulkTrig.J053N2.Sin.out CRALP.BulkTrig.J053N3.Sin.out CRALP.BulkTrig.J053N4.Sin.out CRALP.BulkTrig.J053N5.Sin.out CRALP.BulkTrig.J053N7.Sin.out CRALP.BulkTrig.J053N8.Sin.out CRALP.BulkTrig.J053N9.Sin.out CRALP.BulkTrig.J053N2.Cos.out CRALP.BulkTrig.J053N3.Cos.out CRALP.BulkTrig.J053N4.Cos.out CRALP.BulkTrig.J053N5.Cos.out CRALP.BulkTrig.J053N7.Cos.out CRALP.BulkTrig.J053N8.Cos.out CRALP.BulkTrig.J053N9.Cos.out) (minus d053.re logPiBox) (r2sBox 53 d053))
    (CRALP.NativeFormAttachment.hss046 true 53 53) := hssD_box true pd053 gb053 r2s053
theorem hb053 : Encl (hbBox true 53 (cmBox true 53) (pmpBox true 53 CRALP.BulkTrig.J053N2.Cos.out CRALP.BulkTrig.J053N3.Cos.out CRALP.BulkTrig.J053N4.Cos.out CRALP.BulkTrig.J053N5.Cos.out CRALP.BulkTrig.J053N7.Cos.out CRALP.BulkTrig.J053N8.Cos.out CRALP.BulkTrig.J053N9.Cos.out CRALP.BulkTrig.J053N2.Sin.out CRALP.BulkTrig.J053N3.Sin.out CRALP.BulkTrig.J053N4.Sin.out CRALP.BulkTrig.J053N5.Sin.out CRALP.BulkTrig.J053N7.Sin.out CRALP.BulkTrig.J053N8.Sin.out CRALP.BulkTrig.J053N9.Sin.out) lamBox053
    (esB true 53 (gdiv d053.im (twoV 53)) lamBox053)) (CRALP.NativeFormAttachment.hb046 true 53) :=
  hb_box true cmT053 pmpT053 lam053 esT053 (by decide +kernel)
noncomputable def rsB054 : Grid := gdiv d054.im (twoV 54)
def thB054 : Grid := thBox CRALP.BulkTrig.J054N2.Sin.out CRALP.BulkTrig.J054N3.Sin.out CRALP.BulkTrig.J054N4.Sin.out CRALP.BulkTrig.J054N5.Sin.out CRALP.BulkTrig.J054N7.Sin.out CRALP.BulkTrig.J054N8.Sin.out CRALP.BulkTrig.J054N9.Sin.out
noncomputable def aiB054 : Grid := aiBox false 54 rsB054 thB054
theorem ai054 : Encl aiB054 (CRALP.GammaEntries.AI false 54) := ai_box false rs054 th054
theorem hssD054 : Encl (hssDBox false 54 (pdBox 54 CRALP.BulkTrig.J054N2.Sin.out CRALP.BulkTrig.J054N3.Sin.out CRALP.BulkTrig.J054N4.Sin.out CRALP.BulkTrig.J054N5.Sin.out CRALP.BulkTrig.J054N7.Sin.out CRALP.BulkTrig.J054N8.Sin.out CRALP.BulkTrig.J054N9.Sin.out CRALP.BulkTrig.J054N2.Cos.out CRALP.BulkTrig.J054N3.Cos.out CRALP.BulkTrig.J054N4.Cos.out CRALP.BulkTrig.J054N5.Cos.out CRALP.BulkTrig.J054N7.Cos.out CRALP.BulkTrig.J054N8.Cos.out CRALP.BulkTrig.J054N9.Cos.out) (minus d054.re logPiBox) (r2sBox 54 d054))
    (CRALP.NativeFormAttachment.hss046 false 54 54) := hssD_box false pd054 gb054 r2s054
theorem hb054 : Encl (hbBox false 54 (cmBox false 54) (pmpBox false 54 CRALP.BulkTrig.J054N2.Cos.out CRALP.BulkTrig.J054N3.Cos.out CRALP.BulkTrig.J054N4.Cos.out CRALP.BulkTrig.J054N5.Cos.out CRALP.BulkTrig.J054N7.Cos.out CRALP.BulkTrig.J054N8.Cos.out CRALP.BulkTrig.J054N9.Cos.out CRALP.BulkTrig.J054N2.Sin.out CRALP.BulkTrig.J054N3.Sin.out CRALP.BulkTrig.J054N4.Sin.out CRALP.BulkTrig.J054N5.Sin.out CRALP.BulkTrig.J054N7.Sin.out CRALP.BulkTrig.J054N8.Sin.out CRALP.BulkTrig.J054N9.Sin.out) lamBox054
    (esB false 54 (gdiv d054.im (twoV 54)) lamBox054)) (CRALP.NativeFormAttachment.hb046 false 54) :=
  hb_box false cmF054 pmpF054 lam054 esF054 (by decide +kernel)
noncomputable def rsB055 : Grid := gdiv d055.im (twoV 55)
def thB055 : Grid := thBox CRALP.BulkTrig.J055N2.Sin.out CRALP.BulkTrig.J055N3.Sin.out CRALP.BulkTrig.J055N4.Sin.out CRALP.BulkTrig.J055N5.Sin.out CRALP.BulkTrig.J055N7.Sin.out CRALP.BulkTrig.J055N8.Sin.out CRALP.BulkTrig.J055N9.Sin.out
noncomputable def aiB055 : Grid := aiBox true 55 rsB055 thB055
theorem ai055 : Encl aiB055 (CRALP.GammaEntries.AI true 55) := ai_box true rs055 th055
theorem hssD055 : Encl (hssDBox true 55 (pdBox 55 CRALP.BulkTrig.J055N2.Sin.out CRALP.BulkTrig.J055N3.Sin.out CRALP.BulkTrig.J055N4.Sin.out CRALP.BulkTrig.J055N5.Sin.out CRALP.BulkTrig.J055N7.Sin.out CRALP.BulkTrig.J055N8.Sin.out CRALP.BulkTrig.J055N9.Sin.out CRALP.BulkTrig.J055N2.Cos.out CRALP.BulkTrig.J055N3.Cos.out CRALP.BulkTrig.J055N4.Cos.out CRALP.BulkTrig.J055N5.Cos.out CRALP.BulkTrig.J055N7.Cos.out CRALP.BulkTrig.J055N8.Cos.out CRALP.BulkTrig.J055N9.Cos.out) (minus d055.re logPiBox) (r2sBox 55 d055))
    (CRALP.NativeFormAttachment.hss046 true 55 55) := hssD_box true pd055 gb055 r2s055
theorem hb055 : Encl (hbBox true 55 (cmBox true 55) (pmpBox true 55 CRALP.BulkTrig.J055N2.Cos.out CRALP.BulkTrig.J055N3.Cos.out CRALP.BulkTrig.J055N4.Cos.out CRALP.BulkTrig.J055N5.Cos.out CRALP.BulkTrig.J055N7.Cos.out CRALP.BulkTrig.J055N8.Cos.out CRALP.BulkTrig.J055N9.Cos.out CRALP.BulkTrig.J055N2.Sin.out CRALP.BulkTrig.J055N3.Sin.out CRALP.BulkTrig.J055N4.Sin.out CRALP.BulkTrig.J055N5.Sin.out CRALP.BulkTrig.J055N7.Sin.out CRALP.BulkTrig.J055N8.Sin.out CRALP.BulkTrig.J055N9.Sin.out) lamBox055
    (esB true 55 (gdiv d055.im (twoV 55)) lamBox055)) (CRALP.NativeFormAttachment.hb046 true 55) :=
  hb_box true cmT055 pmpT055 lam055 esT055 (by decide +kernel)
noncomputable def rsB056 : Grid := gdiv d056.im (twoV 56)
def thB056 : Grid := thBox CRALP.BulkTrig.J056N2.Sin.out CRALP.BulkTrig.J056N3.Sin.out CRALP.BulkTrig.J056N4.Sin.out CRALP.BulkTrig.J056N5.Sin.out CRALP.BulkTrig.J056N7.Sin.out CRALP.BulkTrig.J056N8.Sin.out CRALP.BulkTrig.J056N9.Sin.out
noncomputable def aiB056 : Grid := aiBox false 56 rsB056 thB056
theorem ai056 : Encl aiB056 (CRALP.GammaEntries.AI false 56) := ai_box false rs056 th056
theorem hssD056 : Encl (hssDBox false 56 (pdBox 56 CRALP.BulkTrig.J056N2.Sin.out CRALP.BulkTrig.J056N3.Sin.out CRALP.BulkTrig.J056N4.Sin.out CRALP.BulkTrig.J056N5.Sin.out CRALP.BulkTrig.J056N7.Sin.out CRALP.BulkTrig.J056N8.Sin.out CRALP.BulkTrig.J056N9.Sin.out CRALP.BulkTrig.J056N2.Cos.out CRALP.BulkTrig.J056N3.Cos.out CRALP.BulkTrig.J056N4.Cos.out CRALP.BulkTrig.J056N5.Cos.out CRALP.BulkTrig.J056N7.Cos.out CRALP.BulkTrig.J056N8.Cos.out CRALP.BulkTrig.J056N9.Cos.out) (minus d056.re logPiBox) (r2sBox 56 d056))
    (CRALP.NativeFormAttachment.hss046 false 56 56) := hssD_box false pd056 gb056 r2s056
theorem hb056 : Encl (hbBox false 56 (cmBox false 56) (pmpBox false 56 CRALP.BulkTrig.J056N2.Cos.out CRALP.BulkTrig.J056N3.Cos.out CRALP.BulkTrig.J056N4.Cos.out CRALP.BulkTrig.J056N5.Cos.out CRALP.BulkTrig.J056N7.Cos.out CRALP.BulkTrig.J056N8.Cos.out CRALP.BulkTrig.J056N9.Cos.out CRALP.BulkTrig.J056N2.Sin.out CRALP.BulkTrig.J056N3.Sin.out CRALP.BulkTrig.J056N4.Sin.out CRALP.BulkTrig.J056N5.Sin.out CRALP.BulkTrig.J056N7.Sin.out CRALP.BulkTrig.J056N8.Sin.out CRALP.BulkTrig.J056N9.Sin.out) lamBox056
    (esB false 56 (gdiv d056.im (twoV 56)) lamBox056)) (CRALP.NativeFormAttachment.hb046 false 56) :=
  hb_box false cmF056 pmpF056 lam056 esF056 (by decide +kernel)
noncomputable def rsB057 : Grid := gdiv d057.im (twoV 57)
def thB057 : Grid := thBox CRALP.BulkTrig.J057N2.Sin.out CRALP.BulkTrig.J057N3.Sin.out CRALP.BulkTrig.J057N4.Sin.out CRALP.BulkTrig.J057N5.Sin.out CRALP.BulkTrig.J057N7.Sin.out CRALP.BulkTrig.J057N8.Sin.out CRALP.BulkTrig.J057N9.Sin.out
noncomputable def aiB057 : Grid := aiBox true 57 rsB057 thB057
theorem ai057 : Encl aiB057 (CRALP.GammaEntries.AI true 57) := ai_box true rs057 th057
theorem hssD057 : Encl (hssDBox true 57 (pdBox 57 CRALP.BulkTrig.J057N2.Sin.out CRALP.BulkTrig.J057N3.Sin.out CRALP.BulkTrig.J057N4.Sin.out CRALP.BulkTrig.J057N5.Sin.out CRALP.BulkTrig.J057N7.Sin.out CRALP.BulkTrig.J057N8.Sin.out CRALP.BulkTrig.J057N9.Sin.out CRALP.BulkTrig.J057N2.Cos.out CRALP.BulkTrig.J057N3.Cos.out CRALP.BulkTrig.J057N4.Cos.out CRALP.BulkTrig.J057N5.Cos.out CRALP.BulkTrig.J057N7.Cos.out CRALP.BulkTrig.J057N8.Cos.out CRALP.BulkTrig.J057N9.Cos.out) (minus d057.re logPiBox) (r2sBox 57 d057))
    (CRALP.NativeFormAttachment.hss046 true 57 57) := hssD_box true pd057 gb057 r2s057
theorem hb057 : Encl (hbBox true 57 (cmBox true 57) (pmpBox true 57 CRALP.BulkTrig.J057N2.Cos.out CRALP.BulkTrig.J057N3.Cos.out CRALP.BulkTrig.J057N4.Cos.out CRALP.BulkTrig.J057N5.Cos.out CRALP.BulkTrig.J057N7.Cos.out CRALP.BulkTrig.J057N8.Cos.out CRALP.BulkTrig.J057N9.Cos.out CRALP.BulkTrig.J057N2.Sin.out CRALP.BulkTrig.J057N3.Sin.out CRALP.BulkTrig.J057N4.Sin.out CRALP.BulkTrig.J057N5.Sin.out CRALP.BulkTrig.J057N7.Sin.out CRALP.BulkTrig.J057N8.Sin.out CRALP.BulkTrig.J057N9.Sin.out) lamBox057
    (esB true 57 (gdiv d057.im (twoV 57)) lamBox057)) (CRALP.NativeFormAttachment.hb046 true 57) :=
  hb_box true cmT057 pmpT057 lam057 esT057 (by decide +kernel)
noncomputable def rsB058 : Grid := gdiv d058.im (twoV 58)
def thB058 : Grid := thBox CRALP.BulkTrig.J058N2.Sin.out CRALP.BulkTrig.J058N3.Sin.out CRALP.BulkTrig.J058N4.Sin.out CRALP.BulkTrig.J058N5.Sin.out CRALP.BulkTrig.J058N7.Sin.out CRALP.BulkTrig.J058N8.Sin.out CRALP.BulkTrig.J058N9.Sin.out
noncomputable def aiB058 : Grid := aiBox false 58 rsB058 thB058
theorem ai058 : Encl aiB058 (CRALP.GammaEntries.AI false 58) := ai_box false rs058 th058
theorem hssD058 : Encl (hssDBox false 58 (pdBox 58 CRALP.BulkTrig.J058N2.Sin.out CRALP.BulkTrig.J058N3.Sin.out CRALP.BulkTrig.J058N4.Sin.out CRALP.BulkTrig.J058N5.Sin.out CRALP.BulkTrig.J058N7.Sin.out CRALP.BulkTrig.J058N8.Sin.out CRALP.BulkTrig.J058N9.Sin.out CRALP.BulkTrig.J058N2.Cos.out CRALP.BulkTrig.J058N3.Cos.out CRALP.BulkTrig.J058N4.Cos.out CRALP.BulkTrig.J058N5.Cos.out CRALP.BulkTrig.J058N7.Cos.out CRALP.BulkTrig.J058N8.Cos.out CRALP.BulkTrig.J058N9.Cos.out) (minus d058.re logPiBox) (r2sBox 58 d058))
    (CRALP.NativeFormAttachment.hss046 false 58 58) := hssD_box false pd058 gb058 r2s058
theorem hb058 : Encl (hbBox false 58 (cmBox false 58) (pmpBox false 58 CRALP.BulkTrig.J058N2.Cos.out CRALP.BulkTrig.J058N3.Cos.out CRALP.BulkTrig.J058N4.Cos.out CRALP.BulkTrig.J058N5.Cos.out CRALP.BulkTrig.J058N7.Cos.out CRALP.BulkTrig.J058N8.Cos.out CRALP.BulkTrig.J058N9.Cos.out CRALP.BulkTrig.J058N2.Sin.out CRALP.BulkTrig.J058N3.Sin.out CRALP.BulkTrig.J058N4.Sin.out CRALP.BulkTrig.J058N5.Sin.out CRALP.BulkTrig.J058N7.Sin.out CRALP.BulkTrig.J058N8.Sin.out CRALP.BulkTrig.J058N9.Sin.out) lamBox058
    (esB false 58 (gdiv d058.im (twoV 58)) lamBox058)) (CRALP.NativeFormAttachment.hb046 false 58) :=
  hb_box false cmF058 pmpF058 lam058 esF058 (by decide +kernel)
noncomputable def rsB059 : Grid := gdiv d059.im (twoV 59)
def thB059 : Grid := thBox CRALP.BulkTrig.J059N2.Sin.out CRALP.BulkTrig.J059N3.Sin.out CRALP.BulkTrig.J059N4.Sin.out CRALP.BulkTrig.J059N5.Sin.out CRALP.BulkTrig.J059N7.Sin.out CRALP.BulkTrig.J059N8.Sin.out CRALP.BulkTrig.J059N9.Sin.out
noncomputable def aiB059 : Grid := aiBox true 59 rsB059 thB059
theorem ai059 : Encl aiB059 (CRALP.GammaEntries.AI true 59) := ai_box true rs059 th059
theorem hssD059 : Encl (hssDBox true 59 (pdBox 59 CRALP.BulkTrig.J059N2.Sin.out CRALP.BulkTrig.J059N3.Sin.out CRALP.BulkTrig.J059N4.Sin.out CRALP.BulkTrig.J059N5.Sin.out CRALP.BulkTrig.J059N7.Sin.out CRALP.BulkTrig.J059N8.Sin.out CRALP.BulkTrig.J059N9.Sin.out CRALP.BulkTrig.J059N2.Cos.out CRALP.BulkTrig.J059N3.Cos.out CRALP.BulkTrig.J059N4.Cos.out CRALP.BulkTrig.J059N5.Cos.out CRALP.BulkTrig.J059N7.Cos.out CRALP.BulkTrig.J059N8.Cos.out CRALP.BulkTrig.J059N9.Cos.out) (minus d059.re logPiBox) (r2sBox 59 d059))
    (CRALP.NativeFormAttachment.hss046 true 59 59) := hssD_box true pd059 gb059 r2s059
theorem hb059 : Encl (hbBox true 59 (cmBox true 59) (pmpBox true 59 CRALP.BulkTrig.J059N2.Cos.out CRALP.BulkTrig.J059N3.Cos.out CRALP.BulkTrig.J059N4.Cos.out CRALP.BulkTrig.J059N5.Cos.out CRALP.BulkTrig.J059N7.Cos.out CRALP.BulkTrig.J059N8.Cos.out CRALP.BulkTrig.J059N9.Cos.out CRALP.BulkTrig.J059N2.Sin.out CRALP.BulkTrig.J059N3.Sin.out CRALP.BulkTrig.J059N4.Sin.out CRALP.BulkTrig.J059N5.Sin.out CRALP.BulkTrig.J059N7.Sin.out CRALP.BulkTrig.J059N8.Sin.out CRALP.BulkTrig.J059N9.Sin.out) lamBox059
    (esB true 59 (gdiv d059.im (twoV 59)) lamBox059)) (CRALP.NativeFormAttachment.hb046 true 59) :=
  hb_box true cmT059 pmpT059 lam059 esT059 (by decide +kernel)
noncomputable def rsB060 : Grid := gdiv d060.im (twoV 60)
def thB060 : Grid := thBox CRALP.BulkTrig.J060N2.Sin.out CRALP.BulkTrig.J060N3.Sin.out CRALP.BulkTrig.J060N4.Sin.out CRALP.BulkTrig.J060N5.Sin.out CRALP.BulkTrig.J060N7.Sin.out CRALP.BulkTrig.J060N8.Sin.out CRALP.BulkTrig.J060N9.Sin.out
noncomputable def aiB060 : Grid := aiBox false 60 rsB060 thB060
theorem ai060 : Encl aiB060 (CRALP.GammaEntries.AI false 60) := ai_box false rs060 th060
theorem hssD060 : Encl (hssDBox false 60 (pdBox 60 CRALP.BulkTrig.J060N2.Sin.out CRALP.BulkTrig.J060N3.Sin.out CRALP.BulkTrig.J060N4.Sin.out CRALP.BulkTrig.J060N5.Sin.out CRALP.BulkTrig.J060N7.Sin.out CRALP.BulkTrig.J060N8.Sin.out CRALP.BulkTrig.J060N9.Sin.out CRALP.BulkTrig.J060N2.Cos.out CRALP.BulkTrig.J060N3.Cos.out CRALP.BulkTrig.J060N4.Cos.out CRALP.BulkTrig.J060N5.Cos.out CRALP.BulkTrig.J060N7.Cos.out CRALP.BulkTrig.J060N8.Cos.out CRALP.BulkTrig.J060N9.Cos.out) (minus d060.re logPiBox) (r2sBox 60 d060))
    (CRALP.NativeFormAttachment.hss046 false 60 60) := hssD_box false pd060 gb060 r2s060
theorem hb060 : Encl (hbBox false 60 (cmBox false 60) (pmpBox false 60 CRALP.BulkTrig.J060N2.Cos.out CRALP.BulkTrig.J060N3.Cos.out CRALP.BulkTrig.J060N4.Cos.out CRALP.BulkTrig.J060N5.Cos.out CRALP.BulkTrig.J060N7.Cos.out CRALP.BulkTrig.J060N8.Cos.out CRALP.BulkTrig.J060N9.Cos.out CRALP.BulkTrig.J060N2.Sin.out CRALP.BulkTrig.J060N3.Sin.out CRALP.BulkTrig.J060N4.Sin.out CRALP.BulkTrig.J060N5.Sin.out CRALP.BulkTrig.J060N7.Sin.out CRALP.BulkTrig.J060N8.Sin.out CRALP.BulkTrig.J060N9.Sin.out) lamBox060
    (esB false 60 (gdiv d060.im (twoV 60)) lamBox060)) (CRALP.NativeFormAttachment.hb046 false 60) :=
  hb_box false cmF060 pmpF060 lam060 esF060 (by decide +kernel)
noncomputable def rsB061 : Grid := gdiv d061.im (twoV 61)
def thB061 : Grid := thBox CRALP.BulkTrig.J061N2.Sin.out CRALP.BulkTrig.J061N3.Sin.out CRALP.BulkTrig.J061N4.Sin.out CRALP.BulkTrig.J061N5.Sin.out CRALP.BulkTrig.J061N7.Sin.out CRALP.BulkTrig.J061N8.Sin.out CRALP.BulkTrig.J061N9.Sin.out
noncomputable def aiB061 : Grid := aiBox true 61 rsB061 thB061
theorem ai061 : Encl aiB061 (CRALP.GammaEntries.AI true 61) := ai_box true rs061 th061
theorem hssD061 : Encl (hssDBox true 61 (pdBox 61 CRALP.BulkTrig.J061N2.Sin.out CRALP.BulkTrig.J061N3.Sin.out CRALP.BulkTrig.J061N4.Sin.out CRALP.BulkTrig.J061N5.Sin.out CRALP.BulkTrig.J061N7.Sin.out CRALP.BulkTrig.J061N8.Sin.out CRALP.BulkTrig.J061N9.Sin.out CRALP.BulkTrig.J061N2.Cos.out CRALP.BulkTrig.J061N3.Cos.out CRALP.BulkTrig.J061N4.Cos.out CRALP.BulkTrig.J061N5.Cos.out CRALP.BulkTrig.J061N7.Cos.out CRALP.BulkTrig.J061N8.Cos.out CRALP.BulkTrig.J061N9.Cos.out) (minus d061.re logPiBox) (r2sBox 61 d061))
    (CRALP.NativeFormAttachment.hss046 true 61 61) := hssD_box true pd061 gb061 r2s061
theorem hb061 : Encl (hbBox true 61 (cmBox true 61) (pmpBox true 61 CRALP.BulkTrig.J061N2.Cos.out CRALP.BulkTrig.J061N3.Cos.out CRALP.BulkTrig.J061N4.Cos.out CRALP.BulkTrig.J061N5.Cos.out CRALP.BulkTrig.J061N7.Cos.out CRALP.BulkTrig.J061N8.Cos.out CRALP.BulkTrig.J061N9.Cos.out CRALP.BulkTrig.J061N2.Sin.out CRALP.BulkTrig.J061N3.Sin.out CRALP.BulkTrig.J061N4.Sin.out CRALP.BulkTrig.J061N5.Sin.out CRALP.BulkTrig.J061N7.Sin.out CRALP.BulkTrig.J061N8.Sin.out CRALP.BulkTrig.J061N9.Sin.out) lamBox061
    (esB true 61 (gdiv d061.im (twoV 61)) lamBox061)) (CRALP.NativeFormAttachment.hb046 true 61) :=
  hb_box true cmT061 pmpT061 lam061 esT061 (by decide +kernel)
noncomputable def rsB062 : Grid := gdiv d062.im (twoV 62)
def thB062 : Grid := thBox CRALP.BulkTrig.J062N2.Sin.out CRALP.BulkTrig.J062N3.Sin.out CRALP.BulkTrig.J062N4.Sin.out CRALP.BulkTrig.J062N5.Sin.out CRALP.BulkTrig.J062N7.Sin.out CRALP.BulkTrig.J062N8.Sin.out CRALP.BulkTrig.J062N9.Sin.out
noncomputable def aiB062 : Grid := aiBox false 62 rsB062 thB062
theorem ai062 : Encl aiB062 (CRALP.GammaEntries.AI false 62) := ai_box false rs062 th062
theorem hssD062 : Encl (hssDBox false 62 (pdBox 62 CRALP.BulkTrig.J062N2.Sin.out CRALP.BulkTrig.J062N3.Sin.out CRALP.BulkTrig.J062N4.Sin.out CRALP.BulkTrig.J062N5.Sin.out CRALP.BulkTrig.J062N7.Sin.out CRALP.BulkTrig.J062N8.Sin.out CRALP.BulkTrig.J062N9.Sin.out CRALP.BulkTrig.J062N2.Cos.out CRALP.BulkTrig.J062N3.Cos.out CRALP.BulkTrig.J062N4.Cos.out CRALP.BulkTrig.J062N5.Cos.out CRALP.BulkTrig.J062N7.Cos.out CRALP.BulkTrig.J062N8.Cos.out CRALP.BulkTrig.J062N9.Cos.out) (minus d062.re logPiBox) (r2sBox 62 d062))
    (CRALP.NativeFormAttachment.hss046 false 62 62) := hssD_box false pd062 gb062 r2s062
theorem hb062 : Encl (hbBox false 62 (cmBox false 62) (pmpBox false 62 CRALP.BulkTrig.J062N2.Cos.out CRALP.BulkTrig.J062N3.Cos.out CRALP.BulkTrig.J062N4.Cos.out CRALP.BulkTrig.J062N5.Cos.out CRALP.BulkTrig.J062N7.Cos.out CRALP.BulkTrig.J062N8.Cos.out CRALP.BulkTrig.J062N9.Cos.out CRALP.BulkTrig.J062N2.Sin.out CRALP.BulkTrig.J062N3.Sin.out CRALP.BulkTrig.J062N4.Sin.out CRALP.BulkTrig.J062N5.Sin.out CRALP.BulkTrig.J062N7.Sin.out CRALP.BulkTrig.J062N8.Sin.out CRALP.BulkTrig.J062N9.Sin.out) lamBox062
    (esB false 62 (gdiv d062.im (twoV 62)) lamBox062)) (CRALP.NativeFormAttachment.hb046 false 62) :=
  hb_box false cmF062 pmpF062 lam062 esF062 (by decide +kernel)
noncomputable def rsB063 : Grid := gdiv d063.im (twoV 63)
def thB063 : Grid := thBox CRALP.BulkTrig.J063N2.Sin.out CRALP.BulkTrig.J063N3.Sin.out CRALP.BulkTrig.J063N4.Sin.out CRALP.BulkTrig.J063N5.Sin.out CRALP.BulkTrig.J063N7.Sin.out CRALP.BulkTrig.J063N8.Sin.out CRALP.BulkTrig.J063N9.Sin.out
noncomputable def aiB063 : Grid := aiBox true 63 rsB063 thB063
theorem ai063 : Encl aiB063 (CRALP.GammaEntries.AI true 63) := ai_box true rs063 th063
theorem hssD063 : Encl (hssDBox true 63 (pdBox 63 CRALP.BulkTrig.J063N2.Sin.out CRALP.BulkTrig.J063N3.Sin.out CRALP.BulkTrig.J063N4.Sin.out CRALP.BulkTrig.J063N5.Sin.out CRALP.BulkTrig.J063N7.Sin.out CRALP.BulkTrig.J063N8.Sin.out CRALP.BulkTrig.J063N9.Sin.out CRALP.BulkTrig.J063N2.Cos.out CRALP.BulkTrig.J063N3.Cos.out CRALP.BulkTrig.J063N4.Cos.out CRALP.BulkTrig.J063N5.Cos.out CRALP.BulkTrig.J063N7.Cos.out CRALP.BulkTrig.J063N8.Cos.out CRALP.BulkTrig.J063N9.Cos.out) (minus d063.re logPiBox) (r2sBox 63 d063))
    (CRALP.NativeFormAttachment.hss046 true 63 63) := hssD_box true pd063 gb063 r2s063
theorem hb063 : Encl (hbBox true 63 (cmBox true 63) (pmpBox true 63 CRALP.BulkTrig.J063N2.Cos.out CRALP.BulkTrig.J063N3.Cos.out CRALP.BulkTrig.J063N4.Cos.out CRALP.BulkTrig.J063N5.Cos.out CRALP.BulkTrig.J063N7.Cos.out CRALP.BulkTrig.J063N8.Cos.out CRALP.BulkTrig.J063N9.Cos.out CRALP.BulkTrig.J063N2.Sin.out CRALP.BulkTrig.J063N3.Sin.out CRALP.BulkTrig.J063N4.Sin.out CRALP.BulkTrig.J063N5.Sin.out CRALP.BulkTrig.J063N7.Sin.out CRALP.BulkTrig.J063N8.Sin.out CRALP.BulkTrig.J063N9.Sin.out) lamBox063
    (esB true 63 (gdiv d063.im (twoV 63)) lamBox063)) (CRALP.NativeFormAttachment.hb046 true 63) :=
  hb_box true cmT063 pmpT063 lam063 esT063 (by decide +kernel)
noncomputable def rsB064 : Grid := gdiv d064.im (twoV 64)
def thB064 : Grid := thBox CRALP.BulkTrig.J064N2.Sin.out CRALP.BulkTrig.J064N3.Sin.out CRALP.BulkTrig.J064N4.Sin.out CRALP.BulkTrig.J064N5.Sin.out CRALP.BulkTrig.J064N7.Sin.out CRALP.BulkTrig.J064N8.Sin.out CRALP.BulkTrig.J064N9.Sin.out
noncomputable def aiB064 : Grid := aiBox false 64 rsB064 thB064
theorem ai064 : Encl aiB064 (CRALP.GammaEntries.AI false 64) := ai_box false rs064 th064
theorem hssD064 : Encl (hssDBox false 64 (pdBox 64 CRALP.BulkTrig.J064N2.Sin.out CRALP.BulkTrig.J064N3.Sin.out CRALP.BulkTrig.J064N4.Sin.out CRALP.BulkTrig.J064N5.Sin.out CRALP.BulkTrig.J064N7.Sin.out CRALP.BulkTrig.J064N8.Sin.out CRALP.BulkTrig.J064N9.Sin.out CRALP.BulkTrig.J064N2.Cos.out CRALP.BulkTrig.J064N3.Cos.out CRALP.BulkTrig.J064N4.Cos.out CRALP.BulkTrig.J064N5.Cos.out CRALP.BulkTrig.J064N7.Cos.out CRALP.BulkTrig.J064N8.Cos.out CRALP.BulkTrig.J064N9.Cos.out) (minus d064.re logPiBox) (r2sBox 64 d064))
    (CRALP.NativeFormAttachment.hss046 false 64 64) := hssD_box false pd064 gb064 r2s064
theorem hb064 : Encl (hbBox false 64 (cmBox false 64) (pmpBox false 64 CRALP.BulkTrig.J064N2.Cos.out CRALP.BulkTrig.J064N3.Cos.out CRALP.BulkTrig.J064N4.Cos.out CRALP.BulkTrig.J064N5.Cos.out CRALP.BulkTrig.J064N7.Cos.out CRALP.BulkTrig.J064N8.Cos.out CRALP.BulkTrig.J064N9.Cos.out CRALP.BulkTrig.J064N2.Sin.out CRALP.BulkTrig.J064N3.Sin.out CRALP.BulkTrig.J064N4.Sin.out CRALP.BulkTrig.J064N5.Sin.out CRALP.BulkTrig.J064N7.Sin.out CRALP.BulkTrig.J064N8.Sin.out CRALP.BulkTrig.J064N9.Sin.out) lamBox064
    (esB false 64 (gdiv d064.im (twoV 64)) lamBox064)) (CRALP.NativeFormAttachment.hb046 false 64) :=
  hb_box false cmF064 pmpF064 lam064 esF064 (by decide +kernel)
noncomputable def rsB065 : Grid := gdiv d065.im (twoV 65)
def thB065 : Grid := thBox CRALP.BulkTrig.J065N2.Sin.out CRALP.BulkTrig.J065N3.Sin.out CRALP.BulkTrig.J065N4.Sin.out CRALP.BulkTrig.J065N5.Sin.out CRALP.BulkTrig.J065N7.Sin.out CRALP.BulkTrig.J065N8.Sin.out CRALP.BulkTrig.J065N9.Sin.out
noncomputable def aiB065 : Grid := aiBox true 65 rsB065 thB065
theorem ai065 : Encl aiB065 (CRALP.GammaEntries.AI true 65) := ai_box true rs065 th065
theorem hssD065 : Encl (hssDBox true 65 (pdBox 65 CRALP.BulkTrig.J065N2.Sin.out CRALP.BulkTrig.J065N3.Sin.out CRALP.BulkTrig.J065N4.Sin.out CRALP.BulkTrig.J065N5.Sin.out CRALP.BulkTrig.J065N7.Sin.out CRALP.BulkTrig.J065N8.Sin.out CRALP.BulkTrig.J065N9.Sin.out CRALP.BulkTrig.J065N2.Cos.out CRALP.BulkTrig.J065N3.Cos.out CRALP.BulkTrig.J065N4.Cos.out CRALP.BulkTrig.J065N5.Cos.out CRALP.BulkTrig.J065N7.Cos.out CRALP.BulkTrig.J065N8.Cos.out CRALP.BulkTrig.J065N9.Cos.out) (minus d065.re logPiBox) (r2sBox 65 d065))
    (CRALP.NativeFormAttachment.hss046 true 65 65) := hssD_box true pd065 gb065 r2s065
theorem hb065 : Encl (hbBox true 65 (cmBox true 65) (pmpBox true 65 CRALP.BulkTrig.J065N2.Cos.out CRALP.BulkTrig.J065N3.Cos.out CRALP.BulkTrig.J065N4.Cos.out CRALP.BulkTrig.J065N5.Cos.out CRALP.BulkTrig.J065N7.Cos.out CRALP.BulkTrig.J065N8.Cos.out CRALP.BulkTrig.J065N9.Cos.out CRALP.BulkTrig.J065N2.Sin.out CRALP.BulkTrig.J065N3.Sin.out CRALP.BulkTrig.J065N4.Sin.out CRALP.BulkTrig.J065N5.Sin.out CRALP.BulkTrig.J065N7.Sin.out CRALP.BulkTrig.J065N8.Sin.out CRALP.BulkTrig.J065N9.Sin.out) lamBox065
    (esB true 65 (gdiv d065.im (twoV 65)) lamBox065)) (CRALP.NativeFormAttachment.hb046 true 65) :=
  hb_box true cmT065 pmpT065 lam065 esT065 (by decide +kernel)
noncomputable def rsB066 : Grid := gdiv d066.im (twoV 66)
def thB066 : Grid := thBox CRALP.BulkTrig.J066N2.Sin.out CRALP.BulkTrig.J066N3.Sin.out CRALP.BulkTrig.J066N4.Sin.out CRALP.BulkTrig.J066N5.Sin.out CRALP.BulkTrig.J066N7.Sin.out CRALP.BulkTrig.J066N8.Sin.out CRALP.BulkTrig.J066N9.Sin.out
noncomputable def aiB066 : Grid := aiBox false 66 rsB066 thB066
theorem ai066 : Encl aiB066 (CRALP.GammaEntries.AI false 66) := ai_box false rs066 th066
theorem hssD066 : Encl (hssDBox false 66 (pdBox 66 CRALP.BulkTrig.J066N2.Sin.out CRALP.BulkTrig.J066N3.Sin.out CRALP.BulkTrig.J066N4.Sin.out CRALP.BulkTrig.J066N5.Sin.out CRALP.BulkTrig.J066N7.Sin.out CRALP.BulkTrig.J066N8.Sin.out CRALP.BulkTrig.J066N9.Sin.out CRALP.BulkTrig.J066N2.Cos.out CRALP.BulkTrig.J066N3.Cos.out CRALP.BulkTrig.J066N4.Cos.out CRALP.BulkTrig.J066N5.Cos.out CRALP.BulkTrig.J066N7.Cos.out CRALP.BulkTrig.J066N8.Cos.out CRALP.BulkTrig.J066N9.Cos.out) (minus d066.re logPiBox) (r2sBox 66 d066))
    (CRALP.NativeFormAttachment.hss046 false 66 66) := hssD_box false pd066 gb066 r2s066
theorem hb066 : Encl (hbBox false 66 (cmBox false 66) (pmpBox false 66 CRALP.BulkTrig.J066N2.Cos.out CRALP.BulkTrig.J066N3.Cos.out CRALP.BulkTrig.J066N4.Cos.out CRALP.BulkTrig.J066N5.Cos.out CRALP.BulkTrig.J066N7.Cos.out CRALP.BulkTrig.J066N8.Cos.out CRALP.BulkTrig.J066N9.Cos.out CRALP.BulkTrig.J066N2.Sin.out CRALP.BulkTrig.J066N3.Sin.out CRALP.BulkTrig.J066N4.Sin.out CRALP.BulkTrig.J066N5.Sin.out CRALP.BulkTrig.J066N7.Sin.out CRALP.BulkTrig.J066N8.Sin.out CRALP.BulkTrig.J066N9.Sin.out) lamBox066
    (esB false 66 (gdiv d066.im (twoV 66)) lamBox066)) (CRALP.NativeFormAttachment.hb046 false 66) :=
  hb_box false cmF066 pmpF066 lam066 esF066 (by decide +kernel)
noncomputable def rsB067 : Grid := gdiv d067.im (twoV 67)
def thB067 : Grid := thBox CRALP.BulkTrig.J067N2.Sin.out CRALP.BulkTrig.J067N3.Sin.out CRALP.BulkTrig.J067N4.Sin.out CRALP.BulkTrig.J067N5.Sin.out CRALP.BulkTrig.J067N7.Sin.out CRALP.BulkTrig.J067N8.Sin.out CRALP.BulkTrig.J067N9.Sin.out
noncomputable def aiB067 : Grid := aiBox true 67 rsB067 thB067
theorem ai067 : Encl aiB067 (CRALP.GammaEntries.AI true 67) := ai_box true rs067 th067
theorem hssD067 : Encl (hssDBox true 67 (pdBox 67 CRALP.BulkTrig.J067N2.Sin.out CRALP.BulkTrig.J067N3.Sin.out CRALP.BulkTrig.J067N4.Sin.out CRALP.BulkTrig.J067N5.Sin.out CRALP.BulkTrig.J067N7.Sin.out CRALP.BulkTrig.J067N8.Sin.out CRALP.BulkTrig.J067N9.Sin.out CRALP.BulkTrig.J067N2.Cos.out CRALP.BulkTrig.J067N3.Cos.out CRALP.BulkTrig.J067N4.Cos.out CRALP.BulkTrig.J067N5.Cos.out CRALP.BulkTrig.J067N7.Cos.out CRALP.BulkTrig.J067N8.Cos.out CRALP.BulkTrig.J067N9.Cos.out) (minus d067.re logPiBox) (r2sBox 67 d067))
    (CRALP.NativeFormAttachment.hss046 true 67 67) := hssD_box true pd067 gb067 r2s067
theorem hb067 : Encl (hbBox true 67 (cmBox true 67) (pmpBox true 67 CRALP.BulkTrig.J067N2.Cos.out CRALP.BulkTrig.J067N3.Cos.out CRALP.BulkTrig.J067N4.Cos.out CRALP.BulkTrig.J067N5.Cos.out CRALP.BulkTrig.J067N7.Cos.out CRALP.BulkTrig.J067N8.Cos.out CRALP.BulkTrig.J067N9.Cos.out CRALP.BulkTrig.J067N2.Sin.out CRALP.BulkTrig.J067N3.Sin.out CRALP.BulkTrig.J067N4.Sin.out CRALP.BulkTrig.J067N5.Sin.out CRALP.BulkTrig.J067N7.Sin.out CRALP.BulkTrig.J067N8.Sin.out CRALP.BulkTrig.J067N9.Sin.out) lamBox067
    (esB true 67 (gdiv d067.im (twoV 67)) lamBox067)) (CRALP.NativeFormAttachment.hb046 true 67) :=
  hb_box true cmT067 pmpT067 lam067 esT067 (by decide +kernel)
noncomputable def rsB068 : Grid := gdiv d068.im (twoV 68)
def thB068 : Grid := thBox CRALP.BulkTrig.J068N2.Sin.out CRALP.BulkTrig.J068N3.Sin.out CRALP.BulkTrig.J068N4.Sin.out CRALP.BulkTrig.J068N5.Sin.out CRALP.BulkTrig.J068N7.Sin.out CRALP.BulkTrig.J068N8.Sin.out CRALP.BulkTrig.J068N9.Sin.out
noncomputable def aiB068 : Grid := aiBox false 68 rsB068 thB068
theorem ai068 : Encl aiB068 (CRALP.GammaEntries.AI false 68) := ai_box false rs068 th068
theorem hssD068 : Encl (hssDBox false 68 (pdBox 68 CRALP.BulkTrig.J068N2.Sin.out CRALP.BulkTrig.J068N3.Sin.out CRALP.BulkTrig.J068N4.Sin.out CRALP.BulkTrig.J068N5.Sin.out CRALP.BulkTrig.J068N7.Sin.out CRALP.BulkTrig.J068N8.Sin.out CRALP.BulkTrig.J068N9.Sin.out CRALP.BulkTrig.J068N2.Cos.out CRALP.BulkTrig.J068N3.Cos.out CRALP.BulkTrig.J068N4.Cos.out CRALP.BulkTrig.J068N5.Cos.out CRALP.BulkTrig.J068N7.Cos.out CRALP.BulkTrig.J068N8.Cos.out CRALP.BulkTrig.J068N9.Cos.out) (minus d068.re logPiBox) (r2sBox 68 d068))
    (CRALP.NativeFormAttachment.hss046 false 68 68) := hssD_box false pd068 gb068 r2s068
theorem hb068 : Encl (hbBox false 68 (cmBox false 68) (pmpBox false 68 CRALP.BulkTrig.J068N2.Cos.out CRALP.BulkTrig.J068N3.Cos.out CRALP.BulkTrig.J068N4.Cos.out CRALP.BulkTrig.J068N5.Cos.out CRALP.BulkTrig.J068N7.Cos.out CRALP.BulkTrig.J068N8.Cos.out CRALP.BulkTrig.J068N9.Cos.out CRALP.BulkTrig.J068N2.Sin.out CRALP.BulkTrig.J068N3.Sin.out CRALP.BulkTrig.J068N4.Sin.out CRALP.BulkTrig.J068N5.Sin.out CRALP.BulkTrig.J068N7.Sin.out CRALP.BulkTrig.J068N8.Sin.out CRALP.BulkTrig.J068N9.Sin.out) lamBox068
    (esB false 68 (gdiv d068.im (twoV 68)) lamBox068)) (CRALP.NativeFormAttachment.hb046 false 68) :=
  hb_box false cmF068 pmpF068 lam068 esF068 (by decide +kernel)
noncomputable def rsB069 : Grid := gdiv d069.im (twoV 69)
def thB069 : Grid := thBox CRALP.BulkTrig.J069N2.Sin.out CRALP.BulkTrig.J069N3.Sin.out CRALP.BulkTrig.J069N4.Sin.out CRALP.BulkTrig.J069N5.Sin.out CRALP.BulkTrig.J069N7.Sin.out CRALP.BulkTrig.J069N8.Sin.out CRALP.BulkTrig.J069N9.Sin.out
noncomputable def aiB069 : Grid := aiBox true 69 rsB069 thB069
theorem ai069 : Encl aiB069 (CRALP.GammaEntries.AI true 69) := ai_box true rs069 th069
theorem hssD069 : Encl (hssDBox true 69 (pdBox 69 CRALP.BulkTrig.J069N2.Sin.out CRALP.BulkTrig.J069N3.Sin.out CRALP.BulkTrig.J069N4.Sin.out CRALP.BulkTrig.J069N5.Sin.out CRALP.BulkTrig.J069N7.Sin.out CRALP.BulkTrig.J069N8.Sin.out CRALP.BulkTrig.J069N9.Sin.out CRALP.BulkTrig.J069N2.Cos.out CRALP.BulkTrig.J069N3.Cos.out CRALP.BulkTrig.J069N4.Cos.out CRALP.BulkTrig.J069N5.Cos.out CRALP.BulkTrig.J069N7.Cos.out CRALP.BulkTrig.J069N8.Cos.out CRALP.BulkTrig.J069N9.Cos.out) (minus d069.re logPiBox) (r2sBox 69 d069))
    (CRALP.NativeFormAttachment.hss046 true 69 69) := hssD_box true pd069 gb069 r2s069
theorem hb069 : Encl (hbBox true 69 (cmBox true 69) (pmpBox true 69 CRALP.BulkTrig.J069N2.Cos.out CRALP.BulkTrig.J069N3.Cos.out CRALP.BulkTrig.J069N4.Cos.out CRALP.BulkTrig.J069N5.Cos.out CRALP.BulkTrig.J069N7.Cos.out CRALP.BulkTrig.J069N8.Cos.out CRALP.BulkTrig.J069N9.Cos.out CRALP.BulkTrig.J069N2.Sin.out CRALP.BulkTrig.J069N3.Sin.out CRALP.BulkTrig.J069N4.Sin.out CRALP.BulkTrig.J069N5.Sin.out CRALP.BulkTrig.J069N7.Sin.out CRALP.BulkTrig.J069N8.Sin.out CRALP.BulkTrig.J069N9.Sin.out) lamBox069
    (esB true 69 (gdiv d069.im (twoV 69)) lamBox069)) (CRALP.NativeFormAttachment.hb046 true 69) :=
  hb_box true cmT069 pmpT069 lam069 esT069 (by decide +kernel)
noncomputable def rsB070 : Grid := gdiv d070.im (twoV 70)
def thB070 : Grid := thBox CRALP.BulkTrig.J070N2.Sin.out CRALP.BulkTrig.J070N3.Sin.out CRALP.BulkTrig.J070N4.Sin.out CRALP.BulkTrig.J070N5.Sin.out CRALP.BulkTrig.J070N7.Sin.out CRALP.BulkTrig.J070N8.Sin.out CRALP.BulkTrig.J070N9.Sin.out
noncomputable def aiB070 : Grid := aiBox false 70 rsB070 thB070
theorem ai070 : Encl aiB070 (CRALP.GammaEntries.AI false 70) := ai_box false rs070 th070
theorem hssD070 : Encl (hssDBox false 70 (pdBox 70 CRALP.BulkTrig.J070N2.Sin.out CRALP.BulkTrig.J070N3.Sin.out CRALP.BulkTrig.J070N4.Sin.out CRALP.BulkTrig.J070N5.Sin.out CRALP.BulkTrig.J070N7.Sin.out CRALP.BulkTrig.J070N8.Sin.out CRALP.BulkTrig.J070N9.Sin.out CRALP.BulkTrig.J070N2.Cos.out CRALP.BulkTrig.J070N3.Cos.out CRALP.BulkTrig.J070N4.Cos.out CRALP.BulkTrig.J070N5.Cos.out CRALP.BulkTrig.J070N7.Cos.out CRALP.BulkTrig.J070N8.Cos.out CRALP.BulkTrig.J070N9.Cos.out) (minus d070.re logPiBox) (r2sBox 70 d070))
    (CRALP.NativeFormAttachment.hss046 false 70 70) := hssD_box false pd070 gb070 r2s070
theorem hb070 : Encl (hbBox false 70 (cmBox false 70) (pmpBox false 70 CRALP.BulkTrig.J070N2.Cos.out CRALP.BulkTrig.J070N3.Cos.out CRALP.BulkTrig.J070N4.Cos.out CRALP.BulkTrig.J070N5.Cos.out CRALP.BulkTrig.J070N7.Cos.out CRALP.BulkTrig.J070N8.Cos.out CRALP.BulkTrig.J070N9.Cos.out CRALP.BulkTrig.J070N2.Sin.out CRALP.BulkTrig.J070N3.Sin.out CRALP.BulkTrig.J070N4.Sin.out CRALP.BulkTrig.J070N5.Sin.out CRALP.BulkTrig.J070N7.Sin.out CRALP.BulkTrig.J070N8.Sin.out CRALP.BulkTrig.J070N9.Sin.out) lamBox070
    (esB false 70 (gdiv d070.im (twoV 70)) lamBox070)) (CRALP.NativeFormAttachment.hb046 false 70) :=
  hb_box false cmF070 pmpF070 lam070 esF070 (by decide +kernel)
noncomputable def rsB071 : Grid := gdiv d071.im (twoV 71)
def thB071 : Grid := thBox CRALP.BulkTrig.J071N2.Sin.out CRALP.BulkTrig.J071N3.Sin.out CRALP.BulkTrig.J071N4.Sin.out CRALP.BulkTrig.J071N5.Sin.out CRALP.BulkTrig.J071N7.Sin.out CRALP.BulkTrig.J071N8.Sin.out CRALP.BulkTrig.J071N9.Sin.out
noncomputable def aiB071 : Grid := aiBox true 71 rsB071 thB071
theorem ai071 : Encl aiB071 (CRALP.GammaEntries.AI true 71) := ai_box true rs071 th071
theorem hssD071 : Encl (hssDBox true 71 (pdBox 71 CRALP.BulkTrig.J071N2.Sin.out CRALP.BulkTrig.J071N3.Sin.out CRALP.BulkTrig.J071N4.Sin.out CRALP.BulkTrig.J071N5.Sin.out CRALP.BulkTrig.J071N7.Sin.out CRALP.BulkTrig.J071N8.Sin.out CRALP.BulkTrig.J071N9.Sin.out CRALP.BulkTrig.J071N2.Cos.out CRALP.BulkTrig.J071N3.Cos.out CRALP.BulkTrig.J071N4.Cos.out CRALP.BulkTrig.J071N5.Cos.out CRALP.BulkTrig.J071N7.Cos.out CRALP.BulkTrig.J071N8.Cos.out CRALP.BulkTrig.J071N9.Cos.out) (minus d071.re logPiBox) (r2sBox 71 d071))
    (CRALP.NativeFormAttachment.hss046 true 71 71) := hssD_box true pd071 gb071 r2s071
theorem hb071 : Encl (hbBox true 71 (cmBox true 71) (pmpBox true 71 CRALP.BulkTrig.J071N2.Cos.out CRALP.BulkTrig.J071N3.Cos.out CRALP.BulkTrig.J071N4.Cos.out CRALP.BulkTrig.J071N5.Cos.out CRALP.BulkTrig.J071N7.Cos.out CRALP.BulkTrig.J071N8.Cos.out CRALP.BulkTrig.J071N9.Cos.out CRALP.BulkTrig.J071N2.Sin.out CRALP.BulkTrig.J071N3.Sin.out CRALP.BulkTrig.J071N4.Sin.out CRALP.BulkTrig.J071N5.Sin.out CRALP.BulkTrig.J071N7.Sin.out CRALP.BulkTrig.J071N8.Sin.out CRALP.BulkTrig.J071N9.Sin.out) lamBox071
    (esB true 71 (gdiv d071.im (twoV 71)) lamBox071)) (CRALP.NativeFormAttachment.hb046 true 71) :=
  hb_box true cmT071 pmpT071 lam071 esT071 (by decide +kernel)
noncomputable def rsB072 : Grid := gdiv d072.im (twoV 72)
def thB072 : Grid := thBox CRALP.BulkTrig.J072N2.Sin.out CRALP.BulkTrig.J072N3.Sin.out CRALP.BulkTrig.J072N4.Sin.out CRALP.BulkTrig.J072N5.Sin.out CRALP.BulkTrig.J072N7.Sin.out CRALP.BulkTrig.J072N8.Sin.out CRALP.BulkTrig.J072N9.Sin.out
noncomputable def aiB072 : Grid := aiBox false 72 rsB072 thB072
theorem ai072 : Encl aiB072 (CRALP.GammaEntries.AI false 72) := ai_box false rs072 th072
theorem hssD072 : Encl (hssDBox false 72 (pdBox 72 CRALP.BulkTrig.J072N2.Sin.out CRALP.BulkTrig.J072N3.Sin.out CRALP.BulkTrig.J072N4.Sin.out CRALP.BulkTrig.J072N5.Sin.out CRALP.BulkTrig.J072N7.Sin.out CRALP.BulkTrig.J072N8.Sin.out CRALP.BulkTrig.J072N9.Sin.out CRALP.BulkTrig.J072N2.Cos.out CRALP.BulkTrig.J072N3.Cos.out CRALP.BulkTrig.J072N4.Cos.out CRALP.BulkTrig.J072N5.Cos.out CRALP.BulkTrig.J072N7.Cos.out CRALP.BulkTrig.J072N8.Cos.out CRALP.BulkTrig.J072N9.Cos.out) (minus d072.re logPiBox) (r2sBox 72 d072))
    (CRALP.NativeFormAttachment.hss046 false 72 72) := hssD_box false pd072 gb072 r2s072
theorem hb072 : Encl (hbBox false 72 (cmBox false 72) (pmpBox false 72 CRALP.BulkTrig.J072N2.Cos.out CRALP.BulkTrig.J072N3.Cos.out CRALP.BulkTrig.J072N4.Cos.out CRALP.BulkTrig.J072N5.Cos.out CRALP.BulkTrig.J072N7.Cos.out CRALP.BulkTrig.J072N8.Cos.out CRALP.BulkTrig.J072N9.Cos.out CRALP.BulkTrig.J072N2.Sin.out CRALP.BulkTrig.J072N3.Sin.out CRALP.BulkTrig.J072N4.Sin.out CRALP.BulkTrig.J072N5.Sin.out CRALP.BulkTrig.J072N7.Sin.out CRALP.BulkTrig.J072N8.Sin.out CRALP.BulkTrig.J072N9.Sin.out) lamBox072
    (esB false 72 (gdiv d072.im (twoV 72)) lamBox072)) (CRALP.NativeFormAttachment.hb046 false 72) :=
  hb_box false cmF072 pmpF072 lam072 esF072 (by decide +kernel)
noncomputable def rsB073 : Grid := gdiv d073.im (twoV 73)
def thB073 : Grid := thBox CRALP.BulkTrig.J073N2.Sin.out CRALP.BulkTrig.J073N3.Sin.out CRALP.BulkTrig.J073N4.Sin.out CRALP.BulkTrig.J073N5.Sin.out CRALP.BulkTrig.J073N7.Sin.out CRALP.BulkTrig.J073N8.Sin.out CRALP.BulkTrig.J073N9.Sin.out
noncomputable def aiB073 : Grid := aiBox true 73 rsB073 thB073
theorem ai073 : Encl aiB073 (CRALP.GammaEntries.AI true 73) := ai_box true rs073 th073
theorem hssD073 : Encl (hssDBox true 73 (pdBox 73 CRALP.BulkTrig.J073N2.Sin.out CRALP.BulkTrig.J073N3.Sin.out CRALP.BulkTrig.J073N4.Sin.out CRALP.BulkTrig.J073N5.Sin.out CRALP.BulkTrig.J073N7.Sin.out CRALP.BulkTrig.J073N8.Sin.out CRALP.BulkTrig.J073N9.Sin.out CRALP.BulkTrig.J073N2.Cos.out CRALP.BulkTrig.J073N3.Cos.out CRALP.BulkTrig.J073N4.Cos.out CRALP.BulkTrig.J073N5.Cos.out CRALP.BulkTrig.J073N7.Cos.out CRALP.BulkTrig.J073N8.Cos.out CRALP.BulkTrig.J073N9.Cos.out) (minus d073.re logPiBox) (r2sBox 73 d073))
    (CRALP.NativeFormAttachment.hss046 true 73 73) := hssD_box true pd073 gb073 r2s073
theorem hb073 : Encl (hbBox true 73 (cmBox true 73) (pmpBox true 73 CRALP.BulkTrig.J073N2.Cos.out CRALP.BulkTrig.J073N3.Cos.out CRALP.BulkTrig.J073N4.Cos.out CRALP.BulkTrig.J073N5.Cos.out CRALP.BulkTrig.J073N7.Cos.out CRALP.BulkTrig.J073N8.Cos.out CRALP.BulkTrig.J073N9.Cos.out CRALP.BulkTrig.J073N2.Sin.out CRALP.BulkTrig.J073N3.Sin.out CRALP.BulkTrig.J073N4.Sin.out CRALP.BulkTrig.J073N5.Sin.out CRALP.BulkTrig.J073N7.Sin.out CRALP.BulkTrig.J073N8.Sin.out CRALP.BulkTrig.J073N9.Sin.out) lamBox073
    (esB true 73 (gdiv d073.im (twoV 73)) lamBox073)) (CRALP.NativeFormAttachment.hb046 true 73) :=
  hb_box true cmT073 pmpT073 lam073 esT073 (by decide +kernel)
noncomputable def rsB074 : Grid := gdiv d074.im (twoV 74)
def thB074 : Grid := thBox CRALP.BulkTrig.J074N2.Sin.out CRALP.BulkTrig.J074N3.Sin.out CRALP.BulkTrig.J074N4.Sin.out CRALP.BulkTrig.J074N5.Sin.out CRALP.BulkTrig.J074N7.Sin.out CRALP.BulkTrig.J074N8.Sin.out CRALP.BulkTrig.J074N9.Sin.out
noncomputable def aiB074 : Grid := aiBox false 74 rsB074 thB074
theorem ai074 : Encl aiB074 (CRALP.GammaEntries.AI false 74) := ai_box false rs074 th074
theorem hssD074 : Encl (hssDBox false 74 (pdBox 74 CRALP.BulkTrig.J074N2.Sin.out CRALP.BulkTrig.J074N3.Sin.out CRALP.BulkTrig.J074N4.Sin.out CRALP.BulkTrig.J074N5.Sin.out CRALP.BulkTrig.J074N7.Sin.out CRALP.BulkTrig.J074N8.Sin.out CRALP.BulkTrig.J074N9.Sin.out CRALP.BulkTrig.J074N2.Cos.out CRALP.BulkTrig.J074N3.Cos.out CRALP.BulkTrig.J074N4.Cos.out CRALP.BulkTrig.J074N5.Cos.out CRALP.BulkTrig.J074N7.Cos.out CRALP.BulkTrig.J074N8.Cos.out CRALP.BulkTrig.J074N9.Cos.out) (minus d074.re logPiBox) (r2sBox 74 d074))
    (CRALP.NativeFormAttachment.hss046 false 74 74) := hssD_box false pd074 gb074 r2s074
theorem hb074 : Encl (hbBox false 74 (cmBox false 74) (pmpBox false 74 CRALP.BulkTrig.J074N2.Cos.out CRALP.BulkTrig.J074N3.Cos.out CRALP.BulkTrig.J074N4.Cos.out CRALP.BulkTrig.J074N5.Cos.out CRALP.BulkTrig.J074N7.Cos.out CRALP.BulkTrig.J074N8.Cos.out CRALP.BulkTrig.J074N9.Cos.out CRALP.BulkTrig.J074N2.Sin.out CRALP.BulkTrig.J074N3.Sin.out CRALP.BulkTrig.J074N4.Sin.out CRALP.BulkTrig.J074N5.Sin.out CRALP.BulkTrig.J074N7.Sin.out CRALP.BulkTrig.J074N8.Sin.out CRALP.BulkTrig.J074N9.Sin.out) lamBox074
    (esB false 74 (gdiv d074.im (twoV 74)) lamBox074)) (CRALP.NativeFormAttachment.hb046 false 74) :=
  hb_box false cmF074 pmpF074 lam074 esF074 (by decide +kernel)
noncomputable def rsB075 : Grid := gdiv d075.im (twoV 75)
def thB075 : Grid := thBox CRALP.BulkTrig.J075N2.Sin.out CRALP.BulkTrig.J075N3.Sin.out CRALP.BulkTrig.J075N4.Sin.out CRALP.BulkTrig.J075N5.Sin.out CRALP.BulkTrig.J075N7.Sin.out CRALP.BulkTrig.J075N8.Sin.out CRALP.BulkTrig.J075N9.Sin.out
noncomputable def aiB075 : Grid := aiBox true 75 rsB075 thB075
theorem ai075 : Encl aiB075 (CRALP.GammaEntries.AI true 75) := ai_box true rs075 th075
theorem hssD075 : Encl (hssDBox true 75 (pdBox 75 CRALP.BulkTrig.J075N2.Sin.out CRALP.BulkTrig.J075N3.Sin.out CRALP.BulkTrig.J075N4.Sin.out CRALP.BulkTrig.J075N5.Sin.out CRALP.BulkTrig.J075N7.Sin.out CRALP.BulkTrig.J075N8.Sin.out CRALP.BulkTrig.J075N9.Sin.out CRALP.BulkTrig.J075N2.Cos.out CRALP.BulkTrig.J075N3.Cos.out CRALP.BulkTrig.J075N4.Cos.out CRALP.BulkTrig.J075N5.Cos.out CRALP.BulkTrig.J075N7.Cos.out CRALP.BulkTrig.J075N8.Cos.out CRALP.BulkTrig.J075N9.Cos.out) (minus d075.re logPiBox) (r2sBox 75 d075))
    (CRALP.NativeFormAttachment.hss046 true 75 75) := hssD_box true pd075 gb075 r2s075
theorem hb075 : Encl (hbBox true 75 (cmBox true 75) (pmpBox true 75 CRALP.BulkTrig.J075N2.Cos.out CRALP.BulkTrig.J075N3.Cos.out CRALP.BulkTrig.J075N4.Cos.out CRALP.BulkTrig.J075N5.Cos.out CRALP.BulkTrig.J075N7.Cos.out CRALP.BulkTrig.J075N8.Cos.out CRALP.BulkTrig.J075N9.Cos.out CRALP.BulkTrig.J075N2.Sin.out CRALP.BulkTrig.J075N3.Sin.out CRALP.BulkTrig.J075N4.Sin.out CRALP.BulkTrig.J075N5.Sin.out CRALP.BulkTrig.J075N7.Sin.out CRALP.BulkTrig.J075N8.Sin.out CRALP.BulkTrig.J075N9.Sin.out) lamBox075
    (esB true 75 (gdiv d075.im (twoV 75)) lamBox075)) (CRALP.NativeFormAttachment.hb046 true 75) :=
  hb_box true cmT075 pmpT075 lam075 esT075 (by decide +kernel)
noncomputable def rsB076 : Grid := gdiv d076.im (twoV 76)
def thB076 : Grid := thBox CRALP.BulkTrig.J076N2.Sin.out CRALP.BulkTrig.J076N3.Sin.out CRALP.BulkTrig.J076N4.Sin.out CRALP.BulkTrig.J076N5.Sin.out CRALP.BulkTrig.J076N7.Sin.out CRALP.BulkTrig.J076N8.Sin.out CRALP.BulkTrig.J076N9.Sin.out
noncomputable def aiB076 : Grid := aiBox false 76 rsB076 thB076
theorem ai076 : Encl aiB076 (CRALP.GammaEntries.AI false 76) := ai_box false rs076 th076
theorem hssD076 : Encl (hssDBox false 76 (pdBox 76 CRALP.BulkTrig.J076N2.Sin.out CRALP.BulkTrig.J076N3.Sin.out CRALP.BulkTrig.J076N4.Sin.out CRALP.BulkTrig.J076N5.Sin.out CRALP.BulkTrig.J076N7.Sin.out CRALP.BulkTrig.J076N8.Sin.out CRALP.BulkTrig.J076N9.Sin.out CRALP.BulkTrig.J076N2.Cos.out CRALP.BulkTrig.J076N3.Cos.out CRALP.BulkTrig.J076N4.Cos.out CRALP.BulkTrig.J076N5.Cos.out CRALP.BulkTrig.J076N7.Cos.out CRALP.BulkTrig.J076N8.Cos.out CRALP.BulkTrig.J076N9.Cos.out) (minus d076.re logPiBox) (r2sBox 76 d076))
    (CRALP.NativeFormAttachment.hss046 false 76 76) := hssD_box false pd076 gb076 r2s076
theorem hb076 : Encl (hbBox false 76 (cmBox false 76) (pmpBox false 76 CRALP.BulkTrig.J076N2.Cos.out CRALP.BulkTrig.J076N3.Cos.out CRALP.BulkTrig.J076N4.Cos.out CRALP.BulkTrig.J076N5.Cos.out CRALP.BulkTrig.J076N7.Cos.out CRALP.BulkTrig.J076N8.Cos.out CRALP.BulkTrig.J076N9.Cos.out CRALP.BulkTrig.J076N2.Sin.out CRALP.BulkTrig.J076N3.Sin.out CRALP.BulkTrig.J076N4.Sin.out CRALP.BulkTrig.J076N5.Sin.out CRALP.BulkTrig.J076N7.Sin.out CRALP.BulkTrig.J076N8.Sin.out CRALP.BulkTrig.J076N9.Sin.out) lamBox076
    (esB false 76 (gdiv d076.im (twoV 76)) lamBox076)) (CRALP.NativeFormAttachment.hb046 false 76) :=
  hb_box false cmF076 pmpF076 lam076 esF076 (by decide +kernel)
noncomputable def rsB077 : Grid := gdiv d077.im (twoV 77)
def thB077 : Grid := thBox CRALP.BulkTrig.J077N2.Sin.out CRALP.BulkTrig.J077N3.Sin.out CRALP.BulkTrig.J077N4.Sin.out CRALP.BulkTrig.J077N5.Sin.out CRALP.BulkTrig.J077N7.Sin.out CRALP.BulkTrig.J077N8.Sin.out CRALP.BulkTrig.J077N9.Sin.out
noncomputable def aiB077 : Grid := aiBox true 77 rsB077 thB077
theorem ai077 : Encl aiB077 (CRALP.GammaEntries.AI true 77) := ai_box true rs077 th077
theorem hssD077 : Encl (hssDBox true 77 (pdBox 77 CRALP.BulkTrig.J077N2.Sin.out CRALP.BulkTrig.J077N3.Sin.out CRALP.BulkTrig.J077N4.Sin.out CRALP.BulkTrig.J077N5.Sin.out CRALP.BulkTrig.J077N7.Sin.out CRALP.BulkTrig.J077N8.Sin.out CRALP.BulkTrig.J077N9.Sin.out CRALP.BulkTrig.J077N2.Cos.out CRALP.BulkTrig.J077N3.Cos.out CRALP.BulkTrig.J077N4.Cos.out CRALP.BulkTrig.J077N5.Cos.out CRALP.BulkTrig.J077N7.Cos.out CRALP.BulkTrig.J077N8.Cos.out CRALP.BulkTrig.J077N9.Cos.out) (minus d077.re logPiBox) (r2sBox 77 d077))
    (CRALP.NativeFormAttachment.hss046 true 77 77) := hssD_box true pd077 gb077 r2s077
theorem hb077 : Encl (hbBox true 77 (cmBox true 77) (pmpBox true 77 CRALP.BulkTrig.J077N2.Cos.out CRALP.BulkTrig.J077N3.Cos.out CRALP.BulkTrig.J077N4.Cos.out CRALP.BulkTrig.J077N5.Cos.out CRALP.BulkTrig.J077N7.Cos.out CRALP.BulkTrig.J077N8.Cos.out CRALP.BulkTrig.J077N9.Cos.out CRALP.BulkTrig.J077N2.Sin.out CRALP.BulkTrig.J077N3.Sin.out CRALP.BulkTrig.J077N4.Sin.out CRALP.BulkTrig.J077N5.Sin.out CRALP.BulkTrig.J077N7.Sin.out CRALP.BulkTrig.J077N8.Sin.out CRALP.BulkTrig.J077N9.Sin.out) lamBox077
    (esB true 77 (gdiv d077.im (twoV 77)) lamBox077)) (CRALP.NativeFormAttachment.hb046 true 77) :=
  hb_box true cmT077 pmpT077 lam077 esT077 (by decide +kernel)
noncomputable def rsB078 : Grid := gdiv d078.im (twoV 78)
def thB078 : Grid := thBox CRALP.BulkTrig.J078N2.Sin.out CRALP.BulkTrig.J078N3.Sin.out CRALP.BulkTrig.J078N4.Sin.out CRALP.BulkTrig.J078N5.Sin.out CRALP.BulkTrig.J078N7.Sin.out CRALP.BulkTrig.J078N8.Sin.out CRALP.BulkTrig.J078N9.Sin.out
noncomputable def aiB078 : Grid := aiBox false 78 rsB078 thB078
theorem ai078 : Encl aiB078 (CRALP.GammaEntries.AI false 78) := ai_box false rs078 th078
theorem hssD078 : Encl (hssDBox false 78 (pdBox 78 CRALP.BulkTrig.J078N2.Sin.out CRALP.BulkTrig.J078N3.Sin.out CRALP.BulkTrig.J078N4.Sin.out CRALP.BulkTrig.J078N5.Sin.out CRALP.BulkTrig.J078N7.Sin.out CRALP.BulkTrig.J078N8.Sin.out CRALP.BulkTrig.J078N9.Sin.out CRALP.BulkTrig.J078N2.Cos.out CRALP.BulkTrig.J078N3.Cos.out CRALP.BulkTrig.J078N4.Cos.out CRALP.BulkTrig.J078N5.Cos.out CRALP.BulkTrig.J078N7.Cos.out CRALP.BulkTrig.J078N8.Cos.out CRALP.BulkTrig.J078N9.Cos.out) (minus d078.re logPiBox) (r2sBox 78 d078))
    (CRALP.NativeFormAttachment.hss046 false 78 78) := hssD_box false pd078 gb078 r2s078
theorem hb078 : Encl (hbBox false 78 (cmBox false 78) (pmpBox false 78 CRALP.BulkTrig.J078N2.Cos.out CRALP.BulkTrig.J078N3.Cos.out CRALP.BulkTrig.J078N4.Cos.out CRALP.BulkTrig.J078N5.Cos.out CRALP.BulkTrig.J078N7.Cos.out CRALP.BulkTrig.J078N8.Cos.out CRALP.BulkTrig.J078N9.Cos.out CRALP.BulkTrig.J078N2.Sin.out CRALP.BulkTrig.J078N3.Sin.out CRALP.BulkTrig.J078N4.Sin.out CRALP.BulkTrig.J078N5.Sin.out CRALP.BulkTrig.J078N7.Sin.out CRALP.BulkTrig.J078N8.Sin.out CRALP.BulkTrig.J078N9.Sin.out) lamBox078
    (esB false 78 (gdiv d078.im (twoV 78)) lamBox078)) (CRALP.NativeFormAttachment.hb046 false 78) :=
  hb_box false cmF078 pmpF078 lam078 esF078 (by decide +kernel)
noncomputable def rsB079 : Grid := gdiv d079.im (twoV 79)
def thB079 : Grid := thBox CRALP.BulkTrig.J079N2.Sin.out CRALP.BulkTrig.J079N3.Sin.out CRALP.BulkTrig.J079N4.Sin.out CRALP.BulkTrig.J079N5.Sin.out CRALP.BulkTrig.J079N7.Sin.out CRALP.BulkTrig.J079N8.Sin.out CRALP.BulkTrig.J079N9.Sin.out
noncomputable def aiB079 : Grid := aiBox true 79 rsB079 thB079
theorem ai079 : Encl aiB079 (CRALP.GammaEntries.AI true 79) := ai_box true rs079 th079
theorem hssD079 : Encl (hssDBox true 79 (pdBox 79 CRALP.BulkTrig.J079N2.Sin.out CRALP.BulkTrig.J079N3.Sin.out CRALP.BulkTrig.J079N4.Sin.out CRALP.BulkTrig.J079N5.Sin.out CRALP.BulkTrig.J079N7.Sin.out CRALP.BulkTrig.J079N8.Sin.out CRALP.BulkTrig.J079N9.Sin.out CRALP.BulkTrig.J079N2.Cos.out CRALP.BulkTrig.J079N3.Cos.out CRALP.BulkTrig.J079N4.Cos.out CRALP.BulkTrig.J079N5.Cos.out CRALP.BulkTrig.J079N7.Cos.out CRALP.BulkTrig.J079N8.Cos.out CRALP.BulkTrig.J079N9.Cos.out) (minus d079.re logPiBox) (r2sBox 79 d079))
    (CRALP.NativeFormAttachment.hss046 true 79 79) := hssD_box true pd079 gb079 r2s079
theorem hb079 : Encl (hbBox true 79 (cmBox true 79) (pmpBox true 79 CRALP.BulkTrig.J079N2.Cos.out CRALP.BulkTrig.J079N3.Cos.out CRALP.BulkTrig.J079N4.Cos.out CRALP.BulkTrig.J079N5.Cos.out CRALP.BulkTrig.J079N7.Cos.out CRALP.BulkTrig.J079N8.Cos.out CRALP.BulkTrig.J079N9.Cos.out CRALP.BulkTrig.J079N2.Sin.out CRALP.BulkTrig.J079N3.Sin.out CRALP.BulkTrig.J079N4.Sin.out CRALP.BulkTrig.J079N5.Sin.out CRALP.BulkTrig.J079N7.Sin.out CRALP.BulkTrig.J079N8.Sin.out CRALP.BulkTrig.J079N9.Sin.out) lamBox079
    (esB true 79 (gdiv d079.im (twoV 79)) lamBox079)) (CRALP.NativeFormAttachment.hb046 true 79) :=
  hb_box true cmT079 pmpT079 lam079 esT079 (by decide +kernel)
noncomputable def rsB080 : Grid := gdiv d080.im (twoV 80)
def thB080 : Grid := thBox CRALP.BulkTrig.J080N2.Sin.out CRALP.BulkTrig.J080N3.Sin.out CRALP.BulkTrig.J080N4.Sin.out CRALP.BulkTrig.J080N5.Sin.out CRALP.BulkTrig.J080N7.Sin.out CRALP.BulkTrig.J080N8.Sin.out CRALP.BulkTrig.J080N9.Sin.out
noncomputable def aiB080 : Grid := aiBox false 80 rsB080 thB080
theorem ai080 : Encl aiB080 (CRALP.GammaEntries.AI false 80) := ai_box false rs080 th080
theorem hssD080 : Encl (hssDBox false 80 (pdBox 80 CRALP.BulkTrig.J080N2.Sin.out CRALP.BulkTrig.J080N3.Sin.out CRALP.BulkTrig.J080N4.Sin.out CRALP.BulkTrig.J080N5.Sin.out CRALP.BulkTrig.J080N7.Sin.out CRALP.BulkTrig.J080N8.Sin.out CRALP.BulkTrig.J080N9.Sin.out CRALP.BulkTrig.J080N2.Cos.out CRALP.BulkTrig.J080N3.Cos.out CRALP.BulkTrig.J080N4.Cos.out CRALP.BulkTrig.J080N5.Cos.out CRALP.BulkTrig.J080N7.Cos.out CRALP.BulkTrig.J080N8.Cos.out CRALP.BulkTrig.J080N9.Cos.out) (minus d080.re logPiBox) (r2sBox 80 d080))
    (CRALP.NativeFormAttachment.hss046 false 80 80) := hssD_box false pd080 gb080 r2s080
theorem hb080 : Encl (hbBox false 80 (cmBox false 80) (pmpBox false 80 CRALP.BulkTrig.J080N2.Cos.out CRALP.BulkTrig.J080N3.Cos.out CRALP.BulkTrig.J080N4.Cos.out CRALP.BulkTrig.J080N5.Cos.out CRALP.BulkTrig.J080N7.Cos.out CRALP.BulkTrig.J080N8.Cos.out CRALP.BulkTrig.J080N9.Cos.out CRALP.BulkTrig.J080N2.Sin.out CRALP.BulkTrig.J080N3.Sin.out CRALP.BulkTrig.J080N4.Sin.out CRALP.BulkTrig.J080N5.Sin.out CRALP.BulkTrig.J080N7.Sin.out CRALP.BulkTrig.J080N8.Sin.out CRALP.BulkTrig.J080N9.Sin.out) lamBox080
    (esB false 80 (gdiv d080.im (twoV 80)) lamBox080)) (CRALP.NativeFormAttachment.hb046 false 80) :=
  hb_box false cmF080 pmpF080 lam080 esF080 (by decide +kernel)
noncomputable def rsB081 : Grid := gdiv d081.im (twoV 81)
def thB081 : Grid := thBox CRALP.BulkTrig.J081N2.Sin.out CRALP.BulkTrig.J081N3.Sin.out CRALP.BulkTrig.J081N4.Sin.out CRALP.BulkTrig.J081N5.Sin.out CRALP.BulkTrig.J081N7.Sin.out CRALP.BulkTrig.J081N8.Sin.out CRALP.BulkTrig.J081N9.Sin.out
noncomputable def aiB081 : Grid := aiBox true 81 rsB081 thB081
theorem ai081 : Encl aiB081 (CRALP.GammaEntries.AI true 81) := ai_box true rs081 th081
theorem hssD081 : Encl (hssDBox true 81 (pdBox 81 CRALP.BulkTrig.J081N2.Sin.out CRALP.BulkTrig.J081N3.Sin.out CRALP.BulkTrig.J081N4.Sin.out CRALP.BulkTrig.J081N5.Sin.out CRALP.BulkTrig.J081N7.Sin.out CRALP.BulkTrig.J081N8.Sin.out CRALP.BulkTrig.J081N9.Sin.out CRALP.BulkTrig.J081N2.Cos.out CRALP.BulkTrig.J081N3.Cos.out CRALP.BulkTrig.J081N4.Cos.out CRALP.BulkTrig.J081N5.Cos.out CRALP.BulkTrig.J081N7.Cos.out CRALP.BulkTrig.J081N8.Cos.out CRALP.BulkTrig.J081N9.Cos.out) (minus d081.re logPiBox) (r2sBox 81 d081))
    (CRALP.NativeFormAttachment.hss046 true 81 81) := hssD_box true pd081 gb081 r2s081
theorem hb081 : Encl (hbBox true 81 (cmBox true 81) (pmpBox true 81 CRALP.BulkTrig.J081N2.Cos.out CRALP.BulkTrig.J081N3.Cos.out CRALP.BulkTrig.J081N4.Cos.out CRALP.BulkTrig.J081N5.Cos.out CRALP.BulkTrig.J081N7.Cos.out CRALP.BulkTrig.J081N8.Cos.out CRALP.BulkTrig.J081N9.Cos.out CRALP.BulkTrig.J081N2.Sin.out CRALP.BulkTrig.J081N3.Sin.out CRALP.BulkTrig.J081N4.Sin.out CRALP.BulkTrig.J081N5.Sin.out CRALP.BulkTrig.J081N7.Sin.out CRALP.BulkTrig.J081N8.Sin.out CRALP.BulkTrig.J081N9.Sin.out) lamBox081
    (esB true 81 (gdiv d081.im (twoV 81)) lamBox081)) (CRALP.NativeFormAttachment.hb046 true 81) :=
  hb_box true cmT081 pmpT081 lam081 esT081 (by decide +kernel)
noncomputable def rsB082 : Grid := gdiv d082.im (twoV 82)
def thB082 : Grid := thBox CRALP.BulkTrig.J082N2.Sin.out CRALP.BulkTrig.J082N3.Sin.out CRALP.BulkTrig.J082N4.Sin.out CRALP.BulkTrig.J082N5.Sin.out CRALP.BulkTrig.J082N7.Sin.out CRALP.BulkTrig.J082N8.Sin.out CRALP.BulkTrig.J082N9.Sin.out
noncomputable def aiB082 : Grid := aiBox false 82 rsB082 thB082
theorem ai082 : Encl aiB082 (CRALP.GammaEntries.AI false 82) := ai_box false rs082 th082
theorem hssD082 : Encl (hssDBox false 82 (pdBox 82 CRALP.BulkTrig.J082N2.Sin.out CRALP.BulkTrig.J082N3.Sin.out CRALP.BulkTrig.J082N4.Sin.out CRALP.BulkTrig.J082N5.Sin.out CRALP.BulkTrig.J082N7.Sin.out CRALP.BulkTrig.J082N8.Sin.out CRALP.BulkTrig.J082N9.Sin.out CRALP.BulkTrig.J082N2.Cos.out CRALP.BulkTrig.J082N3.Cos.out CRALP.BulkTrig.J082N4.Cos.out CRALP.BulkTrig.J082N5.Cos.out CRALP.BulkTrig.J082N7.Cos.out CRALP.BulkTrig.J082N8.Cos.out CRALP.BulkTrig.J082N9.Cos.out) (minus d082.re logPiBox) (r2sBox 82 d082))
    (CRALP.NativeFormAttachment.hss046 false 82 82) := hssD_box false pd082 gb082 r2s082
theorem hb082 : Encl (hbBox false 82 (cmBox false 82) (pmpBox false 82 CRALP.BulkTrig.J082N2.Cos.out CRALP.BulkTrig.J082N3.Cos.out CRALP.BulkTrig.J082N4.Cos.out CRALP.BulkTrig.J082N5.Cos.out CRALP.BulkTrig.J082N7.Cos.out CRALP.BulkTrig.J082N8.Cos.out CRALP.BulkTrig.J082N9.Cos.out CRALP.BulkTrig.J082N2.Sin.out CRALP.BulkTrig.J082N3.Sin.out CRALP.BulkTrig.J082N4.Sin.out CRALP.BulkTrig.J082N5.Sin.out CRALP.BulkTrig.J082N7.Sin.out CRALP.BulkTrig.J082N8.Sin.out CRALP.BulkTrig.J082N9.Sin.out) lamBox082
    (esB false 82 (gdiv d082.im (twoV 82)) lamBox082)) (CRALP.NativeFormAttachment.hb046 false 82) :=
  hb_box false cmF082 pmpF082 lam082 esF082 (by decide +kernel)
noncomputable def rsB083 : Grid := gdiv d083.im (twoV 83)
def thB083 : Grid := thBox CRALP.BulkTrig.J083N2.Sin.out CRALP.BulkTrig.J083N3.Sin.out CRALP.BulkTrig.J083N4.Sin.out CRALP.BulkTrig.J083N5.Sin.out CRALP.BulkTrig.J083N7.Sin.out CRALP.BulkTrig.J083N8.Sin.out CRALP.BulkTrig.J083N9.Sin.out
noncomputable def aiB083 : Grid := aiBox true 83 rsB083 thB083
theorem ai083 : Encl aiB083 (CRALP.GammaEntries.AI true 83) := ai_box true rs083 th083
theorem hssD083 : Encl (hssDBox true 83 (pdBox 83 CRALP.BulkTrig.J083N2.Sin.out CRALP.BulkTrig.J083N3.Sin.out CRALP.BulkTrig.J083N4.Sin.out CRALP.BulkTrig.J083N5.Sin.out CRALP.BulkTrig.J083N7.Sin.out CRALP.BulkTrig.J083N8.Sin.out CRALP.BulkTrig.J083N9.Sin.out CRALP.BulkTrig.J083N2.Cos.out CRALP.BulkTrig.J083N3.Cos.out CRALP.BulkTrig.J083N4.Cos.out CRALP.BulkTrig.J083N5.Cos.out CRALP.BulkTrig.J083N7.Cos.out CRALP.BulkTrig.J083N8.Cos.out CRALP.BulkTrig.J083N9.Cos.out) (minus d083.re logPiBox) (r2sBox 83 d083))
    (CRALP.NativeFormAttachment.hss046 true 83 83) := hssD_box true pd083 gb083 r2s083
theorem hb083 : Encl (hbBox true 83 (cmBox true 83) (pmpBox true 83 CRALP.BulkTrig.J083N2.Cos.out CRALP.BulkTrig.J083N3.Cos.out CRALP.BulkTrig.J083N4.Cos.out CRALP.BulkTrig.J083N5.Cos.out CRALP.BulkTrig.J083N7.Cos.out CRALP.BulkTrig.J083N8.Cos.out CRALP.BulkTrig.J083N9.Cos.out CRALP.BulkTrig.J083N2.Sin.out CRALP.BulkTrig.J083N3.Sin.out CRALP.BulkTrig.J083N4.Sin.out CRALP.BulkTrig.J083N5.Sin.out CRALP.BulkTrig.J083N7.Sin.out CRALP.BulkTrig.J083N8.Sin.out CRALP.BulkTrig.J083N9.Sin.out) lamBox083
    (esB true 83 (gdiv d083.im (twoV 83)) lamBox083)) (CRALP.NativeFormAttachment.hb046 true 83) :=
  hb_box true cmT083 pmpT083 lam083 esT083 (by decide +kernel)
noncomputable def rsB084 : Grid := gdiv d084.im (twoV 84)
def thB084 : Grid := thBox CRALP.BulkTrig.J084N2.Sin.out CRALP.BulkTrig.J084N3.Sin.out CRALP.BulkTrig.J084N4.Sin.out CRALP.BulkTrig.J084N5.Sin.out CRALP.BulkTrig.J084N7.Sin.out CRALP.BulkTrig.J084N8.Sin.out CRALP.BulkTrig.J084N9.Sin.out
noncomputable def aiB084 : Grid := aiBox false 84 rsB084 thB084
theorem ai084 : Encl aiB084 (CRALP.GammaEntries.AI false 84) := ai_box false rs084 th084
theorem hssD084 : Encl (hssDBox false 84 (pdBox 84 CRALP.BulkTrig.J084N2.Sin.out CRALP.BulkTrig.J084N3.Sin.out CRALP.BulkTrig.J084N4.Sin.out CRALP.BulkTrig.J084N5.Sin.out CRALP.BulkTrig.J084N7.Sin.out CRALP.BulkTrig.J084N8.Sin.out CRALP.BulkTrig.J084N9.Sin.out CRALP.BulkTrig.J084N2.Cos.out CRALP.BulkTrig.J084N3.Cos.out CRALP.BulkTrig.J084N4.Cos.out CRALP.BulkTrig.J084N5.Cos.out CRALP.BulkTrig.J084N7.Cos.out CRALP.BulkTrig.J084N8.Cos.out CRALP.BulkTrig.J084N9.Cos.out) (minus d084.re logPiBox) (r2sBox 84 d084))
    (CRALP.NativeFormAttachment.hss046 false 84 84) := hssD_box false pd084 gb084 r2s084
theorem hb084 : Encl (hbBox false 84 (cmBox false 84) (pmpBox false 84 CRALP.BulkTrig.J084N2.Cos.out CRALP.BulkTrig.J084N3.Cos.out CRALP.BulkTrig.J084N4.Cos.out CRALP.BulkTrig.J084N5.Cos.out CRALP.BulkTrig.J084N7.Cos.out CRALP.BulkTrig.J084N8.Cos.out CRALP.BulkTrig.J084N9.Cos.out CRALP.BulkTrig.J084N2.Sin.out CRALP.BulkTrig.J084N3.Sin.out CRALP.BulkTrig.J084N4.Sin.out CRALP.BulkTrig.J084N5.Sin.out CRALP.BulkTrig.J084N7.Sin.out CRALP.BulkTrig.J084N8.Sin.out CRALP.BulkTrig.J084N9.Sin.out) lamBox084
    (esB false 84 (gdiv d084.im (twoV 84)) lamBox084)) (CRALP.NativeFormAttachment.hb046 false 84) :=
  hb_box false cmF084 pmpF084 lam084 esF084 (by decide +kernel)
noncomputable def rsB085 : Grid := gdiv d085.im (twoV 85)
def thB085 : Grid := thBox CRALP.BulkTrig.J085N2.Sin.out CRALP.BulkTrig.J085N3.Sin.out CRALP.BulkTrig.J085N4.Sin.out CRALP.BulkTrig.J085N5.Sin.out CRALP.BulkTrig.J085N7.Sin.out CRALP.BulkTrig.J085N8.Sin.out CRALP.BulkTrig.J085N9.Sin.out
noncomputable def aiB085 : Grid := aiBox true 85 rsB085 thB085
theorem ai085 : Encl aiB085 (CRALP.GammaEntries.AI true 85) := ai_box true rs085 th085
theorem hssD085 : Encl (hssDBox true 85 (pdBox 85 CRALP.BulkTrig.J085N2.Sin.out CRALP.BulkTrig.J085N3.Sin.out CRALP.BulkTrig.J085N4.Sin.out CRALP.BulkTrig.J085N5.Sin.out CRALP.BulkTrig.J085N7.Sin.out CRALP.BulkTrig.J085N8.Sin.out CRALP.BulkTrig.J085N9.Sin.out CRALP.BulkTrig.J085N2.Cos.out CRALP.BulkTrig.J085N3.Cos.out CRALP.BulkTrig.J085N4.Cos.out CRALP.BulkTrig.J085N5.Cos.out CRALP.BulkTrig.J085N7.Cos.out CRALP.BulkTrig.J085N8.Cos.out CRALP.BulkTrig.J085N9.Cos.out) (minus d085.re logPiBox) (r2sBox 85 d085))
    (CRALP.NativeFormAttachment.hss046 true 85 85) := hssD_box true pd085 gb085 r2s085
theorem hb085 : Encl (hbBox true 85 (cmBox true 85) (pmpBox true 85 CRALP.BulkTrig.J085N2.Cos.out CRALP.BulkTrig.J085N3.Cos.out CRALP.BulkTrig.J085N4.Cos.out CRALP.BulkTrig.J085N5.Cos.out CRALP.BulkTrig.J085N7.Cos.out CRALP.BulkTrig.J085N8.Cos.out CRALP.BulkTrig.J085N9.Cos.out CRALP.BulkTrig.J085N2.Sin.out CRALP.BulkTrig.J085N3.Sin.out CRALP.BulkTrig.J085N4.Sin.out CRALP.BulkTrig.J085N5.Sin.out CRALP.BulkTrig.J085N7.Sin.out CRALP.BulkTrig.J085N8.Sin.out CRALP.BulkTrig.J085N9.Sin.out) lamBox085
    (esB true 85 (gdiv d085.im (twoV 85)) lamBox085)) (CRALP.NativeFormAttachment.hb046 true 85) :=
  hb_box true cmT085 pmpT085 lam085 esT085 (by decide +kernel)

end CRALP.EntryBoxes

#print axioms CRALP.EntryBoxes.twoAinv_encl
#print axioms CRALP.EntryBoxes.ai_box
#print axioms CRALP.EntryBoxes.hssD_box
#print axioms CRALP.EntryBoxes.hb_box
#print axioms CRALP.EntryBoxes.hbb_box
#print axioms CRALP.EntryBoxes.hbbT
#print axioms CRALP.EntryBoxes.hbbF
#print axioms CRALP.EntryBoxes.ai001
#print axioms CRALP.EntryBoxes.hssD001
#print axioms CRALP.EntryBoxes.hb001
#print axioms CRALP.EntryBoxes.ai002
#print axioms CRALP.EntryBoxes.hssD002
#print axioms CRALP.EntryBoxes.hb002
#print axioms CRALP.EntryBoxes.ai003
#print axioms CRALP.EntryBoxes.hssD003
#print axioms CRALP.EntryBoxes.hb003
#print axioms CRALP.EntryBoxes.ai004
#print axioms CRALP.EntryBoxes.hssD004
#print axioms CRALP.EntryBoxes.hb004
#print axioms CRALP.EntryBoxes.ai005
#print axioms CRALP.EntryBoxes.hssD005
#print axioms CRALP.EntryBoxes.hb005
#print axioms CRALP.EntryBoxes.ai006
#print axioms CRALP.EntryBoxes.hssD006
#print axioms CRALP.EntryBoxes.hb006
#print axioms CRALP.EntryBoxes.ai007
#print axioms CRALP.EntryBoxes.hssD007
#print axioms CRALP.EntryBoxes.hb007
#print axioms CRALP.EntryBoxes.ai008
#print axioms CRALP.EntryBoxes.hssD008
#print axioms CRALP.EntryBoxes.hb008
#print axioms CRALP.EntryBoxes.ai009
#print axioms CRALP.EntryBoxes.hssD009
#print axioms CRALP.EntryBoxes.hb009
#print axioms CRALP.EntryBoxes.ai010
#print axioms CRALP.EntryBoxes.hssD010
#print axioms CRALP.EntryBoxes.hb010
#print axioms CRALP.EntryBoxes.ai011
#print axioms CRALP.EntryBoxes.hssD011
#print axioms CRALP.EntryBoxes.hb011
#print axioms CRALP.EntryBoxes.ai012
#print axioms CRALP.EntryBoxes.hssD012
#print axioms CRALP.EntryBoxes.hb012
#print axioms CRALP.EntryBoxes.ai013
#print axioms CRALP.EntryBoxes.hssD013
#print axioms CRALP.EntryBoxes.hb013
#print axioms CRALP.EntryBoxes.ai014
#print axioms CRALP.EntryBoxes.hssD014
#print axioms CRALP.EntryBoxes.hb014
#print axioms CRALP.EntryBoxes.ai015
#print axioms CRALP.EntryBoxes.hssD015
#print axioms CRALP.EntryBoxes.hb015
#print axioms CRALP.EntryBoxes.ai016
#print axioms CRALP.EntryBoxes.hssD016
#print axioms CRALP.EntryBoxes.hb016
#print axioms CRALP.EntryBoxes.ai017
#print axioms CRALP.EntryBoxes.hssD017
#print axioms CRALP.EntryBoxes.hb017
#print axioms CRALP.EntryBoxes.ai018
#print axioms CRALP.EntryBoxes.hssD018
#print axioms CRALP.EntryBoxes.hb018
#print axioms CRALP.EntryBoxes.ai019
#print axioms CRALP.EntryBoxes.hssD019
#print axioms CRALP.EntryBoxes.hb019
#print axioms CRALP.EntryBoxes.ai020
#print axioms CRALP.EntryBoxes.hssD020
#print axioms CRALP.EntryBoxes.hb020
#print axioms CRALP.EntryBoxes.ai021
#print axioms CRALP.EntryBoxes.hssD021
#print axioms CRALP.EntryBoxes.hb021
#print axioms CRALP.EntryBoxes.ai022
#print axioms CRALP.EntryBoxes.hssD022
#print axioms CRALP.EntryBoxes.hb022
#print axioms CRALP.EntryBoxes.ai023
#print axioms CRALP.EntryBoxes.hssD023
#print axioms CRALP.EntryBoxes.hb023
#print axioms CRALP.EntryBoxes.ai024
#print axioms CRALP.EntryBoxes.hssD024
#print axioms CRALP.EntryBoxes.hb024
#print axioms CRALP.EntryBoxes.ai025
#print axioms CRALP.EntryBoxes.hssD025
#print axioms CRALP.EntryBoxes.hb025
#print axioms CRALP.EntryBoxes.ai026
#print axioms CRALP.EntryBoxes.hssD026
#print axioms CRALP.EntryBoxes.hb026
#print axioms CRALP.EntryBoxes.ai027
#print axioms CRALP.EntryBoxes.hssD027
#print axioms CRALP.EntryBoxes.hb027
#print axioms CRALP.EntryBoxes.ai028
#print axioms CRALP.EntryBoxes.hssD028
#print axioms CRALP.EntryBoxes.hb028
#print axioms CRALP.EntryBoxes.ai029
#print axioms CRALP.EntryBoxes.hssD029
#print axioms CRALP.EntryBoxes.hb029
#print axioms CRALP.EntryBoxes.ai030
#print axioms CRALP.EntryBoxes.hssD030
#print axioms CRALP.EntryBoxes.hb030
#print axioms CRALP.EntryBoxes.ai031
#print axioms CRALP.EntryBoxes.hssD031
#print axioms CRALP.EntryBoxes.hb031
#print axioms CRALP.EntryBoxes.ai032
#print axioms CRALP.EntryBoxes.hssD032
#print axioms CRALP.EntryBoxes.hb032
#print axioms CRALP.EntryBoxes.ai033
#print axioms CRALP.EntryBoxes.hssD033
#print axioms CRALP.EntryBoxes.hb033
#print axioms CRALP.EntryBoxes.ai034
#print axioms CRALP.EntryBoxes.hssD034
#print axioms CRALP.EntryBoxes.hb034
#print axioms CRALP.EntryBoxes.ai035
#print axioms CRALP.EntryBoxes.hssD035
#print axioms CRALP.EntryBoxes.hb035
#print axioms CRALP.EntryBoxes.ai036
#print axioms CRALP.EntryBoxes.hssD036
#print axioms CRALP.EntryBoxes.hb036
#print axioms CRALP.EntryBoxes.ai037
#print axioms CRALP.EntryBoxes.hssD037
#print axioms CRALP.EntryBoxes.hb037
#print axioms CRALP.EntryBoxes.ai038
#print axioms CRALP.EntryBoxes.hssD038
#print axioms CRALP.EntryBoxes.hb038
#print axioms CRALP.EntryBoxes.ai039
#print axioms CRALP.EntryBoxes.hssD039
#print axioms CRALP.EntryBoxes.hb039
#print axioms CRALP.EntryBoxes.ai040
#print axioms CRALP.EntryBoxes.hssD040
#print axioms CRALP.EntryBoxes.hb040
#print axioms CRALP.EntryBoxes.ai041
#print axioms CRALP.EntryBoxes.hssD041
#print axioms CRALP.EntryBoxes.hb041
#print axioms CRALP.EntryBoxes.ai042
#print axioms CRALP.EntryBoxes.hssD042
#print axioms CRALP.EntryBoxes.hb042
#print axioms CRALP.EntryBoxes.ai043
#print axioms CRALP.EntryBoxes.hssD043
#print axioms CRALP.EntryBoxes.hb043
#print axioms CRALP.EntryBoxes.ai044
#print axioms CRALP.EntryBoxes.hssD044
#print axioms CRALP.EntryBoxes.hb044
#print axioms CRALP.EntryBoxes.ai045
#print axioms CRALP.EntryBoxes.hssD045
#print axioms CRALP.EntryBoxes.hb045
#print axioms CRALP.EntryBoxes.ai046
#print axioms CRALP.EntryBoxes.hssD046
#print axioms CRALP.EntryBoxes.hb046
#print axioms CRALP.EntryBoxes.ai047
#print axioms CRALP.EntryBoxes.hssD047
#print axioms CRALP.EntryBoxes.hb047
#print axioms CRALP.EntryBoxes.ai048
#print axioms CRALP.EntryBoxes.hssD048
#print axioms CRALP.EntryBoxes.hb048
#print axioms CRALP.EntryBoxes.ai049
#print axioms CRALP.EntryBoxes.hssD049
#print axioms CRALP.EntryBoxes.hb049
#print axioms CRALP.EntryBoxes.ai050
#print axioms CRALP.EntryBoxes.hssD050
#print axioms CRALP.EntryBoxes.hb050
#print axioms CRALP.EntryBoxes.ai051
#print axioms CRALP.EntryBoxes.hssD051
#print axioms CRALP.EntryBoxes.hb051
#print axioms CRALP.EntryBoxes.ai052
#print axioms CRALP.EntryBoxes.hssD052
#print axioms CRALP.EntryBoxes.hb052
#print axioms CRALP.EntryBoxes.ai053
#print axioms CRALP.EntryBoxes.hssD053
#print axioms CRALP.EntryBoxes.hb053
#print axioms CRALP.EntryBoxes.ai054
#print axioms CRALP.EntryBoxes.hssD054
#print axioms CRALP.EntryBoxes.hb054
#print axioms CRALP.EntryBoxes.ai055
#print axioms CRALP.EntryBoxes.hssD055
#print axioms CRALP.EntryBoxes.hb055
#print axioms CRALP.EntryBoxes.ai056
#print axioms CRALP.EntryBoxes.hssD056
#print axioms CRALP.EntryBoxes.hb056
#print axioms CRALP.EntryBoxes.ai057
#print axioms CRALP.EntryBoxes.hssD057
#print axioms CRALP.EntryBoxes.hb057
#print axioms CRALP.EntryBoxes.ai058
#print axioms CRALP.EntryBoxes.hssD058
#print axioms CRALP.EntryBoxes.hb058
#print axioms CRALP.EntryBoxes.ai059
#print axioms CRALP.EntryBoxes.hssD059
#print axioms CRALP.EntryBoxes.hb059
#print axioms CRALP.EntryBoxes.ai060
#print axioms CRALP.EntryBoxes.hssD060
#print axioms CRALP.EntryBoxes.hb060
#print axioms CRALP.EntryBoxes.ai061
#print axioms CRALP.EntryBoxes.hssD061
#print axioms CRALP.EntryBoxes.hb061
#print axioms CRALP.EntryBoxes.ai062
#print axioms CRALP.EntryBoxes.hssD062
#print axioms CRALP.EntryBoxes.hb062
#print axioms CRALP.EntryBoxes.ai063
#print axioms CRALP.EntryBoxes.hssD063
#print axioms CRALP.EntryBoxes.hb063
#print axioms CRALP.EntryBoxes.ai064
#print axioms CRALP.EntryBoxes.hssD064
#print axioms CRALP.EntryBoxes.hb064
#print axioms CRALP.EntryBoxes.ai065
#print axioms CRALP.EntryBoxes.hssD065
#print axioms CRALP.EntryBoxes.hb065
#print axioms CRALP.EntryBoxes.ai066
#print axioms CRALP.EntryBoxes.hssD066
#print axioms CRALP.EntryBoxes.hb066
#print axioms CRALP.EntryBoxes.ai067
#print axioms CRALP.EntryBoxes.hssD067
#print axioms CRALP.EntryBoxes.hb067
#print axioms CRALP.EntryBoxes.ai068
#print axioms CRALP.EntryBoxes.hssD068
#print axioms CRALP.EntryBoxes.hb068
#print axioms CRALP.EntryBoxes.ai069
#print axioms CRALP.EntryBoxes.hssD069
#print axioms CRALP.EntryBoxes.hb069
#print axioms CRALP.EntryBoxes.ai070
#print axioms CRALP.EntryBoxes.hssD070
#print axioms CRALP.EntryBoxes.hb070
#print axioms CRALP.EntryBoxes.ai071
#print axioms CRALP.EntryBoxes.hssD071
#print axioms CRALP.EntryBoxes.hb071
#print axioms CRALP.EntryBoxes.ai072
#print axioms CRALP.EntryBoxes.hssD072
#print axioms CRALP.EntryBoxes.hb072
#print axioms CRALP.EntryBoxes.ai073
#print axioms CRALP.EntryBoxes.hssD073
#print axioms CRALP.EntryBoxes.hb073
#print axioms CRALP.EntryBoxes.ai074
#print axioms CRALP.EntryBoxes.hssD074
#print axioms CRALP.EntryBoxes.hb074
#print axioms CRALP.EntryBoxes.ai075
#print axioms CRALP.EntryBoxes.hssD075
#print axioms CRALP.EntryBoxes.hb075
#print axioms CRALP.EntryBoxes.ai076
#print axioms CRALP.EntryBoxes.hssD076
#print axioms CRALP.EntryBoxes.hb076
#print axioms CRALP.EntryBoxes.ai077
#print axioms CRALP.EntryBoxes.hssD077
#print axioms CRALP.EntryBoxes.hb077
#print axioms CRALP.EntryBoxes.ai078
#print axioms CRALP.EntryBoxes.hssD078
#print axioms CRALP.EntryBoxes.hb078
#print axioms CRALP.EntryBoxes.ai079
#print axioms CRALP.EntryBoxes.hssD079
#print axioms CRALP.EntryBoxes.hb079
#print axioms CRALP.EntryBoxes.ai080
#print axioms CRALP.EntryBoxes.hssD080
#print axioms CRALP.EntryBoxes.hb080
#print axioms CRALP.EntryBoxes.ai081
#print axioms CRALP.EntryBoxes.hssD081
#print axioms CRALP.EntryBoxes.hb081
#print axioms CRALP.EntryBoxes.ai082
#print axioms CRALP.EntryBoxes.hssD082
#print axioms CRALP.EntryBoxes.hb082
#print axioms CRALP.EntryBoxes.ai083
#print axioms CRALP.EntryBoxes.hssD083
#print axioms CRALP.EntryBoxes.hb083
#print axioms CRALP.EntryBoxes.ai084
#print axioms CRALP.EntryBoxes.hssD084
#print axioms CRALP.EntryBoxes.hb084
#print axioms CRALP.EntryBoxes.ai085
#print axioms CRALP.EntryBoxes.hssD085
#print axioms CRALP.EntryBoxes.hb085
