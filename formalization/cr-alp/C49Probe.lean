import EntryPairs

/-! Timing probe for the CR-ALP-049 congruence modules: kernel evaluation of single boxes
(order check and a width bound of 1e-70) and one enumeration lemma. Not a result. -/

namespace CRALP.C49Probe

open CRALP.GridTrace CRALP.DirectedInterval CRALP.DirectedEvaluation CRALP.ResolventEnclosure
  CRALP.FrequencyBoxes CRALP.PrimeBoxes CRALP.PoleBoxes CRALP.DigammaBoxes CRALP.PoleConst
  CRALP.PoleSeries CRALP.EntryBoxes CRALP.EntryPairs

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 50

theorem o_E1 : (E1).lo ≤ (E1).hi := by decide +kernel
theorem w_E1 : (E1).hi - (E1).lo ≤ 10 ^ 270 := by decide +kernel
theorem o_eBox : (eBox).lo ≤ (eBox).hi := by decide +kernel
theorem w_eBox : (eBox).hi - (eBox).lo ≤ 10 ^ 270 := by decide +kernel
theorem o_qp255 : (qp 255).lo ≤ (qp 255).hi := by decide +kernel
theorem w_qp255 : (qp 255).hi - (qp 255).lo ≤ 10 ^ 270 := by decide +kernel
theorem o_es1 : (esBox (vBox 1)).lo ≤ (esBox (vBox 1)).hi := by decide +kernel
theorem w_es1 : (esBox (vBox 1)).hi - (esBox (vBox 1)).lo ≤ 10 ^ 270 := by decide +kernel
theorem o_e2s1 : (e2sBox (vBox 1)).lo ≤ (e2sBox (vBox 1)).hi := by decide +kernel
theorem w_e2s1 : (e2sBox (vBox 1)).hi - (e2sBox (vBox 1)).lo ≤ 10 ^ 270 := by decide +kernel
theorem o_cm1 : (cmBox true 1).lo ≤ (cmBox true 1).hi := by decide +kernel
theorem w_cm1 : (cmBox true 1).hi - (cmBox true 1).lo ≤ 10 ^ 270 := by decide +kernel
theorem o_bmT : (bmBox true).lo ≤ (bmBox true).hi := by decide +kernel
theorem w_bmT : (bmBox true).hi - (bmBox true).lo ≤ 10 ^ 270 := by decide +kernel
theorem o_rs1 : (rsB001).lo ≤ (rsB001).hi := by decide +kernel
theorem w_rs1 : (rsB001).hi - (rsB001).lo ≤ 10 ^ 270 := by decide +kernel
theorem o_th1 : (thB001).lo ≤ (thB001).hi := by decide +kernel
theorem w_th1 : (thB001).hi - (thB001).lo ≤ 10 ^ 270 := by decide +kernel
theorem o_ai1 : (aiB001).lo ≤ (aiB001).hi := by decide +kernel
theorem w_ai1 : (aiB001).hi - (aiB001).lo ≤ 10 ^ 270 := by decide +kernel
theorem o_pd1 : (pdBox 1 CRALP.BulkTrig.J001N2.Sin.out CRALP.BulkTrig.J001N3.Sin.out CRALP.BulkTrig.J001N4.Sin.out CRALP.BulkTrig.J001N5.Sin.out CRALP.BulkTrig.J001N7.Sin.out CRALP.BulkTrig.J001N8.Sin.out CRALP.BulkTrig.J001N9.Sin.out CRALP.BulkTrig.J001N2.Cos.out CRALP.BulkTrig.J001N3.Cos.out CRALP.BulkTrig.J001N4.Cos.out CRALP.BulkTrig.J001N5.Cos.out CRALP.BulkTrig.J001N7.Cos.out CRALP.BulkTrig.J001N8.Cos.out CRALP.BulkTrig.J001N9.Cos.out).lo ≤ (pdBox 1 CRALP.BulkTrig.J001N2.Sin.out CRALP.BulkTrig.J001N3.Sin.out CRALP.BulkTrig.J001N4.Sin.out CRALP.BulkTrig.J001N5.Sin.out CRALP.BulkTrig.J001N7.Sin.out CRALP.BulkTrig.J001N8.Sin.out CRALP.BulkTrig.J001N9.Sin.out CRALP.BulkTrig.J001N2.Cos.out CRALP.BulkTrig.J001N3.Cos.out CRALP.BulkTrig.J001N4.Cos.out CRALP.BulkTrig.J001N5.Cos.out CRALP.BulkTrig.J001N7.Cos.out CRALP.BulkTrig.J001N8.Cos.out CRALP.BulkTrig.J001N9.Cos.out).hi := by decide +kernel
theorem w_pd1 : (pdBox 1 CRALP.BulkTrig.J001N2.Sin.out CRALP.BulkTrig.J001N3.Sin.out CRALP.BulkTrig.J001N4.Sin.out CRALP.BulkTrig.J001N5.Sin.out CRALP.BulkTrig.J001N7.Sin.out CRALP.BulkTrig.J001N8.Sin.out CRALP.BulkTrig.J001N9.Sin.out CRALP.BulkTrig.J001N2.Cos.out CRALP.BulkTrig.J001N3.Cos.out CRALP.BulkTrig.J001N4.Cos.out CRALP.BulkTrig.J001N5.Cos.out CRALP.BulkTrig.J001N7.Cos.out CRALP.BulkTrig.J001N8.Cos.out CRALP.BulkTrig.J001N9.Cos.out).hi - (pdBox 1 CRALP.BulkTrig.J001N2.Sin.out CRALP.BulkTrig.J001N3.Sin.out CRALP.BulkTrig.J001N4.Sin.out CRALP.BulkTrig.J001N5.Sin.out CRALP.BulkTrig.J001N7.Sin.out CRALP.BulkTrig.J001N8.Sin.out CRALP.BulkTrig.J001N9.Sin.out CRALP.BulkTrig.J001N2.Cos.out CRALP.BulkTrig.J001N3.Cos.out CRALP.BulkTrig.J001N4.Cos.out CRALP.BulkTrig.J001N5.Cos.out CRALP.BulkTrig.J001N7.Cos.out CRALP.BulkTrig.J001N8.Cos.out CRALP.BulkTrig.J001N9.Cos.out).lo ≤ 10 ^ 270 := by decide +kernel
theorem o_r2s1 : (r2sBox 1 d001).lo ≤ (r2sBox 1 d001).hi := by decide +kernel
theorem w_r2s1 : (r2sBox 1 d001).hi - (r2sBox 1 d001).lo ≤ 10 ^ 270 := by decide +kernel
theorem o_d1 : (hssDBox true 1 (pdBox 1 CRALP.BulkTrig.J001N2.Sin.out CRALP.BulkTrig.J001N3.Sin.out CRALP.BulkTrig.J001N4.Sin.out CRALP.BulkTrig.J001N5.Sin.out CRALP.BulkTrig.J001N7.Sin.out CRALP.BulkTrig.J001N8.Sin.out CRALP.BulkTrig.J001N9.Sin.out CRALP.BulkTrig.J001N2.Cos.out CRALP.BulkTrig.J001N3.Cos.out CRALP.BulkTrig.J001N4.Cos.out CRALP.BulkTrig.J001N5.Cos.out CRALP.BulkTrig.J001N7.Cos.out CRALP.BulkTrig.J001N8.Cos.out CRALP.BulkTrig.J001N9.Cos.out) (minus d001.re logPiBox) (r2sBox 1 d001)).lo ≤ (hssDBox true 1 (pdBox 1 CRALP.BulkTrig.J001N2.Sin.out CRALP.BulkTrig.J001N3.Sin.out CRALP.BulkTrig.J001N4.Sin.out CRALP.BulkTrig.J001N5.Sin.out CRALP.BulkTrig.J001N7.Sin.out CRALP.BulkTrig.J001N8.Sin.out CRALP.BulkTrig.J001N9.Sin.out CRALP.BulkTrig.J001N2.Cos.out CRALP.BulkTrig.J001N3.Cos.out CRALP.BulkTrig.J001N4.Cos.out CRALP.BulkTrig.J001N5.Cos.out CRALP.BulkTrig.J001N7.Cos.out CRALP.BulkTrig.J001N8.Cos.out CRALP.BulkTrig.J001N9.Cos.out) (minus d001.re logPiBox) (r2sBox 1 d001)).hi := by decide +kernel
theorem w_d1 : (hssDBox true 1 (pdBox 1 CRALP.BulkTrig.J001N2.Sin.out CRALP.BulkTrig.J001N3.Sin.out CRALP.BulkTrig.J001N4.Sin.out CRALP.BulkTrig.J001N5.Sin.out CRALP.BulkTrig.J001N7.Sin.out CRALP.BulkTrig.J001N8.Sin.out CRALP.BulkTrig.J001N9.Sin.out CRALP.BulkTrig.J001N2.Cos.out CRALP.BulkTrig.J001N3.Cos.out CRALP.BulkTrig.J001N4.Cos.out CRALP.BulkTrig.J001N5.Cos.out CRALP.BulkTrig.J001N7.Cos.out CRALP.BulkTrig.J001N8.Cos.out CRALP.BulkTrig.J001N9.Cos.out) (minus d001.re logPiBox) (r2sBox 1 d001)).hi - (hssDBox true 1 (pdBox 1 CRALP.BulkTrig.J001N2.Sin.out CRALP.BulkTrig.J001N3.Sin.out CRALP.BulkTrig.J001N4.Sin.out CRALP.BulkTrig.J001N5.Sin.out CRALP.BulkTrig.J001N7.Sin.out CRALP.BulkTrig.J001N8.Sin.out CRALP.BulkTrig.J001N9.Sin.out CRALP.BulkTrig.J001N2.Cos.out CRALP.BulkTrig.J001N3.Cos.out CRALP.BulkTrig.J001N4.Cos.out CRALP.BulkTrig.J001N5.Cos.out CRALP.BulkTrig.J001N7.Cos.out CRALP.BulkTrig.J001N8.Cos.out CRALP.BulkTrig.J001N9.Cos.out) (minus d001.re logPiBox) (r2sBox 1 d001)).lo ≤ 10 ^ 270 := by decide +kernel
theorem o_lam1 : (lamBox001).lo ≤ (lamBox001).hi := by decide +kernel
theorem w_lam1 : (lamBox001).hi - (lamBox001).lo ≤ 10 ^ 270 := by decide +kernel
theorem o_pmp1 : (pmpBox true 1 CRALP.BulkTrig.J001N2.Cos.out CRALP.BulkTrig.J001N3.Cos.out CRALP.BulkTrig.J001N4.Cos.out CRALP.BulkTrig.J001N5.Cos.out CRALP.BulkTrig.J001N7.Cos.out CRALP.BulkTrig.J001N8.Cos.out CRALP.BulkTrig.J001N9.Cos.out CRALP.BulkTrig.J001N2.Sin.out CRALP.BulkTrig.J001N3.Sin.out CRALP.BulkTrig.J001N4.Sin.out CRALP.BulkTrig.J001N5.Sin.out CRALP.BulkTrig.J001N7.Sin.out CRALP.BulkTrig.J001N8.Sin.out CRALP.BulkTrig.J001N9.Sin.out).lo ≤ (pmpBox true 1 CRALP.BulkTrig.J001N2.Cos.out CRALP.BulkTrig.J001N3.Cos.out CRALP.BulkTrig.J001N4.Cos.out CRALP.BulkTrig.J001N5.Cos.out CRALP.BulkTrig.J001N7.Cos.out CRALP.BulkTrig.J001N8.Cos.out CRALP.BulkTrig.J001N9.Cos.out CRALP.BulkTrig.J001N2.Sin.out CRALP.BulkTrig.J001N3.Sin.out CRALP.BulkTrig.J001N4.Sin.out CRALP.BulkTrig.J001N5.Sin.out CRALP.BulkTrig.J001N7.Sin.out CRALP.BulkTrig.J001N8.Sin.out CRALP.BulkTrig.J001N9.Sin.out).hi := by decide +kernel
theorem w_pmp1 : (pmpBox true 1 CRALP.BulkTrig.J001N2.Cos.out CRALP.BulkTrig.J001N3.Cos.out CRALP.BulkTrig.J001N4.Cos.out CRALP.BulkTrig.J001N5.Cos.out CRALP.BulkTrig.J001N7.Cos.out CRALP.BulkTrig.J001N8.Cos.out CRALP.BulkTrig.J001N9.Cos.out CRALP.BulkTrig.J001N2.Sin.out CRALP.BulkTrig.J001N3.Sin.out CRALP.BulkTrig.J001N4.Sin.out CRALP.BulkTrig.J001N5.Sin.out CRALP.BulkTrig.J001N7.Sin.out CRALP.BulkTrig.J001N8.Sin.out CRALP.BulkTrig.J001N9.Sin.out).hi - (pmpBox true 1 CRALP.BulkTrig.J001N2.Cos.out CRALP.BulkTrig.J001N3.Cos.out CRALP.BulkTrig.J001N4.Cos.out CRALP.BulkTrig.J001N5.Cos.out CRALP.BulkTrig.J001N7.Cos.out CRALP.BulkTrig.J001N8.Cos.out CRALP.BulkTrig.J001N9.Cos.out CRALP.BulkTrig.J001N2.Sin.out CRALP.BulkTrig.J001N3.Sin.out CRALP.BulkTrig.J001N4.Sin.out CRALP.BulkTrig.J001N5.Sin.out CRALP.BulkTrig.J001N7.Sin.out CRALP.BulkTrig.J001N8.Sin.out CRALP.BulkTrig.J001N9.Sin.out).lo ≤ 10 ^ 270 := by decide +kernel
theorem o_esB1 : (esB true 1 (gdiv d001.im (twoV 1)) lamBox001).lo ≤ (esB true 1 (gdiv d001.im (twoV 1)) lamBox001).hi := by decide +kernel
theorem w_esB1 : (esB true 1 (gdiv d001.im (twoV 1)) lamBox001).hi - (esB true 1 (gdiv d001.im (twoV 1)) lamBox001).lo ≤ 10 ^ 270 := by decide +kernel
theorem o_hb1 : (hbBox true 1 (cmBox true 1) (pmpBox true 1 CRALP.BulkTrig.J001N2.Cos.out CRALP.BulkTrig.J001N3.Cos.out CRALP.BulkTrig.J001N4.Cos.out CRALP.BulkTrig.J001N5.Cos.out CRALP.BulkTrig.J001N7.Cos.out CRALP.BulkTrig.J001N8.Cos.out CRALP.BulkTrig.J001N9.Cos.out CRALP.BulkTrig.J001N2.Sin.out CRALP.BulkTrig.J001N3.Sin.out CRALP.BulkTrig.J001N4.Sin.out CRALP.BulkTrig.J001N5.Sin.out CRALP.BulkTrig.J001N7.Sin.out CRALP.BulkTrig.J001N8.Sin.out CRALP.BulkTrig.J001N9.Sin.out) lamBox001 (esB true 1 (gdiv d001.im (twoV 1)) lamBox001)).lo ≤ (hbBox true 1 (cmBox true 1) (pmpBox true 1 CRALP.BulkTrig.J001N2.Cos.out CRALP.BulkTrig.J001N3.Cos.out CRALP.BulkTrig.J001N4.Cos.out CRALP.BulkTrig.J001N5.Cos.out CRALP.BulkTrig.J001N7.Cos.out CRALP.BulkTrig.J001N8.Cos.out CRALP.BulkTrig.J001N9.Cos.out CRALP.BulkTrig.J001N2.Sin.out CRALP.BulkTrig.J001N3.Sin.out CRALP.BulkTrig.J001N4.Sin.out CRALP.BulkTrig.J001N5.Sin.out CRALP.BulkTrig.J001N7.Sin.out CRALP.BulkTrig.J001N8.Sin.out CRALP.BulkTrig.J001N9.Sin.out) lamBox001 (esB true 1 (gdiv d001.im (twoV 1)) lamBox001)).hi := by decide +kernel
theorem w_hb1 : (hbBox true 1 (cmBox true 1) (pmpBox true 1 CRALP.BulkTrig.J001N2.Cos.out CRALP.BulkTrig.J001N3.Cos.out CRALP.BulkTrig.J001N4.Cos.out CRALP.BulkTrig.J001N5.Cos.out CRALP.BulkTrig.J001N7.Cos.out CRALP.BulkTrig.J001N8.Cos.out CRALP.BulkTrig.J001N9.Cos.out CRALP.BulkTrig.J001N2.Sin.out CRALP.BulkTrig.J001N3.Sin.out CRALP.BulkTrig.J001N4.Sin.out CRALP.BulkTrig.J001N5.Sin.out CRALP.BulkTrig.J001N7.Sin.out CRALP.BulkTrig.J001N8.Sin.out CRALP.BulkTrig.J001N9.Sin.out) lamBox001 (esB true 1 (gdiv d001.im (twoV 1)) lamBox001)).hi - (hbBox true 1 (cmBox true 1) (pmpBox true 1 CRALP.BulkTrig.J001N2.Cos.out CRALP.BulkTrig.J001N3.Cos.out CRALP.BulkTrig.J001N4.Cos.out CRALP.BulkTrig.J001N5.Cos.out CRALP.BulkTrig.J001N7.Cos.out CRALP.BulkTrig.J001N8.Cos.out CRALP.BulkTrig.J001N9.Cos.out CRALP.BulkTrig.J001N2.Sin.out CRALP.BulkTrig.J001N3.Sin.out CRALP.BulkTrig.J001N4.Sin.out CRALP.BulkTrig.J001N5.Sin.out CRALP.BulkTrig.J001N7.Sin.out CRALP.BulkTrig.J001N8.Sin.out CRALP.BulkTrig.J001N9.Sin.out) lamBox001 (esB true 1 (gdiv d001.im (twoV 1)) lamBox001)).lo ≤ 10 ^ 270 := by decide +kernel
theorem o_hbbT : (hbbBox true).lo ≤ (hbbBox true).hi := by decide +kernel
theorem w_hbbT : (hbbBox true).hi - (hbbBox true).lo ≤ 10 ^ 270 := by decide +kernel
theorem o_ai85 : (aiB085).lo ≤ (aiB085).hi := by decide +kernel
theorem w_ai85 : (aiB085).hi - (aiB085).lo ≤ 10 ^ 270 := by decide +kernel
theorem o_d85 : (hssDBox true 85 (pdBox 85 CRALP.BulkTrig.J085N2.Sin.out CRALP.BulkTrig.J085N3.Sin.out CRALP.BulkTrig.J085N4.Sin.out CRALP.BulkTrig.J085N5.Sin.out CRALP.BulkTrig.J085N7.Sin.out CRALP.BulkTrig.J085N8.Sin.out CRALP.BulkTrig.J085N9.Sin.out CRALP.BulkTrig.J085N2.Cos.out CRALP.BulkTrig.J085N3.Cos.out CRALP.BulkTrig.J085N4.Cos.out CRALP.BulkTrig.J085N5.Cos.out CRALP.BulkTrig.J085N7.Cos.out CRALP.BulkTrig.J085N8.Cos.out CRALP.BulkTrig.J085N9.Cos.out) (minus d085.re logPiBox) (r2sBox 85 d085)).lo ≤ (hssDBox true 85 (pdBox 85 CRALP.BulkTrig.J085N2.Sin.out CRALP.BulkTrig.J085N3.Sin.out CRALP.BulkTrig.J085N4.Sin.out CRALP.BulkTrig.J085N5.Sin.out CRALP.BulkTrig.J085N7.Sin.out CRALP.BulkTrig.J085N8.Sin.out CRALP.BulkTrig.J085N9.Sin.out CRALP.BulkTrig.J085N2.Cos.out CRALP.BulkTrig.J085N3.Cos.out CRALP.BulkTrig.J085N4.Cos.out CRALP.BulkTrig.J085N5.Cos.out CRALP.BulkTrig.J085N7.Cos.out CRALP.BulkTrig.J085N8.Cos.out CRALP.BulkTrig.J085N9.Cos.out) (minus d085.re logPiBox) (r2sBox 85 d085)).hi := by decide +kernel
theorem w_d85 : (hssDBox true 85 (pdBox 85 CRALP.BulkTrig.J085N2.Sin.out CRALP.BulkTrig.J085N3.Sin.out CRALP.BulkTrig.J085N4.Sin.out CRALP.BulkTrig.J085N5.Sin.out CRALP.BulkTrig.J085N7.Sin.out CRALP.BulkTrig.J085N8.Sin.out CRALP.BulkTrig.J085N9.Sin.out CRALP.BulkTrig.J085N2.Cos.out CRALP.BulkTrig.J085N3.Cos.out CRALP.BulkTrig.J085N4.Cos.out CRALP.BulkTrig.J085N5.Cos.out CRALP.BulkTrig.J085N7.Cos.out CRALP.BulkTrig.J085N8.Cos.out CRALP.BulkTrig.J085N9.Cos.out) (minus d085.re logPiBox) (r2sBox 85 d085)).hi - (hssDBox true 85 (pdBox 85 CRALP.BulkTrig.J085N2.Sin.out CRALP.BulkTrig.J085N3.Sin.out CRALP.BulkTrig.J085N4.Sin.out CRALP.BulkTrig.J085N5.Sin.out CRALP.BulkTrig.J085N7.Sin.out CRALP.BulkTrig.J085N8.Sin.out CRALP.BulkTrig.J085N9.Sin.out CRALP.BulkTrig.J085N2.Cos.out CRALP.BulkTrig.J085N3.Cos.out CRALP.BulkTrig.J085N4.Cos.out CRALP.BulkTrig.J085N5.Cos.out CRALP.BulkTrig.J085N7.Cos.out CRALP.BulkTrig.J085N8.Cos.out CRALP.BulkTrig.J085N9.Cos.out) (minus d085.re logPiBox) (r2sBox 85 d085)).lo ≤ 10 ^ 270 := by decide +kernel
theorem o_hb85 : (hbBox true 85 (cmBox true 85) (pmpBox true 85 CRALP.BulkTrig.J085N2.Cos.out CRALP.BulkTrig.J085N3.Cos.out CRALP.BulkTrig.J085N4.Cos.out CRALP.BulkTrig.J085N5.Cos.out CRALP.BulkTrig.J085N7.Cos.out CRALP.BulkTrig.J085N8.Cos.out CRALP.BulkTrig.J085N9.Cos.out CRALP.BulkTrig.J085N2.Sin.out CRALP.BulkTrig.J085N3.Sin.out CRALP.BulkTrig.J085N4.Sin.out CRALP.BulkTrig.J085N5.Sin.out CRALP.BulkTrig.J085N7.Sin.out CRALP.BulkTrig.J085N8.Sin.out CRALP.BulkTrig.J085N9.Sin.out) lamBox085 (esB true 85 (gdiv d085.im (twoV 85)) lamBox085)).lo ≤ (hbBox true 85 (cmBox true 85) (pmpBox true 85 CRALP.BulkTrig.J085N2.Cos.out CRALP.BulkTrig.J085N3.Cos.out CRALP.BulkTrig.J085N4.Cos.out CRALP.BulkTrig.J085N5.Cos.out CRALP.BulkTrig.J085N7.Cos.out CRALP.BulkTrig.J085N8.Cos.out CRALP.BulkTrig.J085N9.Cos.out CRALP.BulkTrig.J085N2.Sin.out CRALP.BulkTrig.J085N3.Sin.out CRALP.BulkTrig.J085N4.Sin.out CRALP.BulkTrig.J085N5.Sin.out CRALP.BulkTrig.J085N7.Sin.out CRALP.BulkTrig.J085N8.Sin.out CRALP.BulkTrig.J085N9.Sin.out) lamBox085 (esB true 85 (gdiv d085.im (twoV 85)) lamBox085)).hi := by decide +kernel
theorem w_hb85 : (hbBox true 85 (cmBox true 85) (pmpBox true 85 CRALP.BulkTrig.J085N2.Cos.out CRALP.BulkTrig.J085N3.Cos.out CRALP.BulkTrig.J085N4.Cos.out CRALP.BulkTrig.J085N5.Cos.out CRALP.BulkTrig.J085N7.Cos.out CRALP.BulkTrig.J085N8.Cos.out CRALP.BulkTrig.J085N9.Cos.out CRALP.BulkTrig.J085N2.Sin.out CRALP.BulkTrig.J085N3.Sin.out CRALP.BulkTrig.J085N4.Sin.out CRALP.BulkTrig.J085N5.Sin.out CRALP.BulkTrig.J085N7.Sin.out CRALP.BulkTrig.J085N8.Sin.out CRALP.BulkTrig.J085N9.Sin.out) lamBox085 (esB true 85 (gdiv d085.im (twoV 85)) lamBox085)).hi - (hbBox true 85 (cmBox true 85) (pmpBox true 85 CRALP.BulkTrig.J085N2.Cos.out CRALP.BulkTrig.J085N3.Cos.out CRALP.BulkTrig.J085N4.Cos.out CRALP.BulkTrig.J085N5.Cos.out CRALP.BulkTrig.J085N7.Cos.out CRALP.BulkTrig.J085N8.Cos.out CRALP.BulkTrig.J085N9.Cos.out CRALP.BulkTrig.J085N2.Sin.out CRALP.BulkTrig.J085N3.Sin.out CRALP.BulkTrig.J085N4.Sin.out CRALP.BulkTrig.J085N5.Sin.out CRALP.BulkTrig.J085N7.Sin.out CRALP.BulkTrig.J085N8.Sin.out CRALP.BulkTrig.J085N9.Sin.out) lamBox085 (esB true 85 (gdiv d085.im (twoV 85)) lamBox085)).lo ≤ 10 ^ 270 := by decide +kernel

noncomputable def aiL (j : ℕ) : Grid := [aiB001, aiB002, aiB003, aiB004, aiB005, aiB006, aiB007, aiB008, aiB009, aiB010, aiB011, aiB012, aiB013, aiB014, aiB015, aiB016, aiB017, aiB018, aiB019, aiB020, aiB021, aiB022, aiB023, aiB024, aiB025, aiB026, aiB027, aiB028, aiB029, aiB030, aiB031, aiB032, aiB033, aiB034, aiB035, aiB036, aiB037, aiB038, aiB039, aiB040, aiB041, aiB042, aiB043, aiB044, aiB045, aiB046, aiB047, aiB048, aiB049, aiB050, aiB051, aiB052, aiB053, aiB054, aiB055, aiB056, aiB057, aiB058, aiB059, aiB060, aiB061, aiB062, aiB063, aiB064, aiB065, aiB066, aiB067, aiB068, aiB069, aiB070, aiB071, aiB072, aiB073, aiB074, aiB075, aiB076, aiB077, aiB078, aiB079, aiB080, aiB081, aiB082, aiB083, aiB084, aiB085].getD (j - 1) ⟨0, 0⟩

theorem ai_T (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ 85) (hp : j % 2 = 1) :
    Encl (aiL j) (CRALP.GammaEntries.AI true j) := by
  interval_cases j <;> first | (exfalso; omega) | skip
  exacts [ai001, ai003, ai005, ai007, ai009, ai011, ai013, ai015, ai017, ai019, ai021, ai023, ai025, ai027, ai029, ai031, ai033, ai035, ai037, ai039, ai041, ai043, ai045, ai047, ai049, ai051, ai053, ai055, ai057, ai059, ai061, ai063, ai065, ai067, ai069, ai071, ai073, ai075, ai077, ai079, ai081, ai083, ai085]

end CRALP.C49Probe

#print axioms CRALP.C49Probe.o_E1
#print axioms CRALP.C49Probe.w_E1
#print axioms CRALP.C49Probe.o_eBox
#print axioms CRALP.C49Probe.w_eBox
#print axioms CRALP.C49Probe.o_qp255
#print axioms CRALP.C49Probe.w_qp255
#print axioms CRALP.C49Probe.o_es1
#print axioms CRALP.C49Probe.w_es1
#print axioms CRALP.C49Probe.o_e2s1
#print axioms CRALP.C49Probe.w_e2s1
#print axioms CRALP.C49Probe.o_cm1
#print axioms CRALP.C49Probe.w_cm1
#print axioms CRALP.C49Probe.o_bmT
#print axioms CRALP.C49Probe.w_bmT
#print axioms CRALP.C49Probe.o_rs1
#print axioms CRALP.C49Probe.w_rs1
#print axioms CRALP.C49Probe.o_th1
#print axioms CRALP.C49Probe.w_th1
#print axioms CRALP.C49Probe.o_ai1
#print axioms CRALP.C49Probe.w_ai1
#print axioms CRALP.C49Probe.o_pd1
#print axioms CRALP.C49Probe.w_pd1
#print axioms CRALP.C49Probe.o_r2s1
#print axioms CRALP.C49Probe.w_r2s1
#print axioms CRALP.C49Probe.o_d1
#print axioms CRALP.C49Probe.w_d1
#print axioms CRALP.C49Probe.o_lam1
#print axioms CRALP.C49Probe.w_lam1
#print axioms CRALP.C49Probe.o_pmp1
#print axioms CRALP.C49Probe.w_pmp1
#print axioms CRALP.C49Probe.o_esB1
#print axioms CRALP.C49Probe.w_esB1
#print axioms CRALP.C49Probe.o_hb1
#print axioms CRALP.C49Probe.w_hb1
#print axioms CRALP.C49Probe.o_hbbT
#print axioms CRALP.C49Probe.w_hbbT
#print axioms CRALP.C49Probe.o_ai85
#print axioms CRALP.C49Probe.w_ai85
#print axioms CRALP.C49Probe.o_d85
#print axioms CRALP.C49Probe.w_d85
#print axioms CRALP.C49Probe.o_hb85
#print axioms CRALP.C49Probe.w_hb85
#print axioms CRALP.C49Probe.ai_T
