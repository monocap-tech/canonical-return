import PoleBoxes
import DigammaBoxes

/-!
# Pole constants

Boxes for the constants of the pole series and of `EsP`: `S1c = 1 - log 2`,
`S2c = 2ψ(5/4) - ψ(1) - ψ(3/2)` (from the accepted real-argument digamma boxes),
`S4c = π²/6 - 1 - 2(1 - log 2)`, the closed form `Kh e`, the resonant integral
`Ib e (1/2)` (closed form proved here), and `Lam j = gammaBracket (v j) - gammaBracket 0`.
-/

namespace CRALP.PoleConst

open CRALP.GridTrace CRALP.DirectedInterval CRALP.DirectedEvaluation CRALP.RationalTrace
  CRALP.ResolventEnclosure CRALP.FrequencyBoxes CRALP.PrimeBoxes CRALP.PoleBoxes CRALP.DigammaBoxes

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def s1cBox : Grid := minus (point 1) lg2

theorem s1c_encl : Encl s1cBox CRALP.PoleGamma.S1c := by
  have h := minusSound (pointSound 1) lg2_encl
  convert h using 1
  · rfl
  · (unfold CRALP.PoleGamma.S1c; push_cast) <;> ring

def s4cBox : Grid :=
  minus (minus (gdiv (gmul piBox piBox) (point 6)) (point 1)) (gmul (point 2) (minus (point 1) lg2))

theorem s4c_encl : Encl s4cBox CRALP.PoleGamma.S4c := by
  have h := minusSound (minusSound (gdivSound (gmulSound piBox_encl piBox_encl) (pointSound 6)
    ⟨by decide +kernel, by decide +kernel⟩) (pointSound 1))
    (gmulSound (pointSound 2) (minusSound (pointSound 1) lg2_encl))
  convert h using 1
  · rfl
  · (unfold CRALP.PoleGamma.S4c; push_cast) <;> ring

def s2cBox : Grid :=
  minus (minus (gmul (point 2) CRALP.DigammaFinal.RealArgs.outA5) CRALP.DigammaFinal.RealArgs.outA4)
    CRALP.DigammaFinal.RealArgs.outA6

theorem s2c_encl : Encl s2cBox CRALP.PoleGamma.S2c := by
  have p5 : CRALP.Coefficients.psiR (5/4) = (Complex.digamma (((5:ℤ):ℂ)/4)).re := by
    unfold CRALP.Coefficients.psiR
    rw [show (((5/4 : ℝ)) : ℂ) = ((5:ℤ):ℂ)/4 by norm_num]
  have p1 : CRALP.Coefficients.psiR 1 = (Complex.digamma (((4:ℤ):ℂ)/4)).re := by
    unfold CRALP.Coefficients.psiR
    rw [show (((1 : ℝ)) : ℂ) = ((4:ℤ):ℂ)/4 by norm_num]
  have p6 : CRALP.Coefficients.psiR (3/2) = (Complex.digamma (((6:ℤ):ℂ)/4)).re := by
    unfold CRALP.Coefficients.psiR
    rw [show (((3/2 : ℝ)) : ℂ) = ((6:ℤ):ℂ)/4 by norm_num]
  have h := minusSound (minusSound (gmulSound (pointSound 2) CRALP.DigammaFinal.RealArgs.digammaA5)
    CRALP.DigammaFinal.RealArgs.digammaA4) CRALP.DigammaFinal.RealArgs.digammaA6
  convert h using 1
  · rfl
  · (unfold CRALP.PoleGamma.S2c; rw [p5, p1, p6]; push_cast) <;> ring

/-! ## exp(2a) and Kh -/

def E4 : Grid := expBox 11 5

theorem E4_encl : Encl E4 (Real.exp (2 * CRALP.Assembly.a)) := by
  have h := expBox_encl 11 5 (by norm_num) (by norm_num)
  have e : ((11 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) = 2 * CRALP.Assembly.a := by unfold CRALP.Assembly.a; norm_num
  rw [e] at h
  exact h

theorem E4_pos : 0 < E4.lo ∧ 0 < E4.hi :=
  ⟨expBox_lo_pos 11 5 (by norm_num), hi_pos E4_encl (expBox_lo_pos 11 5 (by norm_num))⟩

def iE4 : Grid := gdiv (point 1) E4

theorem iE4_encl : Encl iE4 (Real.exp (2 * CRALP.Assembly.a))⁻¹ := by
  have h := gdivSound (pointSound 1) E4_encl E4_pos
  rw [show ((1 : ℤ) : ℝ) / Real.exp (2 * CRALP.Assembly.a) = (Real.exp (2 * CRALP.Assembly.a))⁻¹ by
    rw [Int.cast_one, one_div]] at h
  exact h

def c1 : Grid := half iE1
def c2 (e : Bool) : Grid := half (gmul (sgBox e) E1)

def khBox (e : Bool) : Grid :=
  gmul (point 2) (plus (plus
    (gmul (gmul c1 c1) (minus (minus E4 (point 1)) twoA))
    (gmul (gmul c1 (c2 e)) (plus (minus (plus (half (gmul twoA twoA)) twoA) (point 1)) iE4)))
    (gmul (gmul (c2 e) (c2 e)) (minus (point 1) (gmul (plus twoA (point 1)) iE4))))

theorem kh_encl (e : Bool) : Encl (khBox e) (CRALP.PoleGamma.Kh e) := by
  have hc1 := half_encl iE1_encl
  have hc2 := half_encl (gmulSound (sg_encl e) E1_encl)
  have h := gmulSound (pointSound 2) (plusSound (plusSound
    (gmulSound (gmulSound hc1 hc1) (minusSound (minusSound E4_encl (pointSound 1)) twoA_encl))
    (gmulSound (gmulSound hc1 hc2) (plusSound (minusSound (plusSound
      (half_encl (gmulSound twoA_encl twoA_encl)) twoA_encl) (pointSound 1)) iE4_encl)))
    (gmulSound (gmulSound hc2 hc2) (minusSound (pointSound 1)
      (gmulSound (plusSound twoA_encl (pointSound 1)) iE4_encl))))
  convert h using 1
  · rfl
  · (unfold CRALP.PoleGamma.Kh; rw [exp_neg_half, Real.exp_neg]; push_cast) <;> ring

/-! ## The resonant integral Ib e (1/2) -/

theorem Ib_half (e : Bool) : CRALP.PoleGamma.Ib e (1/2)
    = Real.exp (-(CRALP.Assembly.a / 2)) / 2 * (2 * CRALP.Assembly.a + CRALP.Entries.sg e * (Real.exp CRALP.Assembly.a - Real.exp (-CRALP.Assembly.a))) := by
  have hpt : ∀ x : ℝ, CRALP.Entries.P e x * Real.exp (-(1/2) * (x + CRALP.Assembly.a))
      = Real.exp (-(CRALP.Assembly.a / 2)) / 2 * (1 + CRALP.Entries.sg e * Real.exp (-x)) := by
    intro x
    have e1 : Real.exp (x / 2) * Real.exp (-(1/2) * (x + CRALP.Assembly.a)) = Real.exp (-(CRALP.Assembly.a / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-(x / 2)) * Real.exp (-(1/2) * (x + CRALP.Assembly.a))
        = Real.exp (-(CRALP.Assembly.a / 2)) * Real.exp (-x) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    cases e
    · show Real.sinh (x / 2) * Real.exp (-(1/2) * (x + CRALP.Assembly.a))
        = Real.exp (-(CRALP.Assembly.a / 2)) / 2 * (1 + (-1) * Real.exp (-x))
      rw [Real.sinh_eq]
      linear_combination (1/2 : ℝ) * e1 - (1/2 : ℝ) * e2
    · show Real.cosh (x / 2) * Real.exp (-(1/2) * (x + CRALP.Assembly.a))
        = Real.exp (-(CRALP.Assembly.a / 2)) / 2 * (1 + 1 * Real.exp (-x))
      rw [Real.cosh_eq]
      linear_combination (1/2 : ℝ) * e1 + (1/2 : ℝ) * e2
  set C := Real.exp (-(CRALP.Assembly.a / 2)) / 2
  set s := CRALP.Entries.sg e
  have hF : ∀ x : ℝ, HasDerivAt (fun y => C * (y - s * Real.exp (-y))) (C * (1 + s * Real.exp (-x))) x := by
    intro x
    have h1 : HasDerivAt (fun y => Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
      (hasDerivAt_neg x).exp
    have h2 := ((hasDerivAt_id' x).sub (h1.const_mul s)).const_mul C
    refine h2.congr_deriv ?_
    ring
  unfold CRALP.PoleGamma.Ib
  simp_rw [hpt]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
    ((by fun_prop : Continuous fun x : ℝ => C * (1 + s * Real.exp (-x))).intervalIntegrable _ _)]
  rw [neg_neg]
  ring

def ibBox (e : Bool) : Grid := gmul (half iE1) (plus twoA (gmul (sgBox e) (minus E2 iE2)))

theorem ib_encl (e : Bool) : Encl (ibBox e) (CRALP.PoleGamma.Ib e (1/2)) := by
  have h := gmulSound (half_encl iE1_encl) (plusSound twoA_encl
    (gmulSound (sg_encl e) (minusSound E2_encl iE2_encl)))
  rw [Ib_half]
  convert h using 1
  · rfl
  · simp only [Real.exp_neg]

/-! ## Lam j -/

noncomputable def lamBox001 : Grid := minus (minus d001.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam001 : Encl lamBox001 (CRALP.PoleGamma.Lam 1) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb001 gb0
noncomputable def lamBox002 : Grid := minus (minus d002.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam002 : Encl lamBox002 (CRALP.PoleGamma.Lam 2) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb002 gb0
noncomputable def lamBox003 : Grid := minus (minus d003.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam003 : Encl lamBox003 (CRALP.PoleGamma.Lam 3) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb003 gb0
noncomputable def lamBox004 : Grid := minus (minus d004.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam004 : Encl lamBox004 (CRALP.PoleGamma.Lam 4) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb004 gb0
noncomputable def lamBox005 : Grid := minus (minus d005.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam005 : Encl lamBox005 (CRALP.PoleGamma.Lam 5) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb005 gb0
noncomputable def lamBox006 : Grid := minus (minus d006.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam006 : Encl lamBox006 (CRALP.PoleGamma.Lam 6) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb006 gb0
noncomputable def lamBox007 : Grid := minus (minus d007.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam007 : Encl lamBox007 (CRALP.PoleGamma.Lam 7) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb007 gb0
noncomputable def lamBox008 : Grid := minus (minus d008.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam008 : Encl lamBox008 (CRALP.PoleGamma.Lam 8) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb008 gb0
noncomputable def lamBox009 : Grid := minus (minus d009.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam009 : Encl lamBox009 (CRALP.PoleGamma.Lam 9) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb009 gb0
noncomputable def lamBox010 : Grid := minus (minus d010.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam010 : Encl lamBox010 (CRALP.PoleGamma.Lam 10) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb010 gb0
noncomputable def lamBox011 : Grid := minus (minus d011.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam011 : Encl lamBox011 (CRALP.PoleGamma.Lam 11) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb011 gb0
noncomputable def lamBox012 : Grid := minus (minus d012.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam012 : Encl lamBox012 (CRALP.PoleGamma.Lam 12) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb012 gb0
noncomputable def lamBox013 : Grid := minus (minus d013.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam013 : Encl lamBox013 (CRALP.PoleGamma.Lam 13) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb013 gb0
noncomputable def lamBox014 : Grid := minus (minus d014.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam014 : Encl lamBox014 (CRALP.PoleGamma.Lam 14) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb014 gb0
noncomputable def lamBox015 : Grid := minus (minus d015.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam015 : Encl lamBox015 (CRALP.PoleGamma.Lam 15) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb015 gb0
noncomputable def lamBox016 : Grid := minus (minus d016.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam016 : Encl lamBox016 (CRALP.PoleGamma.Lam 16) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb016 gb0
noncomputable def lamBox017 : Grid := minus (minus d017.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam017 : Encl lamBox017 (CRALP.PoleGamma.Lam 17) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb017 gb0
noncomputable def lamBox018 : Grid := minus (minus d018.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam018 : Encl lamBox018 (CRALP.PoleGamma.Lam 18) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb018 gb0
noncomputable def lamBox019 : Grid := minus (minus d019.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam019 : Encl lamBox019 (CRALP.PoleGamma.Lam 19) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb019 gb0
noncomputable def lamBox020 : Grid := minus (minus d020.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam020 : Encl lamBox020 (CRALP.PoleGamma.Lam 20) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb020 gb0
noncomputable def lamBox021 : Grid := minus (minus d021.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam021 : Encl lamBox021 (CRALP.PoleGamma.Lam 21) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb021 gb0
noncomputable def lamBox022 : Grid := minus (minus d022.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam022 : Encl lamBox022 (CRALP.PoleGamma.Lam 22) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb022 gb0
noncomputable def lamBox023 : Grid := minus (minus d023.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam023 : Encl lamBox023 (CRALP.PoleGamma.Lam 23) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb023 gb0
noncomputable def lamBox024 : Grid := minus (minus d024.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam024 : Encl lamBox024 (CRALP.PoleGamma.Lam 24) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb024 gb0
noncomputable def lamBox025 : Grid := minus (minus d025.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam025 : Encl lamBox025 (CRALP.PoleGamma.Lam 25) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb025 gb0
noncomputable def lamBox026 : Grid := minus (minus d026.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam026 : Encl lamBox026 (CRALP.PoleGamma.Lam 26) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb026 gb0
noncomputable def lamBox027 : Grid := minus (minus d027.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam027 : Encl lamBox027 (CRALP.PoleGamma.Lam 27) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb027 gb0
noncomputable def lamBox028 : Grid := minus (minus d028.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam028 : Encl lamBox028 (CRALP.PoleGamma.Lam 28) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb028 gb0
noncomputable def lamBox029 : Grid := minus (minus d029.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam029 : Encl lamBox029 (CRALP.PoleGamma.Lam 29) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb029 gb0
noncomputable def lamBox030 : Grid := minus (minus d030.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam030 : Encl lamBox030 (CRALP.PoleGamma.Lam 30) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb030 gb0
noncomputable def lamBox031 : Grid := minus (minus d031.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam031 : Encl lamBox031 (CRALP.PoleGamma.Lam 31) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb031 gb0
noncomputable def lamBox032 : Grid := minus (minus d032.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam032 : Encl lamBox032 (CRALP.PoleGamma.Lam 32) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb032 gb0
noncomputable def lamBox033 : Grid := minus (minus d033.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam033 : Encl lamBox033 (CRALP.PoleGamma.Lam 33) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb033 gb0
noncomputable def lamBox034 : Grid := minus (minus d034.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam034 : Encl lamBox034 (CRALP.PoleGamma.Lam 34) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb034 gb0
noncomputable def lamBox035 : Grid := minus (minus d035.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam035 : Encl lamBox035 (CRALP.PoleGamma.Lam 35) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb035 gb0
noncomputable def lamBox036 : Grid := minus (minus d036.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam036 : Encl lamBox036 (CRALP.PoleGamma.Lam 36) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb036 gb0
noncomputable def lamBox037 : Grid := minus (minus d037.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam037 : Encl lamBox037 (CRALP.PoleGamma.Lam 37) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb037 gb0
noncomputable def lamBox038 : Grid := minus (minus d038.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam038 : Encl lamBox038 (CRALP.PoleGamma.Lam 38) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb038 gb0
noncomputable def lamBox039 : Grid := minus (minus d039.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam039 : Encl lamBox039 (CRALP.PoleGamma.Lam 39) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb039 gb0
noncomputable def lamBox040 : Grid := minus (minus d040.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam040 : Encl lamBox040 (CRALP.PoleGamma.Lam 40) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb040 gb0
noncomputable def lamBox041 : Grid := minus (minus d041.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam041 : Encl lamBox041 (CRALP.PoleGamma.Lam 41) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb041 gb0
noncomputable def lamBox042 : Grid := minus (minus d042.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam042 : Encl lamBox042 (CRALP.PoleGamma.Lam 42) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb042 gb0
noncomputable def lamBox043 : Grid := minus (minus d043.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam043 : Encl lamBox043 (CRALP.PoleGamma.Lam 43) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb043 gb0
noncomputable def lamBox044 : Grid := minus (minus d044.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam044 : Encl lamBox044 (CRALP.PoleGamma.Lam 44) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb044 gb0
noncomputable def lamBox045 : Grid := minus (minus d045.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam045 : Encl lamBox045 (CRALP.PoleGamma.Lam 45) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb045 gb0
noncomputable def lamBox046 : Grid := minus (minus d046.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam046 : Encl lamBox046 (CRALP.PoleGamma.Lam 46) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb046 gb0
noncomputable def lamBox047 : Grid := minus (minus d047.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam047 : Encl lamBox047 (CRALP.PoleGamma.Lam 47) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb047 gb0
noncomputable def lamBox048 : Grid := minus (minus d048.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam048 : Encl lamBox048 (CRALP.PoleGamma.Lam 48) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb048 gb0
noncomputable def lamBox049 : Grid := minus (minus d049.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam049 : Encl lamBox049 (CRALP.PoleGamma.Lam 49) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb049 gb0
noncomputable def lamBox050 : Grid := minus (minus d050.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam050 : Encl lamBox050 (CRALP.PoleGamma.Lam 50) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb050 gb0
noncomputable def lamBox051 : Grid := minus (minus d051.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam051 : Encl lamBox051 (CRALP.PoleGamma.Lam 51) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb051 gb0
noncomputable def lamBox052 : Grid := minus (minus d052.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam052 : Encl lamBox052 (CRALP.PoleGamma.Lam 52) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb052 gb0
noncomputable def lamBox053 : Grid := minus (minus d053.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam053 : Encl lamBox053 (CRALP.PoleGamma.Lam 53) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb053 gb0
noncomputable def lamBox054 : Grid := minus (minus d054.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam054 : Encl lamBox054 (CRALP.PoleGamma.Lam 54) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb054 gb0
noncomputable def lamBox055 : Grid := minus (minus d055.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam055 : Encl lamBox055 (CRALP.PoleGamma.Lam 55) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb055 gb0
noncomputable def lamBox056 : Grid := minus (minus d056.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam056 : Encl lamBox056 (CRALP.PoleGamma.Lam 56) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb056 gb0
noncomputable def lamBox057 : Grid := minus (minus d057.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam057 : Encl lamBox057 (CRALP.PoleGamma.Lam 57) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb057 gb0
noncomputable def lamBox058 : Grid := minus (minus d058.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam058 : Encl lamBox058 (CRALP.PoleGamma.Lam 58) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb058 gb0
noncomputable def lamBox059 : Grid := minus (minus d059.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam059 : Encl lamBox059 (CRALP.PoleGamma.Lam 59) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb059 gb0
noncomputable def lamBox060 : Grid := minus (minus d060.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam060 : Encl lamBox060 (CRALP.PoleGamma.Lam 60) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb060 gb0
noncomputable def lamBox061 : Grid := minus (minus d061.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam061 : Encl lamBox061 (CRALP.PoleGamma.Lam 61) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb061 gb0
noncomputable def lamBox062 : Grid := minus (minus d062.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam062 : Encl lamBox062 (CRALP.PoleGamma.Lam 62) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb062 gb0
noncomputable def lamBox063 : Grid := minus (minus d063.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam063 : Encl lamBox063 (CRALP.PoleGamma.Lam 63) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb063 gb0
noncomputable def lamBox064 : Grid := minus (minus d064.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam064 : Encl lamBox064 (CRALP.PoleGamma.Lam 64) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb064 gb0
noncomputable def lamBox065 : Grid := minus (minus d065.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam065 : Encl lamBox065 (CRALP.PoleGamma.Lam 65) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb065 gb0
noncomputable def lamBox066 : Grid := minus (minus d066.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam066 : Encl lamBox066 (CRALP.PoleGamma.Lam 66) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb066 gb0
noncomputable def lamBox067 : Grid := minus (minus d067.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam067 : Encl lamBox067 (CRALP.PoleGamma.Lam 67) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb067 gb0
noncomputable def lamBox068 : Grid := minus (minus d068.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam068 : Encl lamBox068 (CRALP.PoleGamma.Lam 68) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb068 gb0
noncomputable def lamBox069 : Grid := minus (minus d069.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam069 : Encl lamBox069 (CRALP.PoleGamma.Lam 69) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb069 gb0
noncomputable def lamBox070 : Grid := minus (minus d070.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam070 : Encl lamBox070 (CRALP.PoleGamma.Lam 70) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb070 gb0
noncomputable def lamBox071 : Grid := minus (minus d071.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam071 : Encl lamBox071 (CRALP.PoleGamma.Lam 71) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb071 gb0
noncomputable def lamBox072 : Grid := minus (minus d072.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam072 : Encl lamBox072 (CRALP.PoleGamma.Lam 72) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb072 gb0
noncomputable def lamBox073 : Grid := minus (minus d073.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam073 : Encl lamBox073 (CRALP.PoleGamma.Lam 73) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb073 gb0
noncomputable def lamBox074 : Grid := minus (minus d074.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam074 : Encl lamBox074 (CRALP.PoleGamma.Lam 74) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb074 gb0
noncomputable def lamBox075 : Grid := minus (minus d075.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam075 : Encl lamBox075 (CRALP.PoleGamma.Lam 75) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb075 gb0
noncomputable def lamBox076 : Grid := minus (minus d076.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam076 : Encl lamBox076 (CRALP.PoleGamma.Lam 76) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb076 gb0
noncomputable def lamBox077 : Grid := minus (minus d077.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam077 : Encl lamBox077 (CRALP.PoleGamma.Lam 77) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb077 gb0
noncomputable def lamBox078 : Grid := minus (minus d078.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam078 : Encl lamBox078 (CRALP.PoleGamma.Lam 78) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb078 gb0
noncomputable def lamBox079 : Grid := minus (minus d079.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam079 : Encl lamBox079 (CRALP.PoleGamma.Lam 79) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb079 gb0
noncomputable def lamBox080 : Grid := minus (minus d080.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam080 : Encl lamBox080 (CRALP.PoleGamma.Lam 80) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb080 gb0
noncomputable def lamBox081 : Grid := minus (minus d081.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam081 : Encl lamBox081 (CRALP.PoleGamma.Lam 81) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb081 gb0
noncomputable def lamBox082 : Grid := minus (minus d082.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam082 : Encl lamBox082 (CRALP.PoleGamma.Lam 82) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb082 gb0
noncomputable def lamBox083 : Grid := minus (minus d083.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam083 : Encl lamBox083 (CRALP.PoleGamma.Lam 83) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb083 gb0
noncomputable def lamBox084 : Grid := minus (minus d084.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam084 : Encl lamBox084 (CRALP.PoleGamma.Lam 84) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb084 gb0
noncomputable def lamBox085 : Grid := minus (minus d085.re logPiBox) (minus CRALP.DigammaFinal.RealArgs.outA1 logPiBox)
theorem lam085 : Encl lamBox085 (CRALP.PoleGamma.Lam 85) := by
  unfold CRALP.PoleGamma.Lam
  exact minusSound gb085 gb0

end CRALP.PoleConst

#print axioms CRALP.PoleConst.s1c_encl
#print axioms CRALP.PoleConst.s4c_encl
#print axioms CRALP.PoleConst.s2c_encl
#print axioms CRALP.PoleConst.E4_encl
#print axioms CRALP.PoleConst.iE4_encl
#print axioms CRALP.PoleConst.kh_encl
#print axioms CRALP.PoleConst.Ib_half
#print axioms CRALP.PoleConst.ib_encl
#print axioms CRALP.PoleConst.lam001
#print axioms CRALP.PoleConst.lam002
#print axioms CRALP.PoleConst.lam003
#print axioms CRALP.PoleConst.lam004
#print axioms CRALP.PoleConst.lam005
#print axioms CRALP.PoleConst.lam006
#print axioms CRALP.PoleConst.lam007
#print axioms CRALP.PoleConst.lam008
#print axioms CRALP.PoleConst.lam009
#print axioms CRALP.PoleConst.lam010
#print axioms CRALP.PoleConst.lam011
#print axioms CRALP.PoleConst.lam012
#print axioms CRALP.PoleConst.lam013
#print axioms CRALP.PoleConst.lam014
#print axioms CRALP.PoleConst.lam015
#print axioms CRALP.PoleConst.lam016
#print axioms CRALP.PoleConst.lam017
#print axioms CRALP.PoleConst.lam018
#print axioms CRALP.PoleConst.lam019
#print axioms CRALP.PoleConst.lam020
#print axioms CRALP.PoleConst.lam021
#print axioms CRALP.PoleConst.lam022
#print axioms CRALP.PoleConst.lam023
#print axioms CRALP.PoleConst.lam024
#print axioms CRALP.PoleConst.lam025
#print axioms CRALP.PoleConst.lam026
#print axioms CRALP.PoleConst.lam027
#print axioms CRALP.PoleConst.lam028
#print axioms CRALP.PoleConst.lam029
#print axioms CRALP.PoleConst.lam030
#print axioms CRALP.PoleConst.lam031
#print axioms CRALP.PoleConst.lam032
#print axioms CRALP.PoleConst.lam033
#print axioms CRALP.PoleConst.lam034
#print axioms CRALP.PoleConst.lam035
#print axioms CRALP.PoleConst.lam036
#print axioms CRALP.PoleConst.lam037
#print axioms CRALP.PoleConst.lam038
#print axioms CRALP.PoleConst.lam039
#print axioms CRALP.PoleConst.lam040
#print axioms CRALP.PoleConst.lam041
#print axioms CRALP.PoleConst.lam042
#print axioms CRALP.PoleConst.lam043
#print axioms CRALP.PoleConst.lam044
#print axioms CRALP.PoleConst.lam045
#print axioms CRALP.PoleConst.lam046
#print axioms CRALP.PoleConst.lam047
#print axioms CRALP.PoleConst.lam048
#print axioms CRALP.PoleConst.lam049
#print axioms CRALP.PoleConst.lam050
#print axioms CRALP.PoleConst.lam051
#print axioms CRALP.PoleConst.lam052
#print axioms CRALP.PoleConst.lam053
#print axioms CRALP.PoleConst.lam054
#print axioms CRALP.PoleConst.lam055
#print axioms CRALP.PoleConst.lam056
#print axioms CRALP.PoleConst.lam057
#print axioms CRALP.PoleConst.lam058
#print axioms CRALP.PoleConst.lam059
#print axioms CRALP.PoleConst.lam060
#print axioms CRALP.PoleConst.lam061
#print axioms CRALP.PoleConst.lam062
#print axioms CRALP.PoleConst.lam063
#print axioms CRALP.PoleConst.lam064
#print axioms CRALP.PoleConst.lam065
#print axioms CRALP.PoleConst.lam066
#print axioms CRALP.PoleConst.lam067
#print axioms CRALP.PoleConst.lam068
#print axioms CRALP.PoleConst.lam069
#print axioms CRALP.PoleConst.lam070
#print axioms CRALP.PoleConst.lam071
#print axioms CRALP.PoleConst.lam072
#print axioms CRALP.PoleConst.lam073
#print axioms CRALP.PoleConst.lam074
#print axioms CRALP.PoleConst.lam075
#print axioms CRALP.PoleConst.lam076
#print axioms CRALP.PoleConst.lam077
#print axioms CRALP.PoleConst.lam078
#print axioms CRALP.PoleConst.lam079
#print axioms CRALP.PoleConst.lam080
#print axioms CRALP.PoleConst.lam081
#print axioms CRALP.PoleConst.lam082
#print axioms CRALP.PoleConst.lam083
#print axioms CRALP.PoleConst.lam084
#print axioms CRALP.PoleConst.lam085
