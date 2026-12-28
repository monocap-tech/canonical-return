import FarPole
import PoleConst
import NativeFormAttachment

/-!
# Tail lemmas past the trial band

Bounds on the literal form's coefficients at a high sine mode, for the tail estimates of
CR-ALP-049 and its successors (050 to 053). They hold for every mode from the stated index on,
not only past the cutoff 2049 of `FarCoeff` and `FarPole`, whose lemmas they reuse.

* `abs_AI_lt_six`: `|AI e j| < 6` for `j ≥ 2` (049 uses it for `j > 85`).
* `hb_le`: the mode-pole entry of 046 against the pole coefficient,
  `|hb046 e j| ≤ (2 log j + 60) |cm e j|` for `j ≥ 86` (049 uses it for `j > 205`).

The prime term's bound `21/8` on the window is `PrimeNorm.prime_term_bound`.
-/

namespace CRALP.TailLemmas

open Finset Filter CRALP.Assembly CRALP.Entries CRALP.GammaSine CRALP.GammaEntries
  CRALP.PoleGamma CRALP.Assemble CRALP.FarCoeff CRALP.FarSeries CRALP.FarPole
  CRALP.Coefficients CRALP.Represent
open scoped Real BigOperators

/-! ## The mode frequency -/

lemma v_pos {j : ℕ} (hj : 1 ≤ j) : 0 < v j := by
  have h := v_low j
  have : (1 : ℝ) ≤ j := by exact_mod_cast hj
  linarith

lemma v_ge {j : ℕ} (hj : 86 ≤ j) : 100 ≤ v j := by
  have h := v_low j
  have : (86 : ℝ) ≤ j := by exact_mod_cast hj
  linarith

lemma Rs_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ Rs u := by
  have h : HasSum (fun m => 1 / ((bm m) ^ 2 + u ^ 2)) (Rs u) := R_eq u hu.ne'
  exact h.nonneg fun m => by positivity

/-! ## The resolvent factor `AI` -/

theorem abs_AG_le_all (e : Bool) (j : ℕ) (hj : 1 ≤ j) : |AG e j| ≤ 2 / v j + π / 4 := by
  have u0 := v_pos hj
  have R0 := Rs_nonneg u0
  have E0 := Es_nonneg (v j)
  have s : |sg e| = 1 := by cases e <;> simp [sg]
  have abs1 : |AG e j| ≤ v j * Rs (v j) + v j * Es (v j) := by
    unfold AG
    rw [abs_mul, abs_of_pos u0, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ u0.le
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, s, one_mul, abs_of_nonneg R0, abs_of_nonneg E0]
  have h1 := res_le (v j) u0
  have h2 : v j * Es (v j) ≤ 1 / v j := by
    refine (mul_le_mul_of_nonneg_left (Es_le (v j) u0) u0.le).trans (le_of_eq ?_)
    field_simp
  have e2 : 2 / v j = 1 / v j + 1 / v j := by ring
  linarith

theorem abs_AI_le (e : Bool) (j : ℕ) (hj : 1 ≤ j) : |AI e j| ≤ 4 + π / 4 + 2 / v j := by
  rw [AI_split]
  have h1 := abs_AG_le_all e j hj
  have h2 := abs_th_le j
  have h3 := abs_add_le (AG e j) (th j)
  linarith

/-- **049's `|AI_j| < 6`**, for every mode from 2 on. -/
theorem abs_AI_lt_six (e : Bool) (j : ℕ) (hj : 2 ≤ j) : |AI e j| < 6 := by
  have h := abs_AI_le e j (by omega)
  have hv := v_low j
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have v0 : 30 / 11 ≤ v j := by linarith
  have h2 : 2 / v j ≤ 11 / 15 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hpi := Real.pi_lt_d4
  linarith

/-! ## Elementary bounds on the pole constants -/

lemma cosh_le_exp_abs (y : ℝ) : Real.cosh y ≤ Real.exp |y| := by
  rw [Real.cosh_eq]
  have h1 : Real.exp y ≤ Real.exp |y| := Real.exp_le_exp.mpr (le_abs_self y)
  have h2 : Real.exp (-y) ≤ Real.exp |y| := Real.exp_le_exp.mpr (neg_le_abs y)
  linarith

lemma abs_sinh_le_exp_abs (y : ℝ) : |Real.sinh y| ≤ Real.exp |y| := by
  rw [Real.sinh_eq]
  have h1 : Real.exp y ≤ Real.exp |y| := Real.exp_le_exp.mpr (le_abs_self y)
  have h2 : Real.exp (-y) ≤ Real.exp |y| := Real.exp_le_exp.mpr (neg_le_abs y)
  have p1 := Real.exp_pos y
  have p2 := Real.exp_pos (-y)
  rw [abs_le]
  constructor <;> linarith

lemma P_abs_le (e : Bool) (x : ℝ) : |P e x| ≤ Real.exp (|x| / 2) := by
  have hx : |x / 2| = |x| / 2 := by rw [abs_div, abs_two]
  cases e
  · show |Real.sinh (x / 2)| ≤ _
    rw [← hx]
    exact abs_sinh_le_exp_abs _
  · show |Real.cosh (x / 2)| ≤ _
    rw [abs_of_pos (Real.cosh_pos _), ← hx]
    exact cosh_le_exp_abs _

lemma P'_abs_le (e : Bool) (x : ℝ) : |P' e x| ≤ Real.exp (|x| / 2) / 2 := by
  have hx : |x / 2| = |x| / 2 := by rw [abs_div, abs_two]
  cases e
  · show |Real.cosh (x / 2) / 2| ≤ _
    rw [abs_div, abs_two, abs_of_pos (Real.cosh_pos _)]
    have := cosh_le_exp_abs (x / 2)
    rw [hx] at this
    linarith
  · show |Real.sinh (x / 2) / 2| ≤ _
    rw [abs_div, abs_two]
    have := abs_sinh_le_exp_abs (x / 2)
    rw [hx] at this
    linarith

lemma exp_a_half_lt : Real.exp (a / 2) < 2 := by
  have h : a / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    unfold a
    norm_num at this ⊢
    linarith
  calc Real.exp (a / 2) < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr h
    _ = 2 := Real.exp_log (by norm_num)

lemma abs_neg_a : |-a| = a := by
  rw [abs_neg, abs_of_pos a_pos']

lemma b0_abs_ge (e : Bool) : 1 / 2 ≤ |b0 e| := by
  cases e
  · show 1 / 2 ≤ |Real.sinh (-a / 2)|
    have e1 : -a / 2 = -(11 / 20 : ℝ) := by unfold a; norm_num
    rw [e1, Real.sinh_neg, abs_neg,
      abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by norm_num : (0 : ℝ) ≤ 11 / 20))]
    have := Real.self_le_sinh_iff.mpr (show (0 : ℝ) ≤ 11 / 20 by norm_num)
    linarith
  · show 1 / 2 ≤ |Real.cosh (-a / 2)|
    rw [abs_of_pos (Real.cosh_pos _)]
    have := Real.one_le_cosh (-a / 2)
    linarith

lemma b0_abs_pos (e : Bool) : 0 < |b0 e| := lt_of_lt_of_le (by norm_num) (b0_abs_ge e)

lemma b1_abs_le (e : Bool) : |b1 e| ≤ 1 := by
  have h := P'_abs_le e (-a)
  rw [abs_neg_a] at h
  have := exp_a_half_lt
  show |P' e (-a)| ≤ 1
  linarith

lemma S1c_abs_le : |S1c| ≤ 31 / 100 := by
  unfold S1c
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  norm_num at l1 l2
  rw [abs_le]
  constructor <;> linarith

lemma S2c_abs_le : |S2c| ≤ 1 := by
  have h := CRALP.PoleConst.s2c_encl
  have h1 : CRALP.GridTrace.val CRALP.PoleConst.s2cBox.lo ≤ S2c := h.1
  have h2 : S2c ≤ CRALP.GridTrace.val CRALP.PoleConst.s2cBox.hi := h.2
  have z1 : -CRALP.DirectedEvaluation.logScale ≤ CRALP.PoleConst.s2cBox.lo := by decide +kernel
  have z2 : CRALP.PoleConst.s2cBox.hi ≤ CRALP.DirectedEvaluation.logScale := by decide +kernel
  have sp := CRALP.GridTrace.scalePosReal
  have r1 : (-(CRALP.DirectedEvaluation.logScale : ℝ)) ≤ (CRALP.PoleConst.s2cBox.lo : ℝ) := by
    exact_mod_cast z1
  have r2 : (CRALP.PoleConst.s2cBox.hi : ℝ) ≤ (CRALP.DirectedEvaluation.logScale : ℝ) := by
    exact_mod_cast z2
  have v1 : -1 ≤ CRALP.GridTrace.val CRALP.PoleConst.s2cBox.lo := by
    unfold CRALP.GridTrace.val
    rw [le_div_iff₀ sp]
    linarith
  have v2 : CRALP.GridTrace.val CRALP.PoleConst.s2cBox.hi ≤ 1 := by
    unfold CRALP.GridTrace.val
    rw [div_le_iff₀ sp]
    linarith
  rw [abs_le]
  constructor <;> linarith

lemma Ib_abs_le (e : Bool) : |Ib e (1 / 2)| ≤ 31 / 10 := by
  rw [CRALP.PoleConst.Ib_half]
  have ha := a_pos'
  have p1 : 0 < Real.exp (-(a / 2)) := Real.exp_pos _
  have q1 : Real.exp (-(a / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have p2 : 0 < Real.exp (-a) := Real.exp_pos _
  have h0 : Real.exp (-a) ≤ Real.exp a := Real.exp_le_exp.mpr (by linarith)
  have eh := exp_a_half_lt
  have ph : 0 < Real.exp (a / 2) := Real.exp_pos _
  have ea : Real.exp a = Real.exp (a / 2) * Real.exp (a / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have ea4 : Real.exp a < 4 := by rw [ea]; nlinarith
  have s : |sg e| = 1 := by cases e <;> simp [sg]
  have k1 : |2 * a| = 2 * a := abs_of_pos (by linarith)
  have k2 : |sg e * (Real.exp a - Real.exp (-a))| = Real.exp a - Real.exp (-a) := by
    rw [abs_mul, s, one_mul, abs_of_nonneg (by linarith)]
  have hin : |2 * a + sg e * (Real.exp a - Real.exp (-a))| ≤ 2 * a + Real.exp a := by
    have := abs_add_le (2 * a) (sg e * (Real.exp a - Real.exp (-a)))
    linarith
  rw [abs_mul, abs_div, abs_of_pos p1, abs_two]
  have aa : a = 11 / 10 := rfl
  have hb : |2 * a + sg e * (Real.exp a - Real.exp (-a))| ≤ 31 / 5 := by
    linarith
  have hn := abs_nonneg (2 * a + sg e * (Real.exp a - Real.exp (-a)))
  nlinarith

lemma log_S_le {n : ℕ} (hn : n ∈ PrimeNorm.S) : 0 ≤ Real.log n ∧ Real.log n ≤ 2773 / 1000 := by
  have hb : 1 ≤ n ∧ n ≤ 9 := by
    simp [PrimeNorm.S] at hn
    omega
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hb.1
  have h9 : (n : ℝ) ≤ 16 := by
    have : (n : ℝ) ≤ 9 := by exact_mod_cast hb.2
    linarith
  refine ⟨Real.log_nonneg h1, ?_⟩
  have l16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have m := Real.log_le_log (by linarith) h9
  have l2 := Real.log_two_lt_d9
  norm_num at l2
  linarith

lemma Pn_abs_le (e : Bool) {n : ℕ} (hn : n ∈ PrimeNorm.S) :
    |P e (Real.log n - a)| ≤ 2718282 / 1000000 := by
  have h := P_abs_le e (Real.log n - a)
  obtain ⟨l0, l1⟩ := log_S_le hn
  have aa : a = 11 / 10 := rfl
  have hx : |Real.log n - a| ≤ 2 := by
    rw [abs_le, aa]
    constructor <;> linarith
  have m : Real.exp (|Real.log n - a| / 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have e1 := Real.exp_one_lt_d9
  norm_num at e1
  linarith

/-! ## The exponentially small part of `EsP` -/

lemma ex_geo (n : ℕ) : ex (bm (n+1)) ≤ (1 / 2) * (1 / 2) ^ n := by
  have h := exp_geo (n+1)
  have hp : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
  have hs : (1 / 2 : ℝ) ^ (n+1) = (1 / 2) ^ n * (1 / 2) := pow_succ _ _
  have : ex (bm (n+1)) = Real.exp (-(bm (n+1)) * (2 * a)) := rfl
  rw [this]
  nlinarith

lemma ec_abs_le (e : Bool) (n : ℕ) : |ec e n| ≤ ex (bm (n+1)) * (|b0 e| + |b1 e|) := by
  have hb := bm_big n
  have β0 : 0 < bm (n+1) := by linarith
  have q0 : 0 < bm (n+1) ^ 2 - 1/4 := by linarith [q_big n]
  have s : |sg e| = 1 := by cases e <;> simp [sg]
  have x0 : 0 < ex (bm (n+1)) := Real.exp_pos _
  unfold ec
  rw [abs_div, abs_of_pos q0, div_le_iff₀ q0, abs_mul, abs_mul, s, one_mul, abs_of_pos x0]
  have w : |bm (n+1) * b0 e - b1 e| ≤ bm (n+1) * |b0 e| + |b1 e| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos β0]
  have k1 : bm (n+1) ≤ bm (n+1) ^ 2 - 1/4 := by nlinarith
  have k2 : 1 ≤ bm (n+1) ^ 2 - 1/4 := by linarith [q_big n]
  have hb0 := abs_nonneg (b0 e)
  have hb1 := abs_nonneg (b1 e)
  have m1 := mul_le_mul_of_nonneg_left w x0.le
  have m2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k1 hb0) x0.le
  have m3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k2 hb1) x0.le
  nlinarith

lemma ec_term_le (e : Bool) (n : ℕ) :
    |ec e n| ≤ (|b0 e| + |b1 e|) * ((1 / 2 : ℝ) * (1 / 2) ^ n) := by
  have h1 := ec_abs_le e n
  have h2 := ex_geo n
  have h0 : 0 ≤ |b0 e| + |b1 e| := by positivity
  nlinarith

lemma ec_abs_summable (e : Bool) : Summable (fun n => |ec e n|) := by
  have g : Summable (fun n : ℕ => (|b0 e| + |b1 e|) * ((1 / 2 : ℝ) * (1 / 2) ^ n)) :=
    (summable_geometric_two.mul_left (1 / 2)).mul_left _
  exact Summable.of_nonneg_of_le (fun n => abs_nonneg _) (ec_term_le e) g

lemma ec_tsum_le (e : Bool) : ∑' n, |ec e n| ≤ |b0 e| + |b1 e| := by
  have geo : HasSum (fun n : ℕ => (|b0 e| + |b1 e|) * ((1 / 2 : ℝ) * (1 / 2) ^ n))
      (|b0 e| + |b1 e|) := by
    have h := (hasSum_geometric_two.mul_left (1 / 2 : ℝ)).mul_left (|b0 e| + |b1 e|)
    have e1 : (|b0 e| + |b1 e|) * ((1 / 2 : ℝ) * 2) = |b0 e| + |b1 e| := by ring
    rwa [e1] at h
  rw [← geo.tsum_eq]
  exact Summable.tsum_le_tsum (ec_term_le e) (ec_abs_summable e) geo.summable

lemma T_le (e : Bool) (u : ℝ) :
    |∑' n, ec e n / (bm (n+1) ^ 2 + u ^ 2)| ≤ (∑' n, |ec e n|) / (u ^ 2 + 1/4) := by
  have D0 : 0 < u ^ 2 + 1/4 := by positivity
  have hle : ∀ n, |ec e n / (bm (n+1) ^ 2 + u ^ 2)| ≤ |ec e n| / (u ^ 2 + 1/4) := by
    intro n
    have hb := bm_big n
    have q : u ^ 2 + 1/4 ≤ bm (n+1) ^ 2 + u ^ 2 := by nlinarith
    rw [abs_div, abs_of_pos (by nlinarith : (0 : ℝ) < bm (n+1) ^ 2 + u ^ 2)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) D0 q
  have s2 : Summable (fun n => |ec e n| / (u ^ 2 + 1/4)) := (ec_abs_summable e).div_const _
  have s1 : Summable (fun n => |ec e n / (bm (n+1) ^ 2 + u ^ 2)|) :=
    Summable.of_nonneg_of_le (fun n => abs_nonneg _) hle s2
  have t1 : |∑' n, ec e n / (bm (n+1) ^ 2 + u ^ 2)|
      ≤ ∑' n, |ec e n / (bm (n+1) ^ 2 + u ^ 2)| := by
    have s1' : Summable (fun n => ‖ec e n / (bm (n+1) ^ 2 + u ^ 2)‖) := by
      simpa [Real.norm_eq_abs] using s1
    have := norm_tsum_le_tsum_norm s1'
    simpa [Real.norm_eq_abs] using this
  have t2 := Summable.tsum_le_tsum hle s1 s2
  rw [tsum_div_const] at t2
  linarith

/-! ## The pole entry against the pole coefficient -/

/-- The constant of the pole bound `hb_le`. -/
noncomputable def Kp (e : Bool) : ℝ :=
  |gammaBracket 0|
    + (|Ib e (1 / 2) - 2 * b0 e| + |b1 e| * (|S1c| + 2) + |b0 e| / 4 * (|S2c| + 2)
        + ∑' n, |ec e n|) / |b0 e|
    + ∑ n ∈ PrimeNorm.S, W n * (|P e (Real.log n - a)| / |b0 e| + 1 + |b1 e| / (100 * |b0 e|))

lemma hb_split (e : Bool) (j : ℕ) :
    CRALP.NativeFormAttachment.hb046 e j = Gam e j - pMP e j := by
  unfold CRALP.NativeFormAttachment.hb046
  show bMP e j - _ = _
  unfold bMP Gam pMP
  ring

lemma cm_eq (e : Bool) (j : ℕ) :
    cm e j = 2 * v j * b0 e / (Real.sqrt a * (v j ^ 2 + 1/4)) := rfl

lemma cm_abs {e : Bool} {j : ℕ} (hj : 1 ≤ j) :
    |cm e j| = 2 * v j * |b0 e| / (Real.sqrt a * (v j ^ 2 + 1/4)) := by
  have u0 := v_pos hj
  have s0 := sqrt_a_pos
  rw [cm_eq, abs_div, abs_mul, abs_mul, abs_of_pos u0, abs_two,
    abs_of_pos (mul_pos s0 (by positivity : (0 : ℝ) < v j ^ 2 + 1/4))]

lemma Gam_eq {e : Bool} {j : ℕ} (hj : 1 ≤ j) :
    Gam e j = cm e j * (gammaBracket 0 + CRALP.PoleGamma.Lam j * ((v j ^ 2 - 1/4) / (2 * v j ^ 2)))
      - 2 * v j / Real.sqrt a * EsP e j := by
  have u0 := (v_pos hj).ne'
  have s0 := sqrt_a_pos.ne'
  have d0 : v j ^ 2 + 1/4 ≠ 0 := by positivity
  unfold Gam
  rw [cm_eq]
  field_simp
  try ring

lemma EsP_mul_eq (e : Bool) (j : ℕ) :
    (v j ^ 2 + 1/4) * EsP e j
      = (Ib e (1/2) - 2 * b0 e + b1 e * (S1c - (Rs (v j) - 1 / (v j ^ 2 + 1/4)))
          + b0 e / 4 * (S2c - (CRALP.PoleGamma.Lam j / (2 * v j ^ 2) - 2 / (v j ^ 2 + 1/4))))
        - (v j ^ 2 + 1/4) * ∑' n, ec e n / (bm (n+1) ^ 2 + v j ^ 2) := by
  have d0 : v j ^ 2 + 1/4 ≠ 0 := by positivity
  unfold EsP
  rw [mul_sub, mul_div_assoc', mul_div_cancel_left₀ _ d0]

lemma EsP_part {e : Bool} {j : ℕ} (hj : 86 ≤ j) :
    2 * v j / Real.sqrt a * |EsP e j|
      ≤ |cm e j| * ((|Ib e (1 / 2) - 2 * b0 e| + |b1 e| * (|S1c| + 2) + |b0 e| / 4 * (|S2c| + 2)
          + ∑' n, |ec e n|) / |b0 e| + |CRALP.PoleGamma.Lam j| / 8) := by
  have hu := v_ge hj
  set u := v j with hudef
  have u0 : 0 < u := by linarith
  have s0 := sqrt_a_pos
  set D := u ^ 2 + 1/4 with hD
  have D0 : 0 < D := by rw [hD]; positivity
  have D1 : 1 ≤ D := by rw [hD]; nlinarith
  have B0 := b0_abs_pos e
  set L := CRALP.PoleGamma.Lam j with hL
  -- the bracket
  have R0 := Rs_nonneg u0
  have R1 : Rs u ≤ 1 := by
    have h := res_le u u0
    have hpi := Real.pi_lt_d4
    have i1 : 1 / u ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hu
    have : u * Rs u ≤ u * 1 := by nlinarith
    exact le_of_mul_le_mul_left this u0
  have iD : 1 / D ≤ 1 := by rw [div_le_one D0]; exact D1
  have iD0 : 0 < 1 / D := div_pos one_pos D0
  have hr : |Rs u - 1 / D| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have h2D : |2 / D| ≤ 2 := by
    rw [abs_of_pos (div_pos two_pos D0)]
    have : 2 / D = 2 * (1 / D) := by ring
    linarith
  have hLu : |L / (2 * u ^ 2)| ≤ |L| / 2 := by
    rw [abs_div, abs_of_pos (by nlinarith : (0 : ℝ) < 2 * u ^ 2)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by nlinarith)
  have hN : |Ib e (1/2) - 2 * b0 e + b1 e * (S1c - (Rs u - 1 / D))
        + b0 e / 4 * (S2c - (L / (2 * u ^ 2) - 2 / D))|
      ≤ |Ib e (1 / 2) - 2 * b0 e| + |b1 e| * (|S1c| + 2) + |b0 e| / 4 * (|S2c| + 2)
        + |b0 e| / 4 * (|L| / 2) := by
    have a1 : |b1 e * (S1c - (Rs u - 1 / D))| ≤ |b1 e| * (|S1c| + 2) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
      linarith
    have a2 : |b0 e / 4 * (S2c - (L / (2 * u ^ 2) - 2 / D))|
        ≤ |b0 e| / 4 * (|S2c| + 2) + |b0 e| / 4 * (|L| / 2) := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (abs_sub _ _).trans ?_
      have := abs_sub (L / (2 * u ^ 2)) (2 / D)
      linarith
    have a3 := abs_add_le (Ib e (1/2) - 2 * b0 e + b1 e * (S1c - (Rs u - 1 / D)))
      (b0 e / 4 * (S2c - (L / (2 * u ^ 2) - 2 / D)))
    have a4 := abs_add_le (Ib e (1/2) - 2 * b0 e) (b1 e * (S1c - (Rs u - 1 / D)))
    linarith
  have hT := T_le e u
  have hDT : |D * ∑' n, ec e n / (bm (n+1) ^ 2 + u ^ 2)| ≤ ∑' n, |ec e n| := by
    rw [abs_mul, abs_of_pos D0]
    calc D * |∑' n, ec e n / (bm (n+1) ^ 2 + u ^ 2)|
        ≤ D * ((∑' n, |ec e n|) / D) := mul_le_mul_of_nonneg_left hT D0.le
      _ = ∑' n, |ec e n| := by field_simp
  have hE : D * |EsP e j| ≤ |Ib e (1 / 2) - 2 * b0 e| + |b1 e| * (|S1c| + 2)
        + |b0 e| / 4 * (|S2c| + 2) + |b0 e| / 4 * (|L| / 2) + ∑' n, |ec e n| := by
    have h := EsP_mul_eq e j
    rw [← hudef, ← hD, ← hL] at h
    have : D * |EsP e j| = |D * EsP e j| := by rw [abs_mul, abs_of_pos D0]
    rw [this, h]
    refine (abs_sub _ _).trans ?_
    linarith
  -- 2u/s = |cm| D / |b0|
  have hc : 2 * u / Real.sqrt a = |cm e j| * D / |b0 e| := by
    rw [cm_abs (by omega : 1 ≤ j), ← hudef, ← hD]
    have s0' := s0.ne'
    have D0' := D0.ne'
    have B0' := B0.ne'
    field_simp
    try ring
  rw [hc]
  have key : |cm e j| * D / |b0 e| * |EsP e j| = |cm e j| * ((D * |EsP e j|) / |b0 e|) := by
    ring
  rw [key]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [div_le_iff₀ B0]
  have : (|Ib e (1 / 2) - 2 * b0 e| + |b1 e| * (|S1c| + 2) + |b0 e| / 4 * (|S2c| + 2)
          + ∑' n, |ec e n|) / |b0 e| * |b0 e|
        = |Ib e (1 / 2) - 2 * b0 e| + |b1 e| * (|S1c| + 2) + |b0 e| / 4 * (|S2c| + 2)
          + ∑' n, |ec e n| := div_mul_cancel₀ _ B0.ne'
  rw [add_mul, this]
  nlinarith [abs_nonneg L]

lemma pMP_part {e : Bool} {j : ℕ} (hj : 86 ≤ j) :
    |pMP e j| ≤ |cm e j|
      * ∑ n ∈ PrimeNorm.S, W n * (|P e (Real.log n - a)| / |b0 e| + 1 + |b1 e| / (100 * |b0 e|)) := by
  have hu := v_ge hj
  set u := v j with hudef
  have u0 : 0 < u := by linarith
  have s0 := sqrt_a_pos
  have D0 : 0 < u ^ 2 + 1/4 := by positivity
  have B0 := b0_abs_pos e
  unfold pMP
  rw [← hudef, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  have Wn := W_nonneg n
  rw [abs_mul, abs_of_nonneg Wn]
  suffices hf : |2 * (u * (P e (Real.log n - a) + P e (-a) * Real.cos (u * Real.log n))
        - P' e (-a) * Real.sin (u * Real.log n)) / (Real.sqrt a * (u ^ 2 + 1/4))|
      ≤ |cm e j| * (|P e (Real.log n - a)| / |b0 e| + 1 + |b1 e| / (100 * |b0 e|)) by
    have := mul_le_mul_of_nonneg_left hf Wn
    linarith
  rw [cm_abs (by omega : 1 ≤ j), ← hudef, abs_div, abs_of_pos (mul_pos s0 D0)]
  have num : |2 * (u * (P e (Real.log n - a) + P e (-a) * Real.cos (u * Real.log n))
        - P' e (-a) * Real.sin (u * Real.log n))|
      ≤ 2 * (u * (|P e (Real.log n - a)| + |b0 e|) + |b1 e|) := by
    have c1 := Real.abs_cos_le_one (u * Real.log n)
    have c2 := Real.abs_sin_le_one (u * Real.log n)
    have t1 : |P e (-a) * Real.cos (u * Real.log n)| ≤ |b0 e| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) c1
    have t2 : |P' e (-a) * Real.sin (u * Real.log n)| ≤ |b1 e| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) c2
    have t3 := abs_add_le (P e (Real.log n - a)) (P e (-a) * Real.cos (u * Real.log n))
    have t4 : |u * (P e (Real.log n - a) + P e (-a) * Real.cos (u * Real.log n))|
        ≤ u * (|P e (Real.log n - a)| + |b0 e|) := by
      rw [abs_mul, abs_of_pos u0]
      exact mul_le_mul_of_nonneg_left (by linarith) u0.le
    rw [abs_mul, abs_two]
    have t5 := abs_sub (u * (P e (Real.log n - a) + P e (-a) * Real.cos (u * Real.log n)))
      (P' e (-a) * Real.sin (u * Real.log n))
    linarith
  have hb1 := abs_nonneg (b1 e)
  have hP := abs_nonneg (P e (Real.log n - a))
  have sD : 0 < Real.sqrt a * (u ^ 2 + 1/4) := mul_pos s0 D0
  have s0' := s0.ne'
  have D0' := D0.ne'
  have B0' := B0.ne'
  rw [div_le_iff₀ sD]
  have e1 : 2 * u * |b0 e| / (Real.sqrt a * (u ^ 2 + 1/4))
        * (|P e (Real.log n - a)| / |b0 e| + 1 + |b1 e| / (100 * |b0 e|))
        * (Real.sqrt a * (u ^ 2 + 1/4))
      = 2 * (u * (|P e (Real.log n - a)| + |b0 e|) + u / 100 * |b1 e|) := by
    field_simp
    try ring
  rw [e1]
  have : |b1 e| ≤ u / 100 * |b1 e| := by
    have : (1 : ℝ) ≤ u / 100 := by rw [le_div_iff₀ (by norm_num)]; linarith
    nlinarith
  linarith

/-- The pole entry of 046 against the pole coefficient, with the constant `Kp`. -/
theorem hb_le_Kp (e : Bool) (j : ℕ) (hj : 86 ≤ j) :
    |CRALP.NativeFormAttachment.hb046 e j|
      ≤ |cm e j| * (Kp e + 5 / 8 * |CRALP.PoleGamma.Lam j|) := by
  have hu := v_ge hj
  have u0 : 0 < v j := by linarith
  rw [hb_split, Gam_eq (by omega : 1 ≤ j)]
  have hE := EsP_part (e := e) hj
  have hP := pMP_part (e := e) hj
  have hl : |(v j ^ 2 - 1/4) / (2 * v j ^ 2)| ≤ 1 / 2 := by
    rw [abs_of_nonneg (by apply div_nonneg <;> nlinarith), div_le_iff₀ (by nlinarith)]
    nlinarith
  have hG : |cm e j * (gammaBracket 0 + CRALP.PoleGamma.Lam j * ((v j ^ 2 - 1/4) / (2 * v j ^ 2)))|
      ≤ |cm e j| * (|gammaBracket 0| + |CRALP.PoleGamma.Lam j| / 2) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left hl (abs_nonneg (CRALP.PoleGamma.Lam j))
    linarith
  have hs : |2 * v j / Real.sqrt a * EsP e j| = 2 * v j / Real.sqrt a * |EsP e j| := by
    rw [abs_mul, abs_of_pos (div_pos (by linarith) sqrt_a_pos)]
  have t1 := abs_sub (cm e j * (gammaBracket 0
      + CRALP.PoleGamma.Lam j * ((v j ^ 2 - 1/4) / (2 * v j ^ 2)))) (2 * v j / Real.sqrt a * EsP e j)
  have t2 := abs_sub (cm e j * (gammaBracket 0
      + CRALP.PoleGamma.Lam j * ((v j ^ 2 - 1/4) / (2 * v j ^ 2)))
      - 2 * v j / Real.sqrt a * EsP e j) (pMP e j)
  have expand : |cm e j| * (Kp e + 5 / 8 * |CRALP.PoleGamma.Lam j|)
      = |cm e j| * (|gammaBracket 0| + |CRALP.PoleGamma.Lam j| / 2)
        + |cm e j| * ((|Ib e (1 / 2) - 2 * b0 e| + |b1 e| * (|S1c| + 2) + |b0 e| / 4 * (|S2c| + 2)
            + ∑' n, |ec e n|) / |b0 e| + |CRALP.PoleGamma.Lam j| / 8)
        + |cm e j| * ∑ n ∈ PrimeNorm.S,
            W n * (|P e (Real.log n - a)| / |b0 e| + 1 + |b1 e| / (100 * |b0 e|)) := by
    unfold Kp
    ring
  rw [expand]
  linarith

/-! ## The numerical constant -/

lemma Kp_le (e : Bool) : Kp e ≤ 50 := by
  have B0 := b0_abs_ge e
  have Bp := b0_abs_pos e
  have b1l := b1_abs_le e
  have b1n := abs_nonneg (b1 e)
  have g0 := g0_le
  have Ibl := Ib_abs_le e
  have S1 := S1c_abs_le
  have S2 := S2c_abs_le
  have Ec := ec_tsum_le e
  have Ec0 : 0 ≤ ∑' n, |ec e n| := tsum_nonneg fun n => abs_nonneg _
  -- the bracket, divided by |b0|
  have br : (|Ib e (1 / 2) - 2 * b0 e| + |b1 e| * (|S1c| + 2) + |b0 e| / 4 * (|S2c| + 2)
        + ∑' n, |ec e n|) / |b0 e| ≤ 167 / 10 := by
    rw [div_le_iff₀ Bp]
    have i1 : |Ib e (1 / 2) - 2 * b0 e| ≤ 31 / 10 + 2 * |b0 e| := by
      have := abs_sub (Ib e (1 / 2)) (2 * b0 e)
      rw [abs_mul, abs_two] at this
      linarith
    have i2 : |b1 e| * (|S1c| + 2) ≤ 231 / 100 := by
      have := mul_le_mul_of_nonneg_right b1l (by positivity : (0 : ℝ) ≤ |S1c| + 2)
      linarith
    have i3 : |b0 e| / 4 * (|S2c| + 2) ≤ |b0 e| * (3 / 4) := by
      have := mul_le_mul_of_nonneg_left (by linarith : |S2c| + 2 ≤ 3) (by positivity : (0 : ℝ) ≤ |b0 e| / 4)
      linarith
    nlinarith
  -- the prime part
  have pr : ∑ n ∈ PrimeNorm.S, W n * (|P e (Real.log n - a)| / |b0 e| + 1 + |b1 e| / (100 * |b0 e|))
      ≤ ∑ n ∈ PrimeNorm.S, W n * (2718282 / 500000 + 1 + 1 / 50) := by
    refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_ (W_nonneg n)
    have hP := Pn_abs_le e hn
    have q1 : |P e (Real.log n - a)| / |b0 e| ≤ 2718282 / 500000 := by
      rw [div_le_iff₀ Bp]
      nlinarith [abs_nonneg (P e (Real.log n - a))]
    have q2 : |b1 e| / (100 * |b0 e|) ≤ 1 / 50 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  have ws := W_sum_le
  have pr2 : ∑ n ∈ PrimeNorm.S, W n * (2718282 / 500000 + 1 + 1 / 50 : ℝ) ≤ 4 * (2718282 / 500000 + 1 + 1 / 50) := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right ws (by norm_num)
  unfold Kp
  linarith

/-- **049's pole bound** `|hb046 e j| ≤ (2 log j + 60) |cm e j|`, for every mode from 86 on. -/
theorem hb_le (e : Bool) (j : ℕ) (hj : 86 ≤ j) :
    |CRALP.NativeFormAttachment.hb046 e j| ≤ (2 * Real.log j + 60) * |cm e j| := by
  have h := hb_le_Kp e j hj
  have K := Kp_le e
  have hu := v_ge hj
  have u0 : 0 < v j := by linarith
  -- |Lam j| ≤ log j + 4 / v j + 7
  have gl := gamma_log (v j) (by linarith)
  have g0 := g0_le
  have hjr : (86 : ℝ) ≤ j := by exact_mod_cast hj
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have q : v j / (2 * π) = (j : ℝ) / (22 / 5) := by
    unfold v a
    field_simp
    try ring
  have lq : Real.log (v j / (2 * π)) = Real.log j - Real.log (22 / 5) := by
    rw [q, Real.log_div (ne_of_gt (by linarith : (0 : ℝ) < (j : ℝ))) (by norm_num)]
  have l45 : 0 ≤ Real.log (22 / 5 : ℝ) := Real.log_nonneg (by norm_num)
  have lq0 : 0 ≤ Real.log (v j / (2 * π)) := by
    rw [q]
    exact Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have i4 : 4 / v j ≤ 1 / 25 := by
    rw [div_le_iff₀ u0]
    linarith
  have hL : |CRALP.PoleGamma.Lam j| ≤ Real.log j + 8 := by
    unfold CRALP.PoleGamma.Lam
    have a1 := abs_sub (gammaBracket (v j)) (gammaBracket 0)
    have a2 : |gammaBracket (v j)| ≤ Real.log (v j / (2 * π)) + 4 / v j := by
      have := abs_sub_abs_le_abs_sub (gammaBracket (v j)) (Real.log (v j / (2 * π)))
      rw [abs_of_nonneg lq0] at this
      linarith
    linarith
  have lj : 0 ≤ Real.log j := Real.log_nonneg (by linarith)
  have c0 := abs_nonneg (cm e j)
  have : Kp e + 5 / 8 * |CRALP.PoleGamma.Lam j| ≤ 2 * Real.log j + 60 := by linarith
  calc |CRALP.NativeFormAttachment.hb046 e j|
      ≤ |cm e j| * (Kp e + 5 / 8 * |CRALP.PoleGamma.Lam j|) := h
    _ ≤ |cm e j| * (2 * Real.log j + 60) := mul_le_mul_of_nonneg_left this c0
    _ = (2 * Real.log j + 60) * |cm e j| := by ring

#print axioms abs_AI_lt_six
#print axioms abs_AI_le
#print axioms hb_le
#print axioms hb_le_Kp
#print axioms Kp_le

end CRALP.TailLemmas
