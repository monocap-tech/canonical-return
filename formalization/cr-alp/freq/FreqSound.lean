import FreqCore
import PilotSound
import DigammaBound
import ElementarySeries
import TrigSeries

/-! Soundness of the integer ranges of `FreqCore`: for every frequency `j ≥ 1` whose internal checks
pass, the three ranges contain `v j`, `AI e j` and `th j`. This discharges `Pilot.Boxes`. -/

namespace CRALP.Freq

open Finset Set CRALP.Pilot CRALP.Assembly CRALP.GammaSine CRALP.GammaEntries CRALP.Coefficients
  CRALP.Entries CRALP.Digamma
open scoped Real BigOperators

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-! ## Range arithmetic -/

lemma gS_cast : (gS:ℝ) = (10:ℝ)^80 := by
  unfold gS
  norm_num

lemma encl_iff (b : Box) (x : ℝ) : Encl b x ↔ (b.lo:ℝ) ≤ x * gS ∧ x * gS ≤ (b.hi:ℝ) := by
  unfold Encl CRALP.DirectedInterval.Contains
  rw [div_le_iff₀ gS_posR, le_div_iff₀ gS_posR]

lemma force_eq {α : Type} (a : ℤ) (k : ℤ → α) : force a k = k a := by
  unfold force
  split <;> rfl

lemma forceB_eq {α : Type} (b : Box) (k : Box → α) : forceB b k = k b := by
  unfold forceB
  rw [force_eq, force_eq]

lemma encl_add {b c : Box} {x y : ℝ} (hx : Encl b x) (hy : Encl c y) :
    Encl (gadd b c) (x + y) := by
  rw [encl_iff] at hx hy ⊢
  unfold gadd
  dsimp only
  push_cast
  constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]

lemma encl_zero : Encl ⟨0, 0⟩ 0 := by
  rw [encl_iff]
  simp

lemma encl_divN {b : Box} {x : ℝ} {d : ℤ} (hd : 0 < d) (h : Encl b x) :
    Encl (divN b d) (x / d) := by
  rw [encl_iff] at h ⊢
  unfold divN
  dsimp only
  have dR : (0:ℝ) < d := by exact_mod_cast hd
  have e : x / (d:ℝ) * gS = x * gS / d := by ring
  rw [e, le_div_iff₀ dR, div_le_iff₀ dR]
  have a1 : (fl b.lo d : ℝ) * d ≤ b.lo := by exact_mod_cast flLe b.lo hd
  have a2 : (b.hi : ℝ) ≤ (ce b.hi d : ℝ) * d := by exact_mod_cast leCe b.hi hd
  exact ⟨a1.trans h.1, h.2.trans a2⟩

lemma encl_ofQ (p : ℤ) {q : ℤ} (hq : 0 < q) : Encl (ofQ p q) ((p:ℝ)/q) := by
  rw [encl_iff]
  unfold ofQ
  dsimp only
  have qR : (0:ℝ) < q := by exact_mod_cast hq
  have e : (p:ℝ) / q * gS = ((p * gS : ℤ) : ℝ) / q := by
    push_cast
    ring
  rw [e, le_div_iff₀ qR, div_le_iff₀ qR]
  exact ⟨by exact_mod_cast flLe (p * gS) hq, by exact_mod_cast leCe (p * gS) hq⟩

lemma encl_widen {b : Box} {x y : ℝ} {e : ℤ} (h : Encl b y) (hxy : |x - y| ≤ (e:ℝ)/gS) :
    Encl (widen b e) x := by
  rw [encl_iff] at h ⊢
  unfold widen
  dsimp only
  have h' := abs_le.1 hxy
  have a1 : -(e:ℝ) ≤ (x - y) * gS := by
    have := mul_le_mul_of_nonneg_right h'.1 gS_posR.le
    rwa [neg_mul, div_mul_cancel₀ _ gS_posR.ne'] at this
  have a2 : (x - y) * gS ≤ (e:ℝ) := by
    have := mul_le_mul_of_nonneg_right h'.2 gS_posR.le
    rwa [div_mul_cancel₀ _ gS_posR.ne'] at this
  push_cast
  constructor <;> nlinarith [h.1, h.2]

lemma encl_scale {b : Box} {x : ℝ} {k : ℤ} (hk : 0 ≤ k) (h : Encl b x) :
    Encl (scale k b) ((k:ℝ) * x) := by
  rw [encl_iff] at h ⊢
  unfold scale
  dsimp only
  have kR : (0:ℝ) ≤ k := by exact_mod_cast hk
  push_cast
  rw [mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left h.1 kR, mul_le_mul_of_nonneg_left h.2 kR⟩

lemma encl_within {a l : Box} {x : ℝ} (hw : within a l = true) (h : Encl a x) : Encl l x := by
  unfold within at hw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  rw [encl_iff] at h ⊢
  have a1 : (l.lo:ℝ) ≤ a.lo := by exact_mod_cast hw.1
  have a2 : (a.hi:ℝ) ≤ l.hi := by exact_mod_cast hw.2
  exact ⟨a1.trans h.1, h.2.trans a2⟩

lemma pos_hi {b : Box} {x : ℝ} (h : Encl b x) (h0 : 0 < b.lo) : 0 < b.hi := by
  rw [encl_iff] at h
  have a0 : (0:ℝ) < b.lo := by exact_mod_cast h0
  have : (0:ℝ) < b.hi := lt_of_lt_of_le a0 (h.1.trans h.2)
  exact_mod_cast this

lemma encl_divP {b c : Box} {x y : ℝ} (hx : Encl b x) (hy : Encl c y) (h0 : 0 < c.lo) :
    Encl (gdiv b c) (x / y) := encl_div hx hy h0 (pos_hi hy h0)

lemma lo_le_hi {b : Box} {x : ℝ} (h : Encl b x) : b.lo ≤ b.hi := by
  rw [encl_iff] at h
  exact_mod_cast h.1.trans h.2

lemma sq_lo_nonneg {y : Box} (h0 : 0 ≤ y.lo) (h1 : y.lo ≤ y.hi) : 0 ≤ (gmul y y).lo := by
  have h2 : 0 ≤ y.hi := h0.trans h1
  rw [gmul_eq]
  unfold fl lo4
  dsimp only
  refine Int.ediv_nonneg ?_ gS_pos.le
  exact le_min (le_min (mul_nonneg h0 h0) (mul_nonneg h0 h2))
    (le_min (mul_nonneg h2 h0) (mul_nonneg h2 h2))

/-! ## The term recursion -/

lemma ser_sound {x : Box} {X : ℝ} {st ot : ℕ → ℤ} {T : ℕ → ℝ} (hx : Encl x X)
    (hst : ∀ i, 0 < st i) (hot : ∀ i, 0 < ot i) (hT : ∀ i, T (i+1) = T i * X / st i) :
    ∀ (n k : ℕ) (t acc : Box) (A : ℝ), Encl t (T k) → Encl acc A →
      Encl (ser x st ot n k t acc) (A + ∑ i ∈ range n, T (k+i) / ot (k+i)) := by
  intro n
  induction n with
  | zero =>
    intro k t acc A _ ha
    simpa [ser] using ha
  | succ n ih =>
    intro k t acc A ht ha
    simp only [ser, forceB_eq]
    have ha' : Encl (gadd acc (divN t (ot k))) (A + T k / ot k) :=
      encl_add ha (encl_divN (hot k) ht)
    have ht' : Encl (divN (gmul t x) (st k)) (T (k+1)) := by
      rw [hT k]
      exact encl_divN (hst k) (encl_mul ht hx)
    have h := ih (k+1) _ _ _ ht' ha'
    have e : A + ∑ i ∈ range (n+1), T (k+i) / ot (k+i)
        = (A + T k / ot k) + ∑ i ∈ range n, T (k+1+i) / ot (k+1+i) := by
      have e' : ∑ i ∈ range n, T (k+(i+1)) / (ot (k+(i+1)) : ℝ)
          = ∑ i ∈ range n, T (k+1+i) / (ot (k+1+i) : ℝ) :=
        sum_congr rfl (fun i _ => by rw [show k+(i+1) = k+1+i by omega])
      rw [sum_range_succ', e', Nat.add_zero]
      ring
    rw [e]
    exact h

/-! ## Arctangent -/

lemma atan_rem (x : ℝ) (hx : |x| ≤ 1/5) :
    |Real.arctan x - CRALP.ElementarySeries.atanPoly 55 x| ≤ (1000:ℤ)/(gS:ℝ) := by
  let F := fun y : ℝ => Real.arctan y - CRALP.ElementarySeries.atanPoly 55 y
  let F' := fun y : ℝ => (-1 : ℝ)^55*y^(2*55)/(1+y^2)
  have A : ∀ y ∈ Icc (-|x|) |x|, HasDerivAt F (F' y) y := by
    intro y _
    exact CRALP.ElementarySeries.atanErrorDerivative 55 y
  have B : ∀ y ∈ Icc (-|x|) |x|, ‖F' y‖ ≤ |x|^110 := by
    intro y hy
    have hpow := pow_le_pow_left₀ (abs_nonneg y) (abs_le.2 hy) 110
    have hd : (1:ℝ) ≤ 1+y^2 := by linarith [sq_nonneg y]
    rw [Real.norm_eq_abs]
    dsimp [F']
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_pow, abs_of_pos (show 0 < 1+y^2 by positivity)]
    apply (div_le_iff₀ (by positivity : 0 < 1+y^2)).2
    exact hpow.trans (le_mul_of_one_le_right (by positivity) hd)
  have C := (convex_Icc (-|x|) |x|).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy => (A y hy).hasDerivWithinAt) B
      (show 0 ∈ Icc (-|x|) |x| by simp)
      (show x ∈ Icc (-|x|) |x| by simp [le_abs_self, neg_le, neg_le_abs x])
  have h0 : F 0 = 0 := by simp [F, CRALP.ElementarySeries.atanPoly]
  have hC : |F x| ≤ |x|^111 := by
    rw [pow_succ]
    simpa only [h0, sub_zero, Real.norm_eq_abs] using C
  refine (hC.trans (pow_le_pow_left₀ (abs_nonneg _) hx 111)).trans ?_
  rw [gS_cast]
  norm_num

lemma atanS_sound {x : Box} {X : ℝ} (hx : Encl x X) (hX : |X| ≤ 1/5) :
    Encl (atanS x) (Real.arctan X) := by
  unfold atanS
  refine encl_widen ?_ (atan_rem X hX)
  have h := ser_sound (x := gneg (gmul x x)) (X := -(X*X)) (st := fun _ => 1)
    (ot := fun k => 2*(k:ℤ)+1) (T := fun k => (-1:ℝ)^k * X^(2*k+1))
    (encl_neg (encl_mul hx hx)) (fun _ => by norm_num) (fun i => by positivity)
    (fun i => by
      simp only [Int.cast_one, div_one]
      rw [show 2*(i+1)+1 = 2*i+1+2 by omega, pow_add (X), pow_succ (-1:ℝ)]
      ring)
    55 0 x ⟨0, 0⟩ 0 (by simpa using hx) encl_zero
  have e : CRALP.ElementarySeries.atanPoly 55 X
      = 0 + ∑ i ∈ range 55, (-1:ℝ)^(0+i) * X^(2*(0+i)+1) / ((2*((0+i : ℕ):ℤ)+1 : ℤ) : ℝ) := by
    unfold CRALP.ElementarySeries.atanPoly
    rw [zero_add]
    refine sum_congr rfl (fun i _ => ?_)
    rw [zero_add]
    push_cast
    ring
  rw [e]
  exact h

/-! ## Sine -/

lemma taylorN (M : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ ((M+1 : ℕ)) f)
    (hb : ∀ y : ℝ, |iteratedDeriv (M+1) f y| ≤ 1) (x : ℝ) (hx : x ≠ 0) :
    |f x - CRALP.TrigSeries.derivPoly f (M+1) x| ≤ |x|^(M+1) / (Nat.factorial (M+1) : ℝ) := by
  have hne : (0:ℝ) ≠ x := Ne.symm hx
  have hf' : ContDiffOn ℝ ((M : ℕ)+1) f (uIcc 0 x) := by exact_mod_cast hf.contDiffOn
  obtain ⟨y,hy,hr⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := M) hne hf'
  have hpoly : taylorWithinEval f M (uIcc 0 x) 0 x = CRALP.TrigSeries.derivPoly f (M+1) x := by
    rw [taylor_within_apply]
    unfold CRALP.TrigSeries.derivPoly
    apply sum_congr rfl
    intro k hk
    have he : iteratedDerivWithin k f (uIcc 0 x) 0 = iteratedDeriv k f 0 :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
        (hf.of_le (by exact_mod_cast (show k ≤ M+1 by
          have hh := mem_range.mp hk
          omega))).contDiffAt (by simp)
    rw [he]
    simp only [sub_zero,smul_eq_mul]
    ring
  rw [hpoly] at hr
  rw [hr,sub_zero,abs_div,abs_mul,abs_pow,
    abs_of_nonneg (by positivity : 0 ≤ (Nat.factorial (M+1) : ℝ))]
  exact div_le_div_of_nonneg_right
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hb y) (by positivity : 0 ≤ |x|^(M+1)))
    (by positivity)

lemma sin_guard : (4:ℝ)^90 / (Nat.factorial 90 : ℝ) ≤ 1 / (10:ℝ)^80 := by
  have key : 4^90 * 10^80 ≤ Nat.factorial 90 := by decide +kernel
  have h : (4:ℝ)^90 * (10:ℝ)^80 ≤ (Nat.factorial 90 : ℝ) := by exact_mod_cast key
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact h

lemma sin_rem (x : ℝ) (hx : |x| ≤ 4) :
    |Real.sin x - CRALP.TrigSeries.sinPoly 45 x| ≤ (1:ℤ)/(gS:ℝ) := by
  rw [gS_cast, Int.cast_one]
  by_cases hz : x = 0
  · subst x
    have e : CRALP.TrigSeries.sinPoly 45 0 = 0 := by
      unfold CRALP.TrigSeries.sinPoly
      refine sum_eq_zero (fun k _ => ?_)
      rw [zero_pow (by omega : 2*k+1 ≠ 0), mul_zero, zero_div]
    rw [e, Real.sin_zero, sub_zero, abs_zero]
    positivity
  · have h := taylorN 89 Real.sin Real.contDiff_sin (Real.abs_iteratedDeriv_sin_le_one 90) x hz
    have e : CRALP.TrigSeries.derivPoly Real.sin (89+1) x = CRALP.TrigSeries.sinPoly 45 x := by
      rw [show (89+1 : ℕ) = 2*45 by norm_num]
      exact CRALP.TrigSeries.sinPoly_eq 45 x
    rw [e, show (89+1 : ℕ) = 90 by norm_num] at h
    exact (h.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 90)
      (by positivity))).trans sin_guard

lemma sinS_sound {r : Box} {R : ℝ} (hr : Encl r R) (hR : |R| ≤ 4) :
    Encl (sinS r) (Real.sin R) := by
  unfold sinS
  refine encl_widen ?_ (sin_rem R hR)
  have h := ser_sound (x := gneg (gmul r r)) (X := -(R*R))
    (st := fun k => (2*(k:ℤ)+2)*(2*(k:ℤ)+3)) (ot := fun _ => 1)
    (T := fun k => (-1:ℝ)^k * R^(2*k+1) / (Nat.factorial (2*k+1) : ℝ))
    (encl_neg (encl_mul hr hr)) (fun i => by positivity) (fun _ => by norm_num)
    (fun i => by
      have f : (Nat.factorial (2*(i+1)+1) : ℝ)
          = (2*(i:ℝ)+3) * ((2*(i:ℝ)+2) * (Nat.factorial (2*i+1) : ℝ)) := by
        rw [show 2*(i+1)+1 = (2*i+1)+1+1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        ring
      have h0 : (Nat.factorial (2*i+1) : ℝ) ≠ 0 := by positivity
      have h2 : (2*(i:ℝ)+2) ≠ 0 := by positivity
      have h3 : (2*(i:ℝ)+3) ≠ 0 := by positivity
      rw [f, show 2*(i+1)+1 = 2*i+1+2 by omega, pow_add R, pow_succ (-1:ℝ)]
      push_cast
      field_simp)
    45 0 r ⟨0, 0⟩ 0 (by simpa using hr) encl_zero
  have e : CRALP.TrigSeries.sinPoly 45 R
      = 0 + ∑ i ∈ range 45, (-1:ℝ)^(0+i) * R^(2*(0+i)+1) / (Nat.factorial (2*(0+i)+1) : ℝ)
          / ((1:ℤ):ℝ) := by
    unfold CRALP.TrigSeries.sinPoly
    rw [zero_add]
    refine sum_congr rfl (fun i _ => ?_)
    rw [zero_add, Int.cast_one, div_one]
  rw [e]
  exact h

/-! ## Logarithm and exponential -/

lemma logS_sound (q : ℤ) (hq : 3 ≤ q) :
    Encl (logS q) (Real.log ((1+(1:ℝ)/q)/(1-(1:ℝ)/q))) := by
  have q0 : (0:ℤ) < q := by omega
  have qR : (3:ℝ) ≤ q := by exact_mod_cast hq
  set u : ℝ := (1:ℝ)/q with hu
  have u0 : 0 ≤ u := by rw [hu]; positivity
  have u3 : u ≤ 1/3 := by
    rw [hu]
    exact one_div_le_one_div_of_le (by norm_num) qR
  have au : |u| = u := abs_of_nonneg u0
  have hu1 : |u| < 1 := by rw [au]; linarith
  have encu : Encl (ofQ 1 q) u := by simpa [hu] using encl_ofQ 1 q0
  have h := ser_sound (x := gmul (ofQ 1 q) (ofQ 1 q)) (X := u*u) (st := fun _ => 1)
    (ot := fun k => 2*(k:ℤ)+1) (T := fun k => u^(2*k+1))
    (encl_mul encu encu) (fun _ => by norm_num) (fun i => by positivity)
    (fun i => by
      simp only [Int.cast_one, div_one]
      rw [show 2*(i+1)+1 = 2*i+1+2 by omega, pow_add]
      ring)
    90 0 (ofQ 1 q) ⟨0, 0⟩ 0 (by simpa using encu) encl_zero
  have h2 := encl_scale (k := 2) (by norm_num) h
  unfold logS
  refine encl_widen h2 ?_
  have e : (0 + ∑ i ∈ range 90, u^(2*(0+i)+1) / ((2*((0+i : ℕ):ℤ)+1 : ℤ) : ℝ))
      = ∑ i ∈ range 90, u^(2*i+1) / (2*(i:ℝ)+1) := by
    rw [zero_add]
    refine sum_congr rfl (fun i _ => ?_)
    rw [zero_add]
    push_cast
    ring
  rw [e]
  have b := Real.sum_range_sub_log_div_le hu1 90
  have hden (i : ℕ) : ((2*i+1 : ℕ) : ℝ) = 2*(i : ℝ)+1 := by push_cast; ring
  have b' : |1/2 * Real.log ((1+u)/(1-u)) - ∑ i ∈ range 90, u^(2*i+1) / (2*(i:ℝ)+1)|
      ≤ |u|^181 / (1-u^2) := by
    rw [show (2*90+1 : ℕ) = 181 by norm_num] at b
    simpa only [hden] using b
  have d : (1/2:ℝ) ≤ 1 - u^2 := by nlinarith
  have num : |u|^181 / (1-u^2) ≤ 1/(10:ℝ)^80 := by
    have p : |u|^181 ≤ (1/3:ℝ)^181 := by
      rw [au]
      exact pow_le_pow_left₀ u0 u3 181
    calc |u|^181 / (1-u^2) ≤ (1/3:ℝ)^181 / (1/2) := by
          exact div_le_div₀ (by positivity) p (by norm_num) d
      _ ≤ 1/(10:ℝ)^80 := by norm_num
  have eq2 : Real.log ((1+u)/(1-u)) - ((2:ℤ):ℝ) * ∑ i ∈ range 90, u^(2*i+1) / (2*(i:ℝ)+1)
      = 2 * (1/2 * Real.log ((1+u)/(1-u)) - ∑ i ∈ range 90, u^(2*i+1) / (2*(i:ℝ)+1)) := by
    push_cast
    ring
  rw [eq2, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), gS_cast]
  calc 2 * _ ≤ 2 * (1/(10:ℝ)^80) := mul_le_mul_of_nonneg_left (b'.trans num) (by norm_num)
    _ = ((2:ℤ):ℝ)/(10:ℝ)^80 := by push_cast; ring

lemma expS_sound {y : Box} {Y : ℝ} (hy : Encl y Y) (hY : |Y| ≤ 11/10) :
    Encl (expS y) (Real.exp Y) := by
  have h := ser_sound (x := y) (X := Y) (st := fun k => (k:ℤ)+1) (ot := fun _ => 1)
    (T := fun k => Y^k / (Nat.factorial k : ℝ)) hy (fun i => by positivity) (fun _ => by norm_num)
    (fun i => by
      have h0 : (Nat.factorial i : ℝ) ≠ 0 := by positivity
      have h1 : (i:ℝ)+1 ≠ 0 := by positivity
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      field_simp)
    64 0 (ofQ 1 1) ⟨0, 0⟩ 0
    (by simpa using encl_ofQ 1 (q := 1) (by norm_num)) encl_zero
  unfold expS
  refine encl_widen h ?_
  have e : (0 + ∑ i ∈ range 64, Y^(0+i) / (Nat.factorial (0+i) : ℝ) / ((1:ℤ):ℝ))
      = ∑ i ∈ range 64, Y^i / (Nat.factorial i : ℝ) := by
    rw [zero_add]
    refine sum_congr rfl (fun i _ => ?_)
    rw [zero_add, Int.cast_one, div_one]
  rw [e]
  have hc : ‖(Y : ℂ)‖ / ((64 : ℕ).succ : ℝ) ≤ 1/2 := by
    rw [Complex.norm_real]
    change |Y| / 65 ≤ 1/2
    linarith
  have b := Complex.exp_bound' (n := 64) hc
  have hr : |Real.exp Y - ∑ i ∈ range 64, Y^i / (Nat.factorial i : ℝ)|
      ≤ |Y|^64/(Nat.factorial 64 : ℝ)*2 := by exact_mod_cast b
  refine hr.trans ?_
  have key : 2 * 11^64 * 10^80 ≤ Nat.factorial 64 * 10^64 := by decide +kernel
  have k' : (2:ℝ) * 11^64 * 10^80 ≤ (Nat.factorial 64 : ℝ) * 10^64 := by exact_mod_cast key
  have p : |Y|^64 ≤ (11/10:ℝ)^64 := pow_le_pow_left₀ (abs_nonneg _) hY 64
  have n : (11/10:ℝ)^64 / (Nat.factorial 64 : ℝ) * 2 ≤ 1/(10:ℝ)^80 := by
    rw [div_pow, div_div, div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc (11:ℝ)^64 * 2 * 10^80 = 2 * 11^64 * 10^80 := by ring
      _ ≤ (Nat.factorial 64 : ℝ) * 10^64 := k'
      _ = 10^64 * (Nat.factorial 64 : ℝ) := by ring
  rw [gS_cast, Int.cast_one]
  exact le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right p (by positivity)) (by norm_num)) n

/-! ## Constants -/

lemma encl_atanQ (q : ℤ) (hq : 5 ≤ q) : Encl (atanS (ofQ 1 q)) (Real.arctan ((1:ℝ)/q)) := by
  have q0 : (0:ℤ) < q := by omega
  have qR : (5:ℝ) ≤ q := by exact_mod_cast hq
  refine atanS_sound (by simpa using encl_ofQ 1 q0) ?_
  rw [abs_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le (by norm_num) qR

lemma encl_pi : Encl piL Real.pi := by
  refine encl_within pi_chk ?_
  unfold piC
  rw [CRALP.ElementarySeries.machin]
  have a := encl_scale (k := 16) (by norm_num) (encl_atanQ 5 (by norm_num))
  have b := encl_scale (k := 4) (by norm_num) (encl_atanQ 239 (by norm_num))
  simpa using encl_sub a b

lemma encl_lg2 : Encl lg2 (Real.log 2) := by
  have h := logS_sound 3 (by norm_num)
  have e : (1+(1:ℝ)/((3:ℤ):ℝ))/(1-(1:ℝ)/((3:ℤ):ℝ)) = 2 := by norm_num
  rwa [e] at h

lemma encl_logQ (q : ℤ) (hq : 3 ≤ q) (r : ℝ)
    (e : (1+(1:ℝ)/(q:ℝ))/(1-(1:ℝ)/(q:ℝ)) = r) : Encl (logS q) (Real.log r) := by
  rw [← e]
  exact logS_sound q hq

lemma log_pow2 (b : ℝ) : Real.log (b^2) = 2 * Real.log b := by
  rw [Real.log_pow]
  norm_num

lemma encl_lg3 : Encl lg3 (Real.log 3) := by
  have h := encl_add encl_lg2 (encl_logQ 5 (by norm_num) (3/2) (by norm_num))
  have e : Real.log 2 + Real.log (3/2) = Real.log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rwa [e] at h

lemma encl_lg4 : Encl (scale 2 lg2) (Real.log 4) := by
  have h := encl_scale (k := 2) (by norm_num) encl_lg2
  have e : ((2:ℤ):ℝ) * Real.log 2 = Real.log 4 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow2]
    norm_num
  rwa [e] at h

lemma encl_lg5 : Encl lg5 (Real.log 5) := by
  have h := encl_add encl_lg4 (encl_logQ 9 (by norm_num) (5/4) (by norm_num))
  have e : Real.log 4 + Real.log (5/4) = Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rwa [e] at h

lemma encl_lg8 : Encl (scale 3 lg2) (Real.log 8) := by
  have h := encl_scale (k := 3) (by norm_num) encl_lg2
  have e : ((3:ℤ):ℝ) * Real.log 2 = Real.log 8 := by
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
    norm_num
  rwa [e] at h

lemma encl_lg7 : Encl lg7 (Real.log 7) := by
  have h := encl_sub encl_lg8 (encl_logQ 15 (by norm_num) (8/7) (by norm_num))
  have e : Real.log 8 - Real.log (8/7) = Real.log 7 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    ring
  rwa [e] at h

lemma encl_lg9 : Encl (scale 2 lg3) (Real.log 9) := by
  have h := encl_scale (k := 2) (by norm_num) encl_lg3
  have e : ((2:ℤ):ℝ) * Real.log 3 = Real.log 9 := by
    rw [show (9:ℝ) = 3^2 by norm_num, log_pow2]
    norm_num
  rwa [e] at h

lemma encl_logL : Encl (logL 2) (Real.log 2) ∧ Encl (logL 3) (Real.log 3)
    ∧ Encl (logL 4) (Real.log 4) ∧ Encl (logL 5) (Real.log 5) ∧ Encl (logL 7) (Real.log 7)
    ∧ Encl (logL 8) (Real.log 8) ∧ Encl (logL 9) (Real.log 9) := by
  have h := log_chk
  unfold logC at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨encl_within h2 encl_lg2, encl_within h3 encl_lg3, encl_within h4 encl_lg4,
    encl_within h5 encl_lg5, encl_within h7 encl_lg7, encl_within h8 encl_lg8,
    encl_within h9 encl_lg9⟩

lemma encl_root (n : ℕ) (h : rootOk n = true) :
    Encl (rootL n) (Real.sqrt n) ∧ 0 < (rootL n).lo := by
  unfold rootOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  refine ⟨?_, h2⟩
  unfold Encl
  have nR : (0:ℝ) ≤ n := Nat.cast_nonneg n
  refine CRALP.DirectedInterval.sqrtRounded (a := (n:ℝ)) (b := (n:ℝ)) ⟨le_rfl, le_rfl⟩
    (div_nonneg (by exact_mod_cast h0) gS_posR.le)
    (div_nonneg (by exact_mod_cast h1.le) gS_posR.le) ?_ ?_
  · rw [div_pow, div_le_iff₀ (pow_pos gS_posR 2), sq, sq, ← mul_assoc]
    exact_mod_cast h3
  · rw [div_pow, le_div_iff₀ (pow_pos gS_posR 2), sq, sq, ← mul_assoc]
    exact_mod_cast h4

lemma encl_W : Encl (wL 2) (W 2) ∧ Encl (wL 3) (W 3) ∧ Encl (wL 4) (W 4) ∧ Encl (wL 5) (W 5)
    ∧ Encl (wL 7) (W 7) ∧ Encl (wL 8) (W 8) ∧ Encl (wL 9) (W 9) := by
  have rt := root_chk
  simp only [Bool.and_eq_true] at rt
  obtain ⟨⟨⟨⟨r2, r3⟩, r5⟩, r7⟩, r8⟩ := rt
  have s2 := encl_root 2 r2
  have s3 := encl_root 3 r3
  have s5 := encl_root 5 r5
  have s7 := encl_root 7 r7
  have s8 := encl_root 8 r8
  obtain ⟨l2, l3, _, l5, l7, _, _⟩ := encl_logL
  obtain ⟨v2, v3, v4, v5, v7, v8, v9⟩ := weights
  have h := w_chk
  unfold wC at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h7⟩, h8⟩, h9⟩ := h
  have e4 : Real.sqrt ((4:ℕ):ℝ) = ((2:ℤ):ℝ) := by
    rw [show ((4:ℕ):ℝ) = (2:ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have e9 : Real.sqrt ((9:ℕ):ℝ) = ((3:ℤ):ℝ) := by
    rw [show ((9:ℕ):ℝ) = (3:ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold W
    rw [v2]
    exact encl_within h2 (encl_divP l2 s2.1 s2.2)
  · unfold W
    rw [v3]
    exact encl_within h3 (encl_divP l3 s3.1 s3.2)
  · unfold W
    rw [v4, e4]
    exact encl_within h4 (encl_divN (by norm_num) l2)
  · unfold W
    rw [v5]
    exact encl_within h5 (encl_divP l5 s5.1 s5.2)
  · unfold W
    rw [v7]
    exact encl_within h7 (encl_divP l7 s7.1 s7.2)
  · unfold W
    rw [v8]
    exact encl_within h8 (encl_divP l2 s8.1 s8.2)
  · unfold W
    rw [v9, e9]
    exact encl_within h9 (encl_divN (by norm_num) l3)

lemma encl_e1 : Encl e1L (Real.exp (-11/10)) := by
  refine encl_within e1_chk ?_
  unfold e1C
  refine expS_sound ?_ (by rw [abs_of_nonpos (by norm_num)]; norm_num)
  simpa using encl_ofQ (-11) (q := 10) (by norm_num)

lemma encl_e4 : Encl e4L (Real.exp (-22/5)) := by
  refine encl_within e4_chk ?_
  have h : Encl e1C (Real.exp (-11/10)) := by
    unfold e1C
    refine expS_sound ?_ (by rw [abs_of_nonpos (by norm_num)]; norm_num)
    simpa using encl_ofQ (-11) (q := 10) (by norm_num)
  unfold e4C
  have e : Real.exp (-22/5) = (Real.exp (-11/10) * Real.exp (-11/10))
      * (Real.exp (-11/10) * Real.exp (-11/10)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    norm_num
  rw [e]
  exact encl_mul (encl_mul h h) (encl_mul h h)

/-! ## Bernoulli numbers -/

def chooseF (n k : ℕ) : ℕ := n.factorial / (k.factorial * (n-k).factorial)

lemma chooseF_eq {n k : ℕ} (h : k ≤ n) : chooseF n k = n.choose k :=
  (Nat.choose_eq_factorial_div_factorial h).symm

def rowSum (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | m+1 => rowSum n m + (chooseF (n+1) m : ℤ) * tn m

lemma rowSum_eq (n m : ℕ) : m ≤ n+1 →
    rowSum n m = ∑ k ∈ range m, ((n+1).choose k : ℤ) * tn k := by
  induction m with
  | zero =>
    intro _
    rw [Finset.sum_range_zero]
    rfl
  | succ m ih =>
    intro h
    rw [Finset.sum_range_succ, ← ih (by omega)]
    show rowSum n m + (chooseF (n+1) m : ℤ) * tn m = _
    have hm : m ≤ n+1 := by omega
    rw [chooseF_eq hm]

lemma rows : ∀ n : Fin 49, rowSum n.val (n.val+1) = if n.val = 0 then berD else 0 := by
  decide +kernel

lemma berD_pos : 0 < berD := by decide +kernel

lemma link (n : ℕ) : n ≤ 48 → bernoulli n = (tn n : ℚ)/(berD:ℚ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hD : (berD:ℚ) ≠ 0 := by exact_mod_cast berD_pos.ne'
    have hr : rowSum n (n+1) = if n = 0 then berD else 0 := rows ⟨n, by omega⟩
    rw [rowSum_eq n (n+1) le_rfl] at hr
    have hq : (∑ k ∈ range (n+1), ((n+1).choose k : ℚ) * (tn k : ℚ))
        = if n = 0 then (berD:ℚ) else 0 := by exact_mod_cast hr
    have e : (∑ k ∈ range (n+1), ((n+1).choose k : ℚ) * ((tn k : ℚ)/(berD:ℚ)))
        = (∑ k ∈ range (n+1), ((n+1).choose k : ℚ) * (tn k : ℚ))/(berD:ℚ) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    have hT : (∑ k ∈ range (n+1), ((n+1).choose k : ℚ) * ((tn k : ℚ)/(berD:ℚ)))
        = if n+1 = 1 then 1 else 0 := by
      rw [e, hq]
      by_cases h0 : n = 0
      · subst h0
        simp [hD]
      · have h1 : ¬ (n+1 = 1) := by omega
        rw [if_neg h0, if_neg h1, zero_div]
    have hB := sum_bernoulli (n+1)
    rw [Finset.sum_range_succ] at hB hT
    have hs : (∑ k ∈ range n, ((n+1).choose k : ℚ) * bernoulli k)
        = ∑ k ∈ range n, ((n+1).choose k : ℚ) * ((tn k : ℚ)/(berD:ℚ)) :=
      Finset.sum_congr rfl (fun k hk => by
        have h := Finset.mem_range.1 hk
        rw [ih k h (by omega)])
    rw [hs] at hB
    have hc : (((n+1).choose n : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_succ n)).ne'
    exact mul_left_cancel₀ hc (add_left_cancel (hB.trans hT.symm))

noncomputable def betaR (i : ℕ) : ℝ := ((bernoulli (2*(i+1)) : ℚ) : ℝ) / (2*((i:ℝ)+1))

lemma encl_beta (i : ℕ) (hi : i < 24) : Encl (betaB i) (betaR i) := by
  have hq : 0 < berD * (2*(i:ℤ)+2) := mul_pos berD_pos (by positivity)
  have h := encl_ofQ (tn (2*(i+1))) hq
  have e : ((tn (2*(i+1)) : ℤ) : ℝ) / ((berD * (2*(i:ℤ)+2) : ℤ) : ℝ) = betaR i := by
    unfold betaR
    rw [link (2*(i+1)) (by omega)]
    push_cast
    rw [div_div]
    congr 1
    ring
  rw [e] at h
  exact h

lemma beta_cast (i : ℕ) : β i = ((betaR i : ℝ) : ℂ) := by
  unfold β betaR
  push_cast
  rfl

/-! ## The arctangent of a large argument -/

lemma half_sound {t : Box} {τ : ℝ} (ht : Encl t τ) (hok : (half t).2 = true) :
    Encl (half t).1 (τ / (1 + Real.sqrt (1 + τ^2))) := by
  unfold half at hok ⊢
  simp only [forceB_eq] at hok ⊢
  set c := gadd one (gmul t t) with hc
  set s := sqrtB c with hs
  have enc1 : Encl one 1 := by simpa [one] using encl_ofQ 1 (q := 1) (by norm_num)
  have encc : Encl c (1 + τ^2) := by
    rw [sq]
    exact encl_add enc1 (encl_mul ht ht)
  unfold sqrtOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨s0, s1⟩, s2⟩, s3⟩ := hok
  have encs : Encl s (Real.sqrt (1 + τ^2)) := by
    unfold Encl
    refine CRALP.DirectedInterval.sqrtRounded encc
      (div_nonneg (by exact_mod_cast s0) gS_posR.le)
      (div_nonneg (by exact_mod_cast s1) gS_posR.le) ?_ ?_
    · rw [div_pow, div_le_div_iff₀ (pow_pos gS_posR 2) gS_posR, sq, sq, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ gS_posR.le
      exact_mod_cast s2
    · rw [div_pow, div_le_div_iff₀ gS_posR (pow_pos gS_posR 2), sq, sq, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ gS_posR.le
      exact_mod_cast s3
  have encd := encl_add enc1 encs
  have d0 : 0 < (gadd one s).lo := by
    have h1 : 0 < one.lo := by decide +kernel
    show 0 < one.lo + s.lo
    omega
  exact encl_divP ht encd d0

lemma arctan_half (τ : ℝ) :
    Real.arctan τ = 2 * Real.arctan (τ / (1 + Real.sqrt (1 + τ^2))) := by
  set r := Real.sqrt (1 + τ^2) with hr
  have r2 : r^2 = 1 + τ^2 := Real.sq_sqrt (by positivity)
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have d : 0 < 1 + r := by linarith
  set s := τ / (1 + r) with hs
  have es : s * (1 + r) = τ := div_mul_cancel₀ _ d.ne'
  have key : s * s * (1 + r) = r - 1 := by
    have h : (s * s * (1 + r)) * (1 + r) = (r - 1) * (1 + r) := by
      calc (s * s * (1 + r)) * (1 + r) = (s * (1+r))^2 := by ring
        _ = τ^2 := by rw [es]
        _ = (r - 1) * (1 + r) := by nlinarith [r2]
    exact mul_right_cancel₀ d.ne' h
  have ss : s * s < 1 := by
    have h : s * s * (1 + r) < 1 * (1 + r) := by
      rw [key]
      linarith
    exact lt_of_mul_lt_mul_right h d.le
  have h := Real.arctan_add (x := s) (y := s) ss
  have e : (s + s) / (1 - s * s) = τ := by
    rw [div_eq_iff (by linarith : (1 - s*s) ≠ 0)]
    have h2 : τ * (1 - s * s) = s * ((1 + r) - s * s * (1 + r)) := by
      rw [← es]
      ring
    rw [h2, key]
    ring
  rw [e] at h
  linarith

lemma atanH_sound {t : Box} {τ : ℝ} (ht : Encl t τ) (hok : (atanH t).2 = true) :
    Encl (atanH t).1 (Real.arctan τ) := by
  unfold atanH at hok ⊢
  rcases h1 : half t with ⟨a, o1⟩
  rw [h1] at hok
  simp only [forceB_eq] at hok ⊢
  rcases h2 : half a with ⟨b, o2⟩
  rw [h2] at hok
  simp only [forceB_eq, Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := hok
  have ea := half_sound ht (by rw [h1]; exact k1)
  rw [h1] at ea
  have eb := half_sound ea (by rw [h2]; exact k2)
  rw [h2] at eb
  set s1 := τ / (1 + Real.sqrt (1 + τ^2)) with hs1
  set s2 := s1 / (1 + Real.sqrt (1 + s1^2)) with hs2
  have bnd : |s2| ≤ 1/5 := by
    have e := (encl_iff b s2).1 eb
    have l : -(gS:ℝ) ≤ 5 * (b.lo:ℝ) := by exact_mod_cast k3
    have u : 5 * (b.hi:ℝ) ≤ (gS:ℝ) := by exact_mod_cast k4
    have g := gS_posR
    rw [abs_le]
    constructor
    · have : -(1/5:ℝ) * gS ≤ s2 * gS := by linarith [e.1]
      exact le_of_mul_le_mul_right this g
    · have : s2 * gS ≤ (1/5:ℝ) * gS := by linarith [e.2]
      exact le_of_mul_le_mul_right this g
  have h := encl_scale (k := 4) (by norm_num) (atanS_sound eb bnd)
  have e : ((4:ℤ):ℝ) * Real.arctan s2 = Real.arctan τ := by
    rw [arctan_half τ, ← hs1, arctan_half s1, ← hs2]
    push_cast
    ring
  rw [e] at h
  exact h

lemma argB_sound {y : Box} {Y : ℝ} (hy : Encl y Y) (hok : (argB y).2 = true) :
    Encl (argB y).1 (Real.arctan (Y/(513/4))) := by
  have ht : Encl (divN (scale 4 y) 513) (Y/(513/4)) := by
    have h := encl_divN (d := 513) (by norm_num) (encl_scale (k := 4) (by norm_num) hy)
    have e : ((4:ℤ):ℝ) * Y / ((513:ℤ):ℝ) = Y/(513/4) := by
      push_cast
      ring
    rwa [e] at h
  unfold argB at hok ⊢
  simp only [forceB_eq] at hok ⊢
  set t := divN (scale 4 y) 513 with htdef
  by_cases c : gS < t.lo
  · rw [if_pos c] at hok ⊢
    have t0 : 0 < t.lo := lt_trans gS_pos c
    have enc1 : Encl one 1 := by simpa [one] using encl_ofQ 1 (q := 1) (by norm_num)
    have τpos : 0 < Y/(513/4) := by
      have e := (encl_iff t _).1 ht
      have l : (gS:ℝ) < t.lo := by exact_mod_cast c
      have : 0 < Y/(513/4) * gS := lt_of_lt_of_le gS_posR (l.le.trans (le_trans e.1 le_rfl))
      exact pos_of_mul_pos_left this gS_posR.le
    have hinv := encl_divP enc1 ht t0
    rcases h1 : atanH (gdiv one t) with ⟨r, o⟩
    rw [h1] at hok
    have er := atanH_sound hinv (by rw [h1]; exact hok)
    rw [h1] at er
    have ep := encl_divN (d := 2) (by norm_num) encl_pi
    have h := encl_sub ep er
    have e : Real.pi / ((2:ℤ):ℝ) - Real.arctan (1 / (Y/(513/4))) = Real.arctan (Y/(513/4)) := by
      rw [one_div, Real.arctan_inv_of_pos τpos]
      push_cast
      ring
    rw [e] at h
    exact h
  · rw [if_neg c] at hok ⊢
    exact atanH_sound ht hok

/-! ## The digamma function -/

def Encl2 (c : CB) (z : ℂ) : Prop := Encl c.re z.re ∧ Encl c.im z.im

lemma encl_cmul {p q : CB} {z w : ℂ} (hp : Encl2 p z) (hq : Encl2 q w) :
    Encl2 (cmul p q) (z * w) := by
  unfold Encl2 cmul
  dsimp only
  rw [Complex.mul_re, Complex.mul_im]
  exact ⟨encl_sub (encl_mul hp.1 hq.1) (encl_mul hp.2 hq.2),
    encl_add (encl_mul hp.1 hq.2) (encl_mul hp.2 hq.1)⟩

lemma horner_sound {q : CB} {Q : ℂ} (hq : Encl2 q Q) : ∀ (n i : ℕ), i + n ≤ 24 →
    Encl2 (horner q n i) (∑ k ∈ range n, β (i+k) * Q^(k+1)) := by
  intro n
  induction n with
  | zero =>
    intro i _
    rw [sum_range_zero]
    exact ⟨by simpa [horner] using encl_zero, by simpa [horner] using encl_zero⟩
  | succ n ih =>
    intro i hi
    have h := ih (i+1) (by omega)
    have e : ∑ k ∈ range (n+1), β (i+k) * Q^(k+1)
        = Q * (β i + ∑ k ∈ range n, β (i+1+k) * Q^(k+1)) := by
      rw [sum_range_succ', mul_add, mul_sum, add_comm (Q * β i)]
      congr 1
      · refine sum_congr rfl (fun k _ => ?_)
        rw [show i+(k+1) = i+1+k by omega, pow_succ Q (k+1)]
        ring
      · rw [Nat.add_zero, zero_add, pow_one]
        ring
    rw [e]
    unfold horner
    rcases hh : horner q n (i+1) with ⟨hr, hi'⟩
    rw [hh] at h
    simp only [forceB_eq]
    refine encl_cmul hq ⟨?_, ?_⟩
    · dsimp only
      rw [Complex.add_re, beta_cast, Complex.ofReal_re]
      exact encl_add (encl_beta i (by omega)) h.1
    · dsimp only
      rw [Complex.add_im, beta_cast, Complex.ofReal_im, zero_add]
      exact h.2

lemma shiftS_sound {y y2 : Box} {Y : ℝ} (hy : Encl y Y) (hy2 : Encl y2 (Y*Y))
    (h2 : 0 ≤ y2.lo) : ∀ M : ℕ,
    Encl (shiftS y y2 M) (∑ m ∈ range M, Y / (((m:ℝ)+1/4)^2 + Y^2)) := by
  intro M
  induction M with
  | zero => simpa [shiftS] using encl_zero
  | succ M ih =>
    simp only [shiftS, forceB_eq]
    rw [sum_range_succ]
    refine encl_add ih ?_
    set p : ℤ := (4*(M:ℤ)+1)*(4*(M:ℤ)+1) with hp
    have encc := encl_ofQ p (q := 16) (by norm_num)
    have encd := encl_add encc hy2
    have d0 : 0 < (gadd (ofQ p 16) y2).lo := by
      have c0 : 0 < (ofQ p 16).lo := by
        unfold ofQ fl
        dsimp only
        have hp1 : (1:ℤ) ≤ p := by
          rw [hp]
          nlinarith [Int.natCast_nonneg M]
        have hg : (16:ℤ) ≤ gS := by decide
        have : (16:ℤ) ≤ p * gS := by nlinarith
        omega
      show 0 < (ofQ p 16).lo + y2.lo
      omega
    have h := encl_divP hy encd d0
    have e : Y / ((p:ℝ)/((16:ℤ):ℝ) + Y*Y) = Y / (((M:ℝ)+1/4)^2 + Y^2) := by
      rw [hp]
      push_cast
      congr 1
      ring
    rw [e] at h
    exact h

lemma digamma_guard : Bm 48 / 48 * ((513/4 : ℝ)⁻¹)^48 ≤ (1000:ℝ)/(10:ℝ)^80 := by
  have key : 4 * Nat.factorial 48 * 10^77 * 4^48 ≤ 6^48 * 48 * 513^48 := by decide +kernel
  have h : (4:ℝ) * (Nat.factorial 48 : ℝ) * 10^77 * 4^48 ≤ 6^48 * 48 * 513^48 := by
    exact_mod_cast key
  have e : (1000:ℝ)/(10:ℝ)^80 = 1/(10:ℝ)^77 := by norm_num
  rw [e]
  unfold Bm
  rw [inv_div, div_pow, div_div, div_mul_div_comm,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine le_trans (le_of_eq ?_) h
  ring

lemma imPsi_sound {y : Box} {Y : ℝ} (hy : Encl y Y) (hy0 : 0 ≤ y.lo)
    (hok : (imPsi y).2 = true) :
    Encl (imPsi y).1 (Complex.digamma ((1/4 : ℂ) + (Y:ℂ) * Complex.I)).im := by
  unfold imPsi at hok ⊢
  simp only [forceB_eq] at hok ⊢
  set y2 := gmul y y with hy2d
  set N := gadd (ofQ (513*513) 16) y2 with hNd
  set ur := gdiv (ofQ 513 4) N with hurd
  set ui := gneg (gdiv y N) with huid
  set w : ℂ := ((513/4 : ℝ) : ℂ) + (Y:ℂ) * Complex.I with hw
  have wre : w.re = 513/4 := by simp [hw]
  have wim : w.im = Y := by simp [hw]
  have ency2 : Encl y2 (Y*Y) := encl_mul hy hy
  have y2lo : 0 ≤ y2.lo := sq_lo_nonneg hy0 (lo_le_hi hy)
  have encN : Encl N ((513/4:ℝ)^2 + Y^2) := by
    have h := encl_add (encl_ofQ (513*513) (q := 16) (by norm_num)) ency2
    have e : (((513*513 : ℤ)) : ℝ)/((16:ℤ):ℝ) + Y*Y = (513/4:ℝ)^2 + Y^2 := by
      push_cast
      ring
    rwa [e] at h
  have N0 : 0 < N.lo := by
    have c0 : 0 < (ofQ (513*513) 16).lo := by decide +kernel
    show 0 < (ofQ (513*513) 16).lo + y2.lo
    omega
  have nsq : Complex.normSq w = (513/4:ℝ)^2 + Y^2 := by
    rw [Complex.normSq_apply, wre, wim]
    ring
  have encur : Encl ur (w⁻¹).re := by
    rw [Complex.inv_re, wre, nsq]
    refine encl_divP ?_ encN N0
    have h := encl_ofQ 513 (q := 4) (by norm_num)
    simpa using h
  have encui : Encl ui (w⁻¹).im := by
    rw [Complex.inv_im, wim, nsq, neg_div]
    exact encl_neg (encl_divP hy encN N0)
  have enc2u : Encl2 ⟨ur, ui⟩ w⁻¹ := ⟨encur, encui⟩
  have encq := encl_cmul enc2u enc2u
  rcases hq : cmul ⟨ur, ui⟩ ⟨ur, ui⟩ with ⟨qr, qi⟩
  rw [hq] at encq
  simp only [forceB_eq] at hok ⊢
  rcases ha : argB y with ⟨arg, o⟩
  rw [ha] at hok
  dsimp only at hok ⊢
  have earg := argB_sound hy (by rw [ha]; exact hok)
  rw [ha] at earg
  have hS := horner_sound (q := ⟨qr, qi⟩) (Q := w⁻¹ * w⁻¹) encq 24 0 (by norm_num)
  have eS : ∑ k ∈ range 24, β (0+k) * (w⁻¹ * w⁻¹)^(k+1)
      = ∑ k ∈ range 24, β k * (w⁻¹)^(2*(k+1)) := by
    refine sum_congr rfl (fun k _ => ?_)
    rw [zero_add, pow_mul, sq]
  rw [eS] at hS
  have wpos : 0 < w.re := by rw [wre]; norm_num
  have logim : (Complex.log w).im = Real.arctan (Y/(513/4)) := by
    have h1 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl wpos))
    have h2 := Complex.tan_arg w
    rw [wre, wim] at h2
    rw [Complex.log_im, ← h2, Real.arctan_tan h1.1 h1.2]
  have Eim : (E 24 w).im = Real.arctan (Y/(513/4)) - (w⁻¹).im / 2
      - (∑ k ∈ range 24, β k * (w⁻¹)^(2*(k+1))).im := by
    unfold E
    have h2 : ((1/2 : ℂ) * w⁻¹).im = (w⁻¹).im / 2 := by
      rw [show (1/2 : ℂ) = (((1/2 : ℝ)) : ℂ) by norm_num, Complex.im_ofReal_mul]
      ring
    rw [Complex.sub_im, Complex.sub_im, logim, h2]
  have encE : Encl (gsub (gsub arg (divN ui 2)) (horner ⟨qr, qi⟩ 24 0).im) (E 24 w).im := by
    rw [Eim]
    have h := encl_sub (encl_sub earg (encl_divN (d := 2) (by norm_num) encui)) hS.2
    simpa using h
  have wU : w ∈ U := by
    show 1 < w.re
    rw [wre]
    norm_num
  have bound : |(Complex.digamma w).im - (E 24 w).im| ≤ ((1000:ℤ):ℝ)/(gS:ℝ) := by
    have h : ‖Complex.digamma w - E 24 w‖
        ≤ Bm (2*(23+1)) / (((2*23+1 : ℕ) : ℝ)+1) * (w.re⁻¹)^(2*23+1+1) := digamma_bound 23 wU
    have e1 : (2*(23+1) : ℕ) = 48 := by norm_num
    have e2 : (2*23+1+1 : ℕ) = 48 := by norm_num
    have e3 : ((2*23+1 : ℕ) : ℝ)+1 = 48 := by norm_num
    rw [e1, e2, e3, wre] at h
    rw [← Complex.sub_im, gS_cast]
    refine (Complex.abs_im_le_norm _).trans (h.trans ?_)
    simpa using digamma_guard
  have encW := encl_widen encE bound
  have encsh := shiftS_sound hy ency2 y2lo 128
  have h := encl_add encW encsh
  have shift : (Complex.digamma ((1/4 : ℂ) + (Y:ℂ) * Complex.I)).im
      = (Complex.digamma w).im + ∑ m ∈ range 128, Y / (((m:ℝ)+1/4)^2 + Y^2) := by
    set z : ℂ := (1/4 : ℂ) + (Y:ℂ) * Complex.I with hz
    have zre : z.re = 1/4 := by simp [hz]
    have zim : z.im = Y := by simp [hz]
    have zpos : 0 < z.re := by rw [zre]; norm_num
    have hw' : z + ((128:ℕ):ℂ) = w := by
      apply Complex.ext
      · rw [Complex.add_re, Complex.natCast_re, zre, wre]
        norm_num
      · rw [Complex.add_im, Complex.natCast_im, zim, wim, add_zero]
    have hr := Complex.digamma_apply_add_nat (notPole zpos) 128
    rw [hw'] at hr
    have term : ∀ m : ℕ, ((z + (m:ℂ))⁻¹).im = -(Y / (((m:ℝ)+1/4)^2 + Y^2)) := by
      intro m
      rw [Complex.inv_im, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.natCast_re, Complex.natCast_im, zre, zim, add_zero, neg_div]
      congr 2
      ring
    have hi := congrArg Complex.im hr
    rw [Complex.add_im, Complex.im_sum, sum_congr rfl (fun m _ => term m),
      sum_neg_distrib] at hi
    linarith
  rw [shift]
  exact h

/-! ## The exponentially weighted series -/

noncomputable def esT (V : ℝ) (m : ℕ) : ℝ :=
  Real.exp (-(bm m) * (2 * a)) / ((bm m) ^ 2 + V ^ 2)

lemma exp_split (m : ℕ) : Real.exp (-(bm m) * (2 * a))
    = Real.exp (-11/10) * (Real.exp (-22/5))^m := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  unfold bm a
  ring

lemma esL_sound {v2 : Box} {V : ℝ} (hv : Encl v2 (V*V)) (h0 : 0 ≤ v2.lo) :
    ∀ (n m : ℕ) (num acc : Box) (A : ℝ), Encl num (Real.exp (-(bm m) * (2 * a))) →
      Encl acc A → Encl (esL v2 n m num acc) (A + ∑ i ∈ range n, esT V (m+i)) := by
  intro n
  induction n with
  | zero =>
    intro m num acc A _ ha
    simpa [esL] using ha
  | succ n ih =>
    intro m num acc A hn ha
    simp only [esL, forceB_eq]
    set p : ℤ := (4*(m:ℤ)+1)*(4*(m:ℤ)+1) with hp
    have encd := encl_add (encl_ofQ p (q := 4) (by norm_num)) hv
    have d0 : 0 < (gadd (ofQ p 4) v2).lo := by
      have c0 : 0 < (ofQ p 4).lo := by
        unfold ofQ fl
        dsimp only
        have hp1 : (1:ℤ) ≤ p := by
          rw [hp]
          nlinarith [Int.natCast_nonneg m]
        have hg : (4:ℤ) ≤ gS := by decide
        have : (4:ℤ) ≤ p * gS := by nlinarith
        omega
      show 0 < (ofQ p 4).lo + v2.lo
      omega
    have ht : Encl (gdiv num (gadd (ofQ p 4) v2)) (esT V m) := by
      have h := encl_divP hn encd d0
      have e : (p:ℝ)/((4:ℤ):ℝ) + V*V = (bm m)^2 + V^2 := by
        rw [hp]
        unfold bm
        push_cast
        ring
      rw [e] at h
      exact h
    have hn' : Encl (gmul num e4L) (Real.exp (-(bm (m+1)) * (2 * a))) := by
      have e : Real.exp (-(bm (m+1)) * (2 * a))
          = Real.exp (-(bm m) * (2 * a)) * Real.exp (-22/5) := by
        rw [exp_split, exp_split, pow_succ, mul_assoc]
      rw [e]
      exact encl_mul hn encl_e4
    have h := ih (m+1) _ _ _ hn' (encl_add ha ht)
    have e : A + ∑ i ∈ range (n+1), esT V (m+i)
        = (A + esT V m) + ∑ i ∈ range n, esT V (m+1+i) := by
      have e' : ∑ i ∈ range n, esT V (m+(i+1)) = ∑ i ∈ range n, esT V (m+1+i) :=
        sum_congr rfl (fun i _ => by rw [show m+(i+1) = m+1+i by omega])
      rw [sum_range_succ', e', Nat.add_zero]
      ring
    rw [e]
    exact h

lemma q_le : Real.exp (-22/5) ≤ 13/1000 := by
  have h := ((encl_iff _ _).1 encl_e4).2
  have k : e4L.hi * 1000 ≤ 13 * gS := by decide +kernel
  have k' : (e4L.hi : ℝ) * 1000 ≤ 13 * (gS:ℝ) := by exact_mod_cast k
  have : Real.exp (-22/5) * gS ≤ (13/1000) * gS := by linarith
  exact le_of_mul_le_mul_right this gS_posR

lemma es_tail (V : ℝ) : |Es V - ∑ i ∈ range 44, esT V i| ≤ (1:ℝ)/(10:ℝ)^80 := by
  have hs : Summable (esT V) := Es_summable V
  have e : Es V = ∑ i ∈ range 44, esT V i + ∑' m, esT V (m+44) :=
    (hs.sum_add_tsum_nat_add 44).symm
  set q := Real.exp (-22/5) with hq
  have q0 : 0 ≤ q := (Real.exp_pos _).le
  have q1 : q ≤ 13/1000 := q_le
  have qlt : q < 1 := by linarith
  have tnn : ∀ m, 0 ≤ esT V (m+44) := by
    intro m
    exact div_nonneg (Real.exp_pos _).le (den_pos V (m+44)).le
  have tle : ∀ m, esT V (m+44) ≤ q^44 * q^m := by
    intro m
    unfold esT
    have b : (1:ℝ) ≤ (bm (m+44))^2 + V^2 := by
      have h1 : (1:ℝ) ≤ bm (m+44) := by
        unfold bm
        have : (0:ℝ) ≤ m := Nat.cast_nonneg m
        push_cast
        linarith
      nlinarith [sq_nonneg V]
    refine (div_le_self (Real.exp_pos _).le b).trans ?_
    rw [exp_split, ← hq, add_comm m 44, pow_add]
    have e1 : Real.exp (-11/10) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    calc Real.exp (-11/10) * (q^44 * q^m) ≤ 1 * (q^44 * q^m) :=
          mul_le_mul_of_nonneg_right e1 (mul_nonneg (pow_nonneg q0 _) (pow_nonneg q0 _))
      _ = q^44 * q^m := one_mul _
  have gs : Summable (fun m => q^44 * q^m) :=
    (summable_geometric_of_lt_one q0 qlt).mul_left _
  have ts : Summable (fun m => esT V (m+44)) := Summable.of_nonneg_of_le tnn tle gs
  have le1 : ∑' m, esT V (m+44) ≤ q^44 * (1-q)⁻¹ := by
    refine (ts.tsum_le_tsum tle gs).trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one q0 qlt]
  have inv2 : (1-q)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have num : q^44 * (1-q)⁻¹ ≤ 1/(10:ℝ)^80 := by
    calc q^44 * (1-q)⁻¹ ≤ (13/1000:ℝ)^44 * 2 :=
          mul_le_mul (pow_le_pow_left₀ q0 q1 44) inv2 (inv_nonneg.2 (by linarith)) (by positivity)
      _ ≤ 1/(10:ℝ)^80 := by norm_num
  rw [e, add_sub_cancel_left, abs_of_nonneg (tsum_nonneg tnn)]
  exact le1.trans num

lemma esB_sound {v : Box} {V : ℝ} (hv : Encl v V) (h0 : 0 ≤ v.lo) : Encl (esB v) (Es V) := by
  unfold esB
  simp only [forceB_eq]
  have hv2 : Encl (gmul v v) (V*V) := encl_mul hv hv
  have n0 : Encl e1L (Real.exp (-(bm 0) * (2 * a))) := by
    rw [exp_split, pow_zero, mul_one]
    exact encl_e1
  have h := esL_sound hv2 (sq_lo_nonneg h0 (lo_le_hi hv)) 44 0 e1L ⟨0, 0⟩ 0 n0 encl_zero
  have e : (0 + ∑ i ∈ range 44, esT V (0+i)) = ∑ i ∈ range 44, esT V i := by
    simp only [zero_add]
  rw [e] at h
  refine encl_widen h ?_
  rw [gS_cast, Int.cast_one]
  exact es_tail V

/-! ## One frequency -/

lemma piL_lo : 0 < piL.lo := by decide +kernel

lemma encl_v (j : ℕ) : Encl (vB j) (v j) := by
  have h := (encl_iff _ _).1 encl_pi
  have jR : (0:ℝ) ≤ 5 * (j:ℝ) := by positivity
  rw [encl_iff]
  unfold vB
  dsimp only
  have e : v j * gS = (5 * (j:ℝ) * (Real.pi * gS)) / 11 := by
    unfold v a
    ring
  rw [e]
  have h11 : (0:ℤ) < 11 := by decide
  constructor
  · have a1 := flLe (5 * (j:ℤ) * piL.lo) h11
    have a1' : (fl (5 * (j:ℤ) * piL.lo) 11 : ℝ) * 11 ≤ 5 * (j:ℝ) * (piL.lo:ℝ) := by
      exact_mod_cast a1
    have m := mul_le_mul_of_nonneg_left h.1 jR
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 11)]
    linarith
  · have a2 := leCe (5 * (j:ℤ) * piL.hi) h11
    have a2' : 5 * (j:ℝ) * (piL.hi:ℝ) ≤ (ce (5 * (j:ℤ) * piL.hi) 11 : ℝ) * 11 := by
      exact_mod_cast a2
    have m := mul_le_mul_of_nonneg_left h.2 jR
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 11)]
    linarith

lemma vB_lo (j : ℕ) : 0 ≤ (vB j).lo := by
  unfold vB fl
  dsimp only
  exact Int.ediv_nonneg (mul_nonneg (by positivity) piL_lo.le) (by norm_num)

lemma thetaOne_sound {n : ℕ} {vb : Box} {V : ℝ} (hv : Encl vb V)
    (hL : Encl (logL n) (Real.log n)) (hW : Encl (wL n) (W n))
    (hok : (thetaOne n vb).2 = true) :
    Encl (thetaOne n vb).1 (W n * Real.sin (V * Real.log n)) := by
  unfold thetaOne at hok ⊢
  simp only [forceB_eq, force_eq] at hok ⊢
  set x := gmul vb (logL n) with hx
  set k := fl (x.lo + piL.lo) (2 * piL.lo) with hk
  set r : Box := ⟨x.lo - 2 * k * piL.hi, x.hi - 2 * k * piL.lo⟩ with hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨k0, r1⟩, r2⟩ := hok
  have encx : Encl x (V * Real.log n) := encl_mul hv hL
  have encr : Encl r (V * Real.log n - (k:ℝ) * (2 * Real.pi)) := by
    have ex := (encl_iff _ _).1 encx
    have ep := (encl_iff _ _).1 encl_pi
    have kR : (0:ℝ) ≤ 2 * (k:ℝ) := by
      have : (0:ℝ) ≤ k := by exact_mod_cast k0
      linarith
    have m1 := mul_le_mul_of_nonneg_left ep.1 kR
    have m2 := mul_le_mul_of_nonneg_left ep.2 kR
    rw [encl_iff, hr]
    dsimp only
    push_cast
    constructor
    · nlinarith only [ex.1, m2]
    · nlinarith only [ex.2, m1]
  have bnd : |V * Real.log n - (k:ℝ) * (2 * Real.pi)| ≤ 4 := by
    have e := (encl_iff _ _).1 encr
    have l : -4 * (gS:ℝ) ≤ (r.lo:ℝ) := by exact_mod_cast r1
    have u : (r.hi:ℝ) ≤ 4 * (gS:ℝ) := by exact_mod_cast r2
    rw [abs_le]
    exact ⟨le_of_mul_le_mul_right (l.trans e.1) gS_posR,
      le_of_mul_le_mul_right (e.2.trans u) gS_posR⟩
  have h := sinS_sound encr bnd
  rw [CRALP.ElementarySeries.sinPeriod] at h
  exact encl_mul hW h

lemma thB_sound {vb : Box} {V : ℝ} (hv : Encl vb V) (hok : (thB vb).2 = true) :
    Encl (thB vb).1 (∑ n ∈ CRALP.PrimeNorm.S, W n * Real.sin (V * Real.log n)) := by
  obtain ⟨l2, l3, l4, l5, l7, l8, l9⟩ := encl_logL
  obtain ⟨w2, w3, w4, w5, w7, w8, w9⟩ := encl_W
  unfold thB at hok ⊢
  simp only [Bool.and_eq_true] at hok ⊢
  obtain ⟨⟨⟨⟨⟨⟨o2, o3⟩, o4⟩, o5⟩, o7⟩, o8⟩, o9⟩ := hok
  have e : ∑ n ∈ CRALP.PrimeNorm.S, W n * Real.sin (V * Real.log n)
      = W 2 * Real.sin (V * Real.log ((2:ℕ):ℝ)) + (W 3 * Real.sin (V * Real.log ((3:ℕ):ℝ))
        + (W 4 * Real.sin (V * Real.log ((4:ℕ):ℝ)) + (W 5 * Real.sin (V * Real.log ((5:ℕ):ℝ))
        + (W 7 * Real.sin (V * Real.log ((7:ℕ):ℝ)) + (W 8 * Real.sin (V * Real.log ((8:ℕ):ℝ))
        + W 9 * Real.sin (V * Real.log ((9:ℕ):ℝ))))))) := by
    unfold CRALP.PrimeNorm.S
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  rw [e]
  exact encl_add (thetaOne_sound hv (by exact_mod_cast l2) w2 o2)
    (encl_add (thetaOne_sound hv (by exact_mod_cast l3) w3 o3)
    (encl_add (thetaOne_sound hv (by exact_mod_cast l4) w4 o4)
    (encl_add (thetaOne_sound hv (by exact_mod_cast l5) w5 o5)
    (encl_add (thetaOne_sound hv (by exact_mod_cast l7) w7 o7)
    (encl_add (thetaOne_sound hv (by exact_mod_cast l8) w8 o8)
    (thetaOne_sound hv (by exact_mod_cast l9) w9 o9))))))

lemma AI_eq (e : Bool) (j : ℕ) (hj : 1 ≤ j) :
    AI e j = (Complex.digamma (zv (v j))).im / 2 + sg e * (v j * Es (v j)) + th j := by
  have v0 : v j ≠ 0 := by
    unfold v a
    have : (0:ℝ) < j := by exact_mod_cast hj
    have := Real.pi_pos
    positivity
  unfold AI Rs
  field_simp
  ring

/-- Every frequency whose internal checks pass has proven ranges. -/
theorem freq_sound (e : Bool) (j : ℕ) (hj : 1 ≤ j) (hok : (freqCalc e j).2 = true) :
    Boxes e j (freqCalc e j).1 := by
  unfold freqCalc at hok ⊢
  simp only [forceB_eq] at hok ⊢
  set vb := vB j with hvb
  have encv : Encl vb (v j) := encl_v j
  have v0 : 0 ≤ vb.lo := vB_lo j
  rcases ht : thB vb with ⟨tb, o1⟩
  rw [ht] at hok
  simp only [forceB_eq] at hok ⊢
  rcases hp : imPsi (divN vb 2) with ⟨pb, o2⟩
  rw [hp] at hok
  simp only [forceB_eq, Bool.and_eq_true] at hok ⊢
  have enct : Encl tb (th j) := by
    have h := thB_sound encv (by rw [ht]; exact hok.1)
    rw [ht] at h
    exact h
  have ency : Encl (divN vb 2) (v j / 2) := by
    have h := encl_divN (d := 2) (by norm_num) encv
    simpa using h
  have y0 : 0 ≤ (divN vb 2).lo := by
    show 0 ≤ vb.lo / 2
    exact Int.ediv_nonneg v0 (by norm_num)
  have encp : Encl pb (Complex.digamma (zv (v j))).im := by
    have h := imPsi_sound ency y0 (by rw [hp]; exact hok.2)
    rw [hp] at h
    have ez : (1/4 : ℂ) + ((v j / 2 : ℝ):ℂ) * Complex.I = zv (v j) := by
      unfold zv
      push_cast
      ring
    rw [ez] at h
    exact h
  refine ⟨encv, ?_, enct⟩
  show Encl (aiB e vb tb pb) (AI e j)
  unfold aiB
  simp only [forceB_eq]
  rw [AI_eq e j hj]
  have encve := encl_mul encv (esB_sound encv v0)
  have encpb := encl_divN (d := 2) (by norm_num) encp
  have encsg : Encl (if e then gmul vb (esB vb) else gneg (gmul vb (esB vb)))
      (sg e * (v j * Es (v j))) := by
    cases e
    · have h := encl_neg encve
      simpa [sg] using h
    · simpa [sg] using encve
  have h := encl_add (encl_add encpb encsg) enct
  simpa using h

end CRALP.Freq

#print axioms CRALP.Freq.ser_sound
#print axioms CRALP.Freq.sinS_sound
#print axioms CRALP.Freq.atanS_sound
#print axioms CRALP.Freq.encl_pi
#print axioms CRALP.Freq.encl_W
#print axioms CRALP.Freq.imPsi_sound
#print axioms CRALP.Freq.esB_sound
#print axioms CRALP.Freq.freq_sound
