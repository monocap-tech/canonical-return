import DigammaBound
import PsiBerLink
import BulkPsiRealReceiver

/-! The finite expressions enclosed by the grid boxes are within 10^-290 of Mathlib's
`Complex.digamma` and its derivative, so each box widened by 10^50 raw units (= 10^-290)
encloses the digamma or trigamma value itself. -/
namespace CRALP.DigammaLink
open Finset
open scoped BigOperators
open CRALP.GridTrace CRALP.DirectedEvaluation CRALP.DirectedInterval
open CRALP.BulkPsi CRALP.BulkPsiReal CRALP.Digamma

noncomputable def zs (Y : ℝ) (m : ℕ) : ℂ := (eX m : ℂ) + (Y:ℂ) * Complex.I

theorem eXPos (m : ℕ) : 0 < eX m :=
  add_pos_of_pos_of_nonneg (by norm_num) (Nat.cast_nonneg m)

theorem zs_re (Y : ℝ) (m : ℕ) : (zs Y m).re = eX m := by
  simp [zs]

theorem zs_im (Y : ℝ) (m : ℕ) : (zs Y m).im = Y := by
  simp [zs]

theorem zs_add (Y : ℝ) (m : ℕ) : zs Y 0 + (m:ℂ) = zs Y m := by
  unfold zs eX
  push_cast
  ring

theorem zs_zero (Y : ℝ) : zs Y 0 = (1/4 : ℂ) + (Y:ℂ) * Complex.I := by
  unfold zs eX
  push_cast
  ring

theorem inv_zs_re (Y : ℝ) (m : ℕ) : ((zs Y m)⁻¹).re = w0 Y m := by
  rw [Complex.inv_re, Complex.normSq_apply, zs_re, zs_im]
  rfl

theorem inv_zs_im (Y : ℝ) (m : ℕ) : ((zs Y m)⁻¹).im = w1 Y m := by
  rw [Complex.inv_im, Complex.normSq_apply, zs_re, zs_im]
  rfl

theorem sq_re (Y : ℝ) (m : ℕ) : (((zs Y m)⁻¹)^2).re = wt Y m := by
  rw [sq, Complex.mul_re, inv_zs_re, inv_zs_im]
  rfl

theorem sq_im (Y : ℝ) (m : ℕ) :
    (((zs Y m)⁻¹)^2).im = w0 Y m * w1 Y m + w1 Y m * w0 Y m := by
  rw [sq, Complex.mul_im, inv_zs_re, inv_zs_im]

theorem pow_pR (Y : ℝ) (n : ℕ) :
    ((((zs Y 512)⁻¹)^2)^(n+1)).re = (pR Y n).1 ∧
      ((((zs Y 512)⁻¹)^2)^(n+1)).im = (pR Y n).2 := by
  induction n with
  | zero =>
    rw [zero_add, pow_one]
    exact ⟨sq_re Y 512, sq_im Y 512⟩
  | succ n ih =>
    rw [pow_succ _ (n+1)]
    constructor
    · rw [Complex.mul_re, ih.1, ih.2, sq_re, sq_im]
      rfl
    · rw [Complex.mul_im, ih.1, ih.2, sq_re, sq_im]
      rfl

theorem log_zs_re (Y : ℝ) :
    (Complex.log (zs Y 512)).re = Real.log ((2049/4)^2+Y^2)/2 := by
  have e : eX 512 = 2049/4 := by
    unfold eX
    norm_num
  rw [Complex.log_re, Complex.norm_def, Complex.normSq_apply, zs_re, zs_im, e,
    Real.log_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)), ← sq, ← sq]

theorem log_zs_im (Y : ℝ) :
    (Complex.log (zs Y 512)).im = Real.arctan (Y/(2049/4)) := by
  have e : eX 512 = 2049/4 := by
    unfold eX
    norm_num
  have hre : 0 < (zs Y 512).re := by
    rw [zs_re]
    exact eXPos 512
  have h1 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
  have h2 := Complex.tan_arg (zs Y 512)
  rw [zs_re, zs_im, e] at h2
  rw [Complex.log_im, ← h2, Real.arctan_tan h1.1 h1.2]

theorem beta_eq (i : ℕ) :
    β i = ((((bernoulli (2*(i+1)) : ℚ) : ℝ) / (2*((i:ℝ)+1)) : ℝ) : ℂ) := by
  unfold β
  push_cast
  rfl

theorem term_re (Y : ℝ) (i : ℕ) : (β i * (((zs Y 512)⁻¹))^(2*(i+1))).re
    = ((bernoulli (2*(i+1)) : ℚ) : ℝ) / (2*((i:ℝ)+1)) * (pR Y i).1 := by
  rw [beta_eq, pow_mul, Complex.re_ofReal_mul, (pow_pR Y i).1]

theorem term_im (Y : ℝ) (i : ℕ) : (β i * (((zs Y 512)⁻¹))^(2*(i+1))).im
    = ((bernoulli (2*(i+1)) : ℚ) : ℝ) / (2*((i:ℝ)+1)) * (pR Y i).2 := by
  rw [beta_eq, pow_mul, Complex.im_ofReal_mul, (pow_pR Y i).2]

theorem term_tr (Y : ℝ) (i : ℕ) :
    (((bernoulli (2*(i+1)) : ℚ) : ℂ) * (((zs Y 512)⁻¹))^(2*(i+1)+1)).re
      = ((bernoulli (2*(i+1)) : ℚ) : ℝ)
        * ((pR Y i).1 * w0 Y 512 - (pR Y i).2 * w1 Y 512) := by
  rw [show (((bernoulli (2*(i+1)) : ℚ) : ℂ)) = ((((bernoulli (2*(i+1)) : ℚ) : ℝ)) : ℂ) by
      push_cast
      rfl,
    pow_succ, pow_mul, Complex.re_ofReal_mul, Complex.mul_re, (pow_pR Y i).1, (pow_pR Y i).2,
    inv_zs_re, inv_zs_im]

theorem expr_re (Y : ℝ) :
    (E 90 (zs Y 0 + ((512:ℕ):ℂ)) - ∑ m ∈ range 512, (zs Y 0 + (m:ℂ))⁻¹).re
      = reR CRALP.PsiBer.num CRALP.PsiBer.dn Y (Real.log ((2049/4)^2+Y^2)/2) := by
  rw [CRALP.PsiBerLink.reR_eq]
  simp only [zs_add]
  unfold E
  have h2 : ((1/2 : ℂ) * (zs Y 512)⁻¹).re = w0 Y 512 / 2 := by
    rw [show (1/2 : ℂ) = (((1/2 : ℝ)) : ℂ) by norm_num, Complex.re_ofReal_mul, inv_zs_re]
    ring
  rw [Complex.sub_re, Complex.sub_re, Complex.sub_re, Complex.re_sum, Complex.re_sum,
    log_zs_re, h2, Finset.sum_congr rfl (fun i _ => term_re Y i),
    Finset.sum_congr rfl (fun m _ => inv_zs_re Y m)]

theorem expr_im (Y : ℝ) :
    (E 90 (zs Y 0 + ((512:ℕ):ℂ)) - ∑ m ∈ range 512, (zs Y 0 + (m:ℂ))⁻¹).im
      = imR CRALP.PsiBer.num CRALP.PsiBer.dn Y (Real.arctan (Y/(2049/4))) := by
  rw [CRALP.PsiBerLink.imR_eq]
  simp only [zs_add]
  unfold E
  have h2 : ((1/2 : ℂ) * (zs Y 512)⁻¹).im = w1 Y 512 / 2 := by
    rw [show (1/2 : ℂ) = (((1/2 : ℝ)) : ℂ) by norm_num, Complex.im_ofReal_mul, inv_zs_im]
    ring
  rw [Complex.sub_im, Complex.sub_im, Complex.sub_im, Complex.im_sum, Complex.im_sum,
    log_zs_im, h2, Finset.sum_congr rfl (fun i _ => term_im Y i),
    Finset.sum_congr rfl (fun m _ => inv_zs_im Y m)]

theorem expr_tr (Y : ℝ) :
    (E' 90 (zs Y 0 + ((512:ℕ):ℂ)) + ∑ m ∈ range 512, ((zs Y 0 + (m:ℂ))⁻¹)^2).re
      = trR CRALP.PsiBer.num CRALP.PsiBer.dn Y := by
  rw [CRALP.PsiBerLink.trR_eq]
  simp only [zs_add]
  unfold E'
  have h2 : ((1/2 : ℂ) * ((zs Y 512)⁻¹)^2).re = wt Y 512 / 2 := by
    rw [show (1/2 : ℂ) = (((1/2 : ℝ)) : ℂ) by norm_num, Complex.re_ofReal_mul, sq_re]
    ring
  rw [Complex.add_re, Complex.add_re, Complex.add_re, Complex.re_sum, Complex.re_sum,
    inv_zs_re, h2, Finset.sum_congr rfl (fun i _ => term_tr Y i),
    Finset.sum_congr rfl (fun m _ => sq_re Y m)]

/-- The three finite expressions at `1/4 + iY` are within 10^-290 of digamma and its derivative. -/
theorem psiFreq (Y : ℝ) :
    |(Complex.digamma (zs Y 0)).re
        - reR CRALP.PsiBer.num CRALP.PsiBer.dn Y (Real.log ((2049/4)^2+Y^2)/2)| ≤ 1/10^290 ∧
    |(Complex.digamma (zs Y 0)).im
        - imR CRALP.PsiBer.num CRALP.PsiBer.dn Y (Real.arctan (Y/(2049/4)))| ≤ 1/10^290 ∧
    |(deriv Complex.digamma (zs Y 0)).re
        - trR CRALP.PsiBer.num CRALP.PsiBer.dn Y| ≤ 1/10^290 := by
  have hz : 0 < (zs Y 0).re := by
    rw [zs_re]
    exact eXPos 0
  have h1 := digamma_shift (zs Y 0) hz
  have h2 := trigamma_shift (zs Y 0) hz
  refine ⟨?_, ?_, ?_⟩
  · rw [← expr_re, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans h1
  · rw [← expr_im, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans h1
  · rw [← expr_tr, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans h2

theorem cast_eA (a : ℤ) (m : ℕ) : (a:ℂ)/4 + (m:ℂ) = ((eA a m : ℝ) : ℂ) := by
  unfold eA
  push_cast
  rfl

/-- The real-argument finite expression is within 10^-290 of digamma at `a/4`. -/
theorem psiRealLink (a : ℤ) (ha : 0 < a) :
    |(Complex.digamma ((a:ℂ)/4)).re
      - (Real.log (eA a 512) - (1/eA a 512)/2
        - (∑ i ∈ range 90, ((bernoulli (2*(i+1)) : ℚ) : ℝ)/(2*((i:ℝ)+1))
            * ((1/eA a 512)*(1/eA a 512))^(i+1))
        - (∑ m ∈ range 512, 1/eA a m))| ≤ 1/10^290 := by
  have hz : 0 < ((a:ℂ)/4).re := by
    have e : (a:ℂ)/4 = ((eA a 0 : ℝ) : ℂ) := by
      have h := cast_eA a 0
      simpa using h
    rw [e, Complex.ofReal_re]
    exact eAPos ha 0
  have h1 := digamma_shift ((a:ℂ)/4) hz
  have hX : 0 ≤ eA a 512 := (eAPos ha 512).le
  have hterm : ∀ i : ℕ, (β i * (((eA a 512 : ℝ) : ℂ)⁻¹)^(2*(i+1))).re
      = ((bernoulli (2*(i+1)) : ℚ) : ℝ)/(2*((i:ℝ)+1))
          * ((1/eA a 512)*(1/eA a 512))^(i+1) := by
    intro i
    rw [beta_eq, ← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re, pow_mul, sq, one_div]
  have hsum : ∀ m : ℕ, (((a:ℂ)/4 + (m:ℂ))⁻¹).re = 1/eA a m := by
    intro m
    rw [cast_eA, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
  have h2 : ((1/2 : ℂ) * (((eA a 512 : ℝ) : ℂ))⁻¹).re = (1/eA a 512)/2 := by
    rw [show (1/2 : ℂ) = (((1/2 : ℝ)) : ℂ) by norm_num, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have e : (E 90 ((a:ℂ)/4 + ((512:ℕ):ℂ)) - ∑ m ∈ range 512, ((a:ℂ)/4 + (m:ℂ))⁻¹).re
      = Real.log (eA a 512) - (1/eA a 512)/2
        - (∑ i ∈ range 90, ((bernoulli (2*(i+1)) : ℚ) : ℝ)/(2*((i:ℝ)+1))
            * ((1/eA a 512)*(1/eA a 512))^(i+1))
        - (∑ m ∈ range 512, 1/eA a m) := by
    rw [cast_eA a 512]
    unfold E
    rw [Complex.sub_re, Complex.sub_re, Complex.sub_re, Complex.re_sum, Complex.re_sum,
      Complex.log_ofReal_re, h2, Finset.sum_congr rfl (fun i _ => hterm i),
      Finset.sum_congr rfl (fun m _ => hsum m)]
  rw [← e, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans h1

/-! ### Widening the grid boxes by the remainder -/

def widenR (b : Grid) : Grid := ⟨b.lo - 10^50, b.hi + 10^50⟩

theorem widenSound {b : Grid} {x t : ℝ} (hb : Encl b x) (h : |t - x| ≤ 1/10^290) :
    Encl (widenR b) t := by
  have e : ((10^50 : ℤ) : ℝ)/(logScale : ℝ) = 1/10^290 := by
    unfold logScale
    rw [Int.cast_pow, Int.cast_pow, Int.cast_ofNat,
      div_eq_div_iff (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)),
      one_mul, ← pow_add]
  have h' := abs_le.1 h
  unfold Encl Contains CRALP.GridTrace.val widenR at *
  dsimp only
  rw [Int.cast_sub, Int.cast_add, sub_div, add_div, e]
  exact ⟨by linarith [hb.1, h'.1], by linarith [hb.2, h'.2]⟩

/-- Any boxes enclosing the three finite expressions, widened, enclose digamma and trigamma. -/
theorem freqEncl (Y : ℝ) {re im tr : Grid}
    (hre : Encl re (reR CRALP.PsiBer.num CRALP.PsiBer.dn Y (Real.log ((2049/4)^2+Y^2)/2)))
    (him : Encl im (imR CRALP.PsiBer.num CRALP.PsiBer.dn Y (Real.arctan (Y/(2049/4)))))
    (htr : Encl tr (trR CRALP.PsiBer.num CRALP.PsiBer.dn Y)) :
    Encl (widenR re) (Complex.digamma (zs Y 0)).re ∧
      Encl (widenR im) (Complex.digamma (zs Y 0)).im ∧
      Encl (widenR tr) (deriv Complex.digamma (zs Y 0)).re := by
  have h := psiFreq Y
  exact ⟨widenSound hre h.1, widenSound him h.2.1, widenSound htr h.2.2⟩

theorem realEncl (a : ℤ) (ha : 0 < a) {re : Grid}
    (hre : Encl re (Real.log (eA a 512) - (1/eA a 512)/2
      - (∑ i ∈ range 90, ((bernoulli (2*(i+1)) : ℚ) : ℝ)/(2*((i:ℝ)+1))
          * ((1/eA a 512)*(1/eA a 512))^(i+1))
      - (∑ m ∈ range 512, 1/eA a m))) :
    Encl (widenR re) (Complex.digamma ((a:ℂ)/4)).re :=
  widenSound hre (psiRealLink a ha)

end CRALP.DigammaLink
#print axioms CRALP.DigammaLink.psiFreq
#print axioms CRALP.DigammaLink.psiRealLink
#print axioms CRALP.DigammaLink.freqEncl
#print axioms CRALP.DigammaLink.realEncl
