import GammaEntries

/-! The Gamma term against the pole function: sine-pole and pole-pole, and with them every entry
of the form. The final shapes are those of `Hb` and `Hbb` in the 046 program (122G section 2). -/

namespace CRALP.PoleGamma

open MeasureTheory Filter Set Finset CRALP.Assembly CRALP.Attachment CRALP.GammaSine
  CRALP.Coefficients CRALP.Entries CRALP.GammaEntries
open scoped Real ComplexConjugate Topology BigOperators FourierTransform

/-! ## The resolvent form of a general integrable function -/

noncomputable def resG (φ : ℝ → ℝ) (β : ℝ) : ℝ :=
  ∫ x, φ x * ∫ y, φ y * Real.exp (-β * |x - y|)

lemma FT_intG {φ : ℝ → ℝ} (hφ : Integrable φ) (r : ℝ) :
    Integrable fun u : ℝ => (φ u : ℂ) * Complex.exp (Complex.I * r * u) := by
  refine Integrable.mono' hφ.norm
    (hφ.ofReal.aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by fun_prop))) (Eventually.of_forall fun u => ?_)
  rw [norm_mul, Complex.norm_real,
    show Complex.I * r * u = ((r * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

lemma normSq_FTG (φ : ℝ → ℝ) (r : ℝ) :
    ((‖FT (φ) r‖ ^ 2 : ℝ) : ℂ)
      = ∫ p : ℝ × ℝ, ((φ p.1 * φ p.2 : ℝ) : ℂ)
          * Complex.exp (Complex.I * r * ((p.1 - p.2 : ℝ) : ℂ)) := by
  have hc : (starRingEnd ℂ) (FT (φ) r)
      = ∫ u : ℝ, (φ u : ℂ) * Complex.exp (-(Complex.I * r * u)) := by
    unfold FT
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
    congr 2; ring
  rw [Complex.ofReal_pow, ← Complex.mul_conj', hc]
  unfold FT
  rw [← integral_prod_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  rw [Complex.ofReal_mul, show Complex.I * r * ((p.1 - p.2 : ℝ) : ℂ)
      = Complex.I * r * p.1 + -(Complex.I * r * p.2) by push_cast; ring, Complex.exp_add]
  ring

lemma FT_contG {φ : ℝ → ℝ} (hφ : Integrable φ) : Continuous fun r : ℝ => ‖FT (φ) r‖ ^ 2 := by
  have h : Continuous fun r : ℝ => FT (φ) r := by
    unfold FT
    refine continuous_of_dominated (bound := fun u => ‖φ u‖)
      (fun r => (FT_intG hφ r).aestronglyMeasurable)
      (fun r => Eventually.of_forall fun u => ?_) hφ.norm
      (Eventually.of_forall fun u => by fun_prop)
    rw [norm_mul, Complex.norm_real,
      show Complex.I * r * u = ((r * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  exact (h.norm).pow 2

lemma FT_boundG {φ : ℝ → ℝ} (hφ : Integrable φ) (r : ℝ) : ‖FT (φ) r‖ ≤ ∫ u, ‖φ u‖ := by
  unfold FT
  refine norm_integral_le_of_norm_le hφ.norm
    (Eventually.of_forall fun u => le_of_eq ?_)
  rw [norm_mul, Complex.norm_real,
    show Complex.I * r * u = ((r * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

lemma lor_FT_intG {φ : ℝ → ℝ} (hφ : Integrable φ) {β : ℝ} (hβ : 0 < β) :
    Integrable fun r => lor β r * ‖FT (φ) r‖ ^ 2 := by
  refine Integrable.mono' ((lor_integrable hβ).mul_const ((∫ u, ‖φ u‖) ^ 2))
    ((lor_integrable hβ).aestronglyMeasurable.mul (FT_contG hφ).aestronglyMeasurable)
    (Eventually.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (lor_nonneg hβ r) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (FT_boundG hφ r) 2) (lor_nonneg hβ r)

lemma lor_FTG {φ : ℝ → ℝ} (hφ : Integrable φ) {β : ℝ} (hβ : 0 < β) :
    ∫ r, lor β r * ‖FT (φ) r‖ ^ 2 = 2 * π * resG φ β := by
  set F : ℝ → ℝ × ℝ → ℂ := fun r p => (lor β r : ℂ) * (((φ p.1 * φ p.2 : ℝ) : ℂ)
    * Complex.exp (Complex.I * r * ((p.1 - p.2 : ℝ) : ℂ))) with hF
  have qq : Integrable (fun p : ℝ × ℝ => φ p.1 * φ p.2) (volume.prod volume) :=
    hφ.mul_prod hφ
  have joint : Integrable (Function.uncurry F) (volume.prod (volume.prod volume)) := by
    have dom := (lor_integrable hβ).mul_prod qq.norm
    refine Integrable.mono' dom ?_ (Eventually.of_forall fun z => le_of_eq ?_)
    · have m1 : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) => (lor β z.1 : ℂ))
          (volume.prod (volume.prod volume)) :=
        (lor_integrable hβ).ofReal.aestronglyMeasurable.comp_fst
      have m2 : AEStronglyMeasurable
          (fun z : ℝ × (ℝ × ℝ) => ((φ z.2.1 * φ z.2.2 : ℝ) : ℂ))
          (volume.prod (volume.prod volume)) :=
        qq.ofReal.aestronglyMeasurable.comp_snd
      have m3 : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) =>
          Complex.exp (Complex.I * z.1 * ((z.2.1 - z.2.2 : ℝ) : ℂ)))
          (volume.prod (volume.prod volume)) :=
        Continuous.aestronglyMeasurable (by fun_prop)
      exact m1.mul (m2.mul m3)
    · simp only [Function.uncurry, hF]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        show Complex.I * z.1 * ((z.2.1 - z.2.2 : ℝ) : ℂ)
          = ((z.1 * (z.2.1 - z.2.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg (lor_nonneg hβ _)]
  have swap := integral_integral_swap joint
  have L : ∀ r, ∫ p, F r p ∂(volume.prod volume) = ((lor β r * ‖FT (φ) r‖ ^ 2 : ℝ) : ℂ) := by
    intro r
    rw [Complex.ofReal_mul, normSq_FTG, ← integral_const_mul]
    rfl
  have R : ∀ p : ℝ × ℝ, ∫ r, F r p
      = ((2 * π * (φ p.1 * φ p.2 * Real.exp (-β * |p.1 - p.2|)) : ℝ) : ℂ) := by
    intro p
    have : ∫ r, F r p = ((φ p.1 * φ p.2 : ℝ) : ℂ)
        * ∫ r : ℝ, Complex.exp (Complex.I * r * ((p.1 - p.2 : ℝ) : ℂ)) * (lor β r : ℂ) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun r => by simp only [hF]; ring)
    rw [this, lor_fourier hβ]
    push_cast; ring
  simp_rw [L, R] at swap
  rw [integral_complex_ofReal, integral_complex_ofReal, Complex.ofReal_inj] at swap
  have ei : Integrable (fun p : ℝ × ℝ =>
      φ p.1 * φ p.2 * Real.exp (-β * |p.1 - p.2|)) (volume.prod volume) := by
    refine Integrable.mono' qq.norm (qq.aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by fun_prop))) (Eventually.of_forall fun p => ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)
    have := mul_nonneg hβ.le (abs_nonneg (p.1 - p.2))
    linarith
  rw [swap, integral_const_mul]
  congr 1
  refine (integral_prod _ ei).trans ?_
  unfold resG
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => by ring)


/-! ## The Gamma term of a general function, given Plancherel from its resolvent -/

lemma bn_tendsto : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

lemma plancherelG {φ : ℝ → ℝ} (hφ : Integrable φ) (T : ℝ)
    (hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * resG φ ((n : ℝ) + 1)) atTop (𝓝 (2 * T))) :
    Integrable (fun r : ℝ => ‖FT φ r‖ ^ 2) ∧ ∫ r : ℝ, ‖FT φ r‖ ^ 2 = 2 * π * T := by
  set b : ℕ → ℝ := fun n => (n : ℝ) + 1 with hb
  have bpos : ∀ n, 0 < b n := fun n => by positivity
  set g : ℕ → ℝ → ℝ := fun n r => b n / 2 * (lor (b n) r * ‖FT φ r‖ ^ 2) with hg
  have gi : ∀ n, Integrable (g n) := fun n => (lor_FT_intG hφ (bpos n)).const_mul _
  have g0 : ∀ n r, 0 ≤ g n r := fun n r =>
    mul_nonneg (by linarith [bpos n]) (mul_nonneg (lor_nonneg (bpos n) r) (sq_nonneg _))
  have gform : ∀ n r, g n r = (1 - r ^ 2 / (b n ^ 2 + r ^ 2)) * ‖FT φ r‖ ^ 2 := by
    intro n r
    have : b n ^ 2 + r ^ 2 ≠ 0 := by have := bpos n; positivity
    simp only [hg, lor]
    field_simp
    ring
  have gmono : ∀ r : ℝ, Monotone fun n => g n r := by
    intro r n m h
    simp only [gform]
    refine mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ _) (sq_nonneg _)
    have hbm : b n ≤ b m := by simp only [hb]; exact_mod_cast Nat.succ_le_succ h
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by have := bpos n; positivity)
      (add_le_add (pow_le_pow_left₀ (bpos n).le hbm 2) le_rfl)
  have binf : Tendsto b atTop atTop := bn_tendsto
  have glim : ∀ r : ℝ, Tendsto (fun n => g n r) atTop (𝓝 (‖FT φ r‖ ^ 2)) := by
    intro r
    simp only [gform]
    have h0 : Tendsto (fun n => r ^ 2 / (b n ^ 2 + r ^ 2)) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_right _ _
        ((tendsto_pow_atTop (two_ne_zero)).comp binf)).const_div_atTop _
    simpa using (h0.const_sub 1).mul_const (‖FT φ r‖ ^ 2)
  have gint : ∀ n, ∫ r : ℝ, g n r = π * (b n * resG φ (b n)) := by
    intro n
    simp only [hg]
    rw [integral_const_mul, lor_FTG hφ (bpos n)]
    ring
  have lim : Tendsto (fun n => ∫ r : ℝ, g n r) atTop (𝓝 (2 * π * T)) := by
    simp only [gint]
    have := hlim.const_mul π
    rwa [show π * (2 * T) = 2 * π * T by ring] at this
  have T0 : 0 ≤ 2 * π * T :=
    ge_of_tendsto' lim fun n => integral_nonneg (g0 n)
  have mct : Tendsto (fun n => ∫⁻ r : ℝ, ENNReal.ofReal (g n r)) atTop
      (𝓝 (∫⁻ r : ℝ, ENNReal.ofReal (‖FT φ r‖ ^ 2))) :=
    lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (gi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      (Eventually.of_forall fun r n m h => ENNReal.ofReal_le_ofReal (gmono r h))
      (Eventually.of_forall fun r : ℝ => ENNReal.tendsto_ofReal (glim r))
  have conv : ∀ n, ∫⁻ r : ℝ, ENNReal.ofReal (g n r) = ENNReal.ofReal (∫ r : ℝ, g n r) := fun n =>
    (ofReal_integral_eq_lintegral_ofReal (gi n) (Eventually.of_forall (g0 n))).symm
  simp only [conv] at mct
  have val := tendsto_nhds_unique mct (ENNReal.tendsto_ofReal lim)
  have hm := (FT_contG hφ).aestronglyMeasurable (μ := volume)
  have hnn : 0 ≤ᵐ[volume] fun r : ℝ => ‖FT φ r‖ ^ 2 :=
    Eventually.of_forall fun r : ℝ => sq_nonneg _
  have fin : Integrable (fun r : ℝ => ‖FT φ r‖ ^ 2) := by
    refine (lintegral_ofReal_ne_top_iff_integrable hm hnn).mp ?_
    rw [val]; exact ENNReal.ofReal_ne_top
  refine ⟨fin, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm, val, ENNReal.toReal_ofReal T0]

lemma zv_zero : zv 0 = x0 := by
  unfold zv x0
  simp

theorem gamma_general {φ : ℝ → ℝ} (hφ : Integrable φ) (T : ℝ)
    (hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * resG φ ((n : ℝ) + 1)) atTop (𝓝 (2 * T)))
    (hsum : Summable (fun m => 2 * T / bm m - resG φ (bm m))) :
    (1 / (2 * π)) * ∫ r : ℝ, ‖FT φ r‖ ^ 2 * gammaBracket r
      = gammaBracket 0 * T + ∑' m, (2 * T / bm m - resG φ (bm m)) := by
  obtain ⟨P1, P2⟩ := plancherelG hφ T hlim
  set t : ℕ → ℝ → ℝ := fun m r => 2 / bm m * ‖FT φ r‖ ^ 2 - lor (bm m) r * ‖FT φ r‖ ^ 2 with ht
  have teq : ∀ m r, t m r = ‖FT φ r‖ ^ 2 * (2 * r ^ 2 / (bm m * (bm m ^ 2 + r ^ 2))) := by
    intro m r
    have h1 := (bm_pos m).ne'
    have h2 := (den_pos r m).ne'
    simp only [ht, lor]
    field_simp
    ring
  have t0 : ∀ m r, 0 ≤ t m r := by
    intro m r
    rw [teq]
    exact mul_nonneg (sq_nonneg _)
      (div_nonneg (by positivity) (mul_pos (bm_pos m) (den_pos r m)).le)
  have tsum_r : ∀ r : ℝ, HasSum (fun m => t m r) (‖FT φ r‖ ^ 2 * ((Complex.digamma (zv r)).re - (Complex.digamma x0).re)) := by
    intro r
    simp only [teq]
    exact (symbol_series r).mul_left (‖FT φ r‖ ^ 2)
  have ti : ∀ m, Integrable (t m) := fun m =>
    (P1.const_mul _).sub (lor_FT_intG hφ (bm_pos m))
  set I : ℕ → ℝ := fun m => 2 * π * (2 * T / bm m - resG φ (bm m)) with hI
  have tint : ∀ m, ∫ r : ℝ, t m r = I m := by
    intro m
    simp only [ht]
    rw [integral_sub (P1.const_mul _) (lor_FT_intG hφ (bm_pos m)), integral_const_mul,
      lor_FTG hφ (bm_pos m), P2]
    simp only [hI]
    ring
  have sI : HasSum I (2 * π * ∑' m, (2 * T / bm m - resG φ (bm m))) :=
    hsum.hasSum.mul_left (2 * π)
  have normt : ∀ m, ∫ r : ℝ, ‖t m r‖ = I m := by
    intro m
    rw [← tint]
    exact integral_congr_ae (Eventually.of_forall fun r : ℝ => Real.norm_of_nonneg (t0 m r))
  have hs := hasSum_integral_of_summable_integral_norm ti
    (by simp only [normt]; exact sI.summable)
  simp only [tint] at hs
  have tsumfun : (fun r : ℝ => ∑' m, t m r) = fun r : ℝ => ‖FT φ r‖ ^ 2 * ((Complex.digamma (zv r)).re - (Complex.digamma x0).re) :=
    funext fun r : ℝ => (tsum_r r).tsum_eq
  rw [tsumfun] at hs
  have value : ∫ r : ℝ, ‖FT φ r‖ ^ 2 * ((Complex.digamma (zv r)).re - (Complex.digamma x0).re)
      = 2 * π * ∑' m, (2 * T / bm m - resG φ (bm m)) := hs.unique sI
  have σ0 : ∀ r : ℝ, 0 ≤ ‖FT φ r‖ ^ 2 * ((Complex.digamma (zv r)).re - (Complex.digamma x0).re) := fun r : ℝ => by
    rw [← (tsum_r r).tsum_eq]; exact tsum_nonneg (fun m => t0 m r)
  have hm : AEStronglyMeasurable (fun r : ℝ => ‖FT φ r‖ ^ 2 * ((Complex.digamma (zv r)).re - (Complex.digamma x0).re)) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n r => ∑ m ∈ range n, t m r)
      (fun n => (integrable_finsetSum _ fun m _ => ti m).aestronglyMeasurable)
      (Eventually.of_forall fun r : ℝ => (tsum_r r).tendsto_sum_nat)
  have σi : Integrable (fun r : ℝ => ‖FT φ r‖ ^ 2 * ((Complex.digamma (zv r)).re - (Complex.digamma x0).re)) := by
    refine (lintegral_ofReal_ne_top_iff_integrable hm (Eventually.of_forall σ0)).mp ?_
    have e : ∀ r : ℝ, ENNReal.ofReal (‖FT φ r‖ ^ 2 * ((Complex.digamma (zv r)).re - (Complex.digamma x0).re)) = ∑' m, ENNReal.ofReal (t m r) := by
      intro r
      rw [← (tsum_r r).tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun m => t0 m r) (tsum_r r).summable]
    simp only [e]
    rw [lintegral_tsum (fun m => (ti m).aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
    have e2 : ∀ m, ∫⁻ r : ℝ, ENNReal.ofReal (t m r) = ENNReal.ofReal (I m) := by
      intro m
      rw [← tint, ofReal_integral_eq_lintegral_ofReal (ti m) (Eventually.of_forall (t0 m))]
    have I0 : ∀ m, 0 ≤ I m := fun m => by
      rw [← tint]; exact integral_nonneg (t0 m)
    simp only [e2]
    rw [← ENNReal.ofReal_tsum_of_nonneg I0 sI.summable]
    exact ENNReal.ofReal_ne_top
  have hsp : (fun r : ℝ => ‖FT φ r‖ ^ 2 * gammaBracket r)
      = fun r : ℝ => ‖FT φ r‖ ^ 2 * ((Complex.digamma (zv r)).re - (Complex.digamma x0).re) + ((Complex.digamma x0).re - Real.log π) * ‖FT φ r‖ ^ 2 := by
    funext r
    rw [gammaBracket_eq]
    ring
  have z : gammaBracket 0 = (Complex.digamma x0).re - Real.log π := by
    rw [gammaBracket_eq, zv_zero]
  rw [hsp, integral_add σi (P1.const_mul _), integral_const_mul, value, P2, z]
  have := Real.pi_ne_zero
  field_simp
  ring

/-! ## The window, the kernel and its symmetry -/

lemma win (F G : ℝ → ℝ) :
    ∫ x, (Icc (-a) a).indicator F x * G x = ∫ x in (-a)..a, F x * G x := by
  have e : (fun x => (Icc (-a) a).indicator F x * G x)
      = (Icc (-a) a).indicator (fun x => F x * G x) := by
    funext x
    by_cases h : x ∈ Icc (-a) a
    · simp only [indicator_of_mem h]
    · simp only [indicator_of_notMem h, zero_mul]
  rw [e, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [a_pos'])]

lemma kern_joint {φ ψ : ℝ → ℝ} (hφ : Integrable φ) (hψ : Integrable ψ) {β : ℝ} (hβ : 0 ≤ β) :
    Integrable (fun p : ℝ × ℝ => φ p.1 * ψ p.2 * Real.exp (-β * |p.1 - p.2|))
      (volume.prod volume) := by
  have qq : Integrable (fun p : ℝ × ℝ => φ p.1 * ψ p.2) (volume.prod volume) := hφ.mul_prod hψ
  refine Integrable.mono' qq.norm (qq.aestronglyMeasurable.mul
    (Continuous.aestronglyMeasurable (by fun_prop))) (Eventually.of_forall fun p => ?_)
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)
  have := mul_nonneg hβ (abs_nonneg (p.1 - p.2))
  linarith

lemma outer_int {φ ψ : ℝ → ℝ} (hφ : Integrable φ) (hψ : Integrable ψ) {β : ℝ} (hβ : 0 ≤ β) :
    Integrable (fun x => φ x * ∫ y, ψ y * Real.exp (-β * |x - y|)) := by
  have h := (kern_joint hφ hψ hβ).integral_prod_left
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => by ring)

lemma inner_int {ψ : ℝ → ℝ} (hψ : Integrable ψ) {β : ℝ} (hβ : 0 ≤ β) (x : ℝ) :
    Integrable (fun y => ψ y * Real.exp (-β * |x - y|)) := by
  refine Integrable.mono' hψ.norm (hψ.aestronglyMeasurable.mul
    (Continuous.aestronglyMeasurable (by fun_prop))) (Eventually.of_forall fun y => ?_)
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)
  have := mul_nonneg hβ (abs_nonneg (x - y))
  linarith

lemma kern_symm {φ ψ : ℝ → ℝ} (hφ : Integrable φ) (hψ : Integrable ψ) {β : ℝ} (hβ : 0 ≤ β) :
    ∫ x, φ x * ∫ y, ψ y * Real.exp (-β * |x - y|)
      = ∫ x, ψ x * ∫ y, φ y * Real.exp (-β * |x - y|) := by
  have joint : Integrable (Function.uncurry
      fun x y => φ x * ψ y * Real.exp (-β * |x - y|)) (volume.prod volume) :=
    kern_joint hφ hψ hβ
  have s := integral_integral_swap joint
  have l : ∀ x, ∫ y, φ x * ψ y * Real.exp (-β * |x - y|)
      = φ x * ∫ y, ψ y * Real.exp (-β * |x - y|) := by
    intro x
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  have r : ∀ y, ∫ x, φ x * ψ y * Real.exp (-β * |x - y|)
      = ψ y * ∫ x, φ x * Real.exp (-β * |y - x|) := by
    intro y
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [abs_sub_comm x y]
    ring
  simp only [l, r] at s
  exact s

lemma resG_add {φ ψ : ℝ → ℝ} (hφ : Integrable φ) (hψ : Integrable ψ) {β : ℝ} (hβ : 0 ≤ β) :
    resG (φ + ψ) β = resG φ β + resG ψ β
      + 2 * ∫ x, ψ x * ∫ y, φ y * Real.exp (-β * |x - y|) := by
  have inner : ∀ x, ∫ y, (φ + ψ) y * Real.exp (-β * |x - y|)
      = (∫ y, φ y * Real.exp (-β * |x - y|)) + ∫ y, ψ y * Real.exp (-β * |x - y|) := by
    intro x
    rw [← integral_add (inner_int hφ hβ x) (inner_int hψ hβ x)]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      simp only [Pi.add_apply]; ring)
  have i1 := outer_int hφ hφ hβ
  have i2 := outer_int hφ hψ hβ
  have i3 := outer_int hψ hφ hβ
  have i4 := outer_int hψ hψ hβ
  have e : (fun x => (φ + ψ) x * ∫ y, (φ + ψ) y * Real.exp (-β * |x - y|))
      = fun x => (φ x * (∫ y, φ y * Real.exp (-β * |x - y|))
          + φ x * ∫ y, ψ y * Real.exp (-β * |x - y|))
        + (ψ x * (∫ y, φ y * Real.exp (-β * |x - y|))
          + ψ x * ∫ y, ψ y * Real.exp (-β * |x - y|)) := by
    funext x
    rw [inner x, Pi.add_apply]
    ring
  have i12 : Integrable (fun x => φ x * (∫ y, φ y * Real.exp (-β * |x - y|))
      + φ x * ∫ y, ψ y * Real.exp (-β * |x - y|)) := i1.add i2
  have i34 : Integrable (fun x => ψ x * (∫ y, φ y * Real.exp (-β * |x - y|))
      + ψ x * ∫ y, ψ y * Real.exp (-β * |x - y|)) := i3.add i4
  unfold resG
  rw [e, integral_add i12 i34, integral_add i1 i2, integral_add i3 i4,
    kern_symm hφ hψ hβ]
  ring

/-! ## The pole function against the kernel -/

noncomputable def b0 (e : Bool) : ℝ := P e (-a)
noncomputable def b1 (e : Bool) : ℝ := P' e (-a)
noncomputable def ex (β : ℝ) : ℝ := Real.exp (-β * (2 * a))

/-- The records' `I_beta`. -/
noncomputable def Ib (e : Bool) (β : ℝ) : ℝ := ∫ x in (-a)..a, P e x * Real.exp (-β * (x + a))

lemma P_neg (e : Bool) (x : ℝ) : P e (-x) = sg e * P e x := by
  cases e <;> simp [P, sg, neg_div, Real.cosh_neg, Real.sinh_neg]

lemma Ib_reflect (e : Bool) (β : ℝ) :
    ∫ x in (-a)..a, P e x * Real.exp (-β * (a - x)) = sg e * Ib e β := by
  have h := intervalIntegral.integral_comp_neg (a := -a) (b := a)
    (fun x => P e x * Real.exp (-β * (a - x)))
  rw [neg_neg] at h
  rw [← h]
  unfold Ib
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  show P e (-x) * Real.exp (-β * (a - -x)) = sg e * (P e x * Real.exp (-β * (x + a)))
  rw [P_neg, show a - -x = x + a by ring]
  ring

lemma prim_up (e : Bool) (β : ℝ) (hq : β ^ 2 - 1/4 ≠ 0) (c x : ℝ) :
    HasDerivAt (fun y => Real.exp (β * y + c) * (β * P e y - P' e y) / (β ^ 2 - 1/4))
      (P e x * Real.exp (β * x + c)) x := by
  have l : HasDerivAt (fun y => β * y + c) β x := by
    simpa using ((hasDerivAt_id x).const_mul β).add_const c
  have d := ((l.exp).mul (((P_deriv e x).const_mul β).sub (P'_deriv e x))).div_const
    (β ^ 2 - 1/4)
  refine d.congr_deriv ?_
  rw [div_eq_iff hq]
  simp only [Pi.sub_apply]
  ring

lemma prim_down (e : Bool) (β : ℝ) (hq : β ^ 2 - 1/4 ≠ 0) (c x : ℝ) :
    HasDerivAt (fun y => -(Real.exp (-β * y + c) * (β * P e y + P' e y)) / (β ^ 2 - 1/4))
      (P e x * Real.exp (-β * x + c)) x := by
  have l : HasDerivAt (fun y => -β * y + c) (-β) x := by
    simpa using ((hasDerivAt_id x).const_mul (-β)).add_const c
  have d := (((l.exp).mul (((P_deriv e x).const_mul β).add (P'_deriv e x))).neg).div_const
    (β ^ 2 - 1/4)
  refine d.congr_deriv ?_
  rw [div_eq_iff hq]
  simp only [Pi.add_apply]
  ring

lemma int_up (e : Bool) (β : ℝ) (hq : β ^ 2 - 1/4 ≠ 0) (c u w : ℝ) :
    ∫ y in u..w, P e y * Real.exp (β * y + c)
      = Real.exp (β * w + c) * (β * P e w - P' e w) / (β ^ 2 - 1/4)
        - Real.exp (β * u + c) * (β * P e u - P' e u) / (β ^ 2 - 1/4) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => prim_up e β hq c x)
    (Continuous.intervalIntegrable ((P_cont e).mul (by fun_prop)) _ _)

lemma int_down (e : Bool) (β : ℝ) (hq : β ^ 2 - 1/4 ≠ 0) (c u w : ℝ) :
    ∫ y in u..w, P e y * Real.exp (-β * y + c)
      = -(Real.exp (-β * w + c) * (β * P e w + P' e w)) / (β ^ 2 - 1/4)
        - -(Real.exp (-β * u + c) * (β * P e u + P' e u)) / (β ^ 2 - 1/4) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => prim_down e β hq c x)
    (Continuous.intervalIntegrable ((P_cont e).mul (by fun_prop)) _ _)

lemma Ib_closed (e : Bool) (β : ℝ) (hq : β ^ 2 - 1/4 ≠ 0) :
    Ib e β = (β * b0 e + b1 e - sg e * ex β * (β * b0 e - b1 e)) / (β ^ 2 - 1/4) := by
  have f : Ib e β = ∫ y in (-a)..a, P e y * Real.exp (-β * y + -β * a) := by
    unfold Ib
    refine intervalIntegral.integral_congr fun y _ => ?_
    show P e y * Real.exp (-β * (y + a)) = P e y * Real.exp (-β * y + -β * a)
    rw [show -β * (y + a) = -β * y + -β * a by ring]
  have x0' : -β * -a + -β * a = 0 := by ring
  have x1 : -β * a + -β * a = -β * (2 * a) := by ring
  rw [f, int_down e β hq, x0', x1, Real.exp_zero, P_end, P'_end]
  unfold b0 b1 ex
  ring

/-- The kernel applied to the pole function away from the resonance. -/
lemma kernel_pole (e : Bool) (β : ℝ) (hq : β ^ 2 - 1/4 ≠ 0) (x : ℝ)
    (hx : x ∈ Icc (-a) a) :
    ∫ y in (-a)..a, P e y * Real.exp (-β * |x - y|)
      = (2 * β * P e x - (β * b0 e - b1 e)
          * (Real.exp (-β * (x + a)) + sg e * Real.exp (-β * (a - x)))) / (β ^ 2 - 1/4) := by
  have hc : Continuous fun y => P e y * Real.exp (-β * |x - y|) :=
    (P_cont e).mul (by fun_prop)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := x)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have l : ∫ y in (-a)..x, P e y * Real.exp (-β * |x - y|)
      = ∫ y in (-a)..x, P e y * Real.exp (β * y + -β * x) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hx.1] at hy
    show P e y * Real.exp (-β * |x - y|) = P e y * Real.exp (β * y + -β * x)
    rw [abs_of_nonneg (by linarith [hy.2] : 0 ≤ x - y),
      show -β * (x - y) = β * y + -β * x by ring]
  have r : ∫ y in x..a, P e y * Real.exp (-β * |x - y|)
      = ∫ y in x..a, P e y * Real.exp (-β * y + β * x) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hx.2] at hy
    show P e y * Real.exp (-β * |x - y|) = P e y * Real.exp (-β * y + β * x)
    rw [abs_of_nonpos (by linarith [hy.1] : x - y ≤ 0),
      show -β * -(x - y) = -β * y + β * x by ring]
  have z1 : β * x + -β * x = 0 := by ring
  have z2 : -β * x + β * x = 0 := by ring
  have z3 : β * -a + -β * x = -β * (x + a) := by ring
  have z4 : -β * a + β * x = -β * (a - x) := by ring
  rw [l, r, int_up e β hq, int_down e β hq, z1, z2, z3, z4, Real.exp_zero, P_end, P'_end]
  unfold b0 b1
  ring

lemma pole_integrable (e : Bool) : Integrable (poleFn e) := by
  rw [pole_ind]
  exact ((P_cont e).continuousOn.integrableOn_Icc).integrable_indicator measurableSet_Icc

lemma mode_integrable (j : ℕ) : Integrable (mode j) := by
  rw [← q_one j]
  exact q_integrable _ _

/-- Pairing anything against the kernel applied to a windowed function. -/
lemma kern_window (F G : ℝ → ℝ) (β : ℝ) :
    ∫ x, (Icc (-a) a).indicator F x
        * ∫ y, (Icc (-a) a).indicator G y * Real.exp (-β * |x - y|)
      = ∫ x in (-a)..a, F x * ∫ y in (-a)..a, G y * Real.exp (-β * |x - y|) := by
  rw [win]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [win]

/-- `<b, K b>` away from the resonance. -/
lemma resP (e : Bool) (β : ℝ) (hq : β ^ 2 - 1/4 ≠ 0) :
    resG (poleFn e) β
      = (2 * β * (Real.sinh a + sg e * a) - 2 * (β * b0 e - b1 e) * Ib e β)
          / (β ^ 2 - 1/4) := by
  have mass : ∫ x in (-a)..a, P e x * P e x = Real.sinh a + sg e * a := by
    rw [← pole_mass e, ← win (P e) (P e), pole_ind]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    by_cases h : x ∈ Icc (-a) a
    · simp only [indicator_of_mem h, sq]
    · simp only [indicator_of_notMem h, zero_mul, zero_pow two_ne_zero]
  have step : resG (poleFn e) β = ∫ x in (-a)..a,
      (2 * β * (P e x * P e x)
        - (β * b0 e - b1 e) * (P e x * Real.exp (-β * (x + a))
          + sg e * (P e x * Real.exp (-β * (a - x))))) / (β ^ 2 - 1/4) := by
    unfold resG
    rw [pole_ind, kern_window]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith [a_pos'])] at hx
    simp only
    rw [kernel_pole e β hq x hx]
    ring
  have c1 : Continuous fun x => 2 * β * (P e x * P e x) :=
    continuous_const.mul ((P_cont e).mul (P_cont e))
  have c2 : Continuous fun x => P e x * Real.exp (-β * (x + a)) :=
    (P_cont e).mul (by fun_prop)
  have c3 : Continuous fun x => sg e * (P e x * Real.exp (-β * (a - x))) :=
    continuous_const.mul ((P_cont e).mul (by fun_prop))
  have i1 : IntervalIntegrable (fun x => 2 * β * (P e x * P e x)) volume (-a) a :=
    c1.intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => (β * b0 e - b1 e) * (P e x * Real.exp (-β * (x + a))
      + sg e * (P e x * Real.exp (-β * (a - x))))) volume (-a) a :=
    (continuous_const.mul (c2.add c3)).intervalIntegrable _ _
  rw [step, intervalIntegral.integral_div, intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (c2.intervalIntegrable _ _) (c3.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, Ib_reflect, mass]
  have s := sg_sq e
  unfold Ib
  congr 1
  linear_combination (-(β * b0 e - b1 e)
    * ∫ x in (-a)..a, P e x * Real.exp (-β * (x + a))) * s

/-! ## The sine mode against the kernel -/

lemma kernel_mode (j : ℕ) (β : ℝ) (hβ : 0 < β) (x : ℝ) (hx : x ∈ Icc (-a) a) :
    ∫ y, mode j y * Real.exp (-β * |x - y|)
      = (2 * β / (β ^ 2 + v j ^ 2) * Real.sin (v j * (x + a))
          + v j / (β ^ 2 + v j ^ 2) * (Real.exp (-β * (x + a))
            - (-1) ^ j * Real.exp (-β * (a - x)))) / Real.sqrt a := by
  have e1 : ∫ y, mode j y * Real.exp (-β * |x - y|)
      = ∫ y in (-a)..a, Real.sin (v j * (y + a))
          * Real.exp (-β * |x + a - (y + a)|) / Real.sqrt a := by
    rw [mode_ind, win]
    refine intervalIntegral.integral_congr fun y _ => ?_
    show Real.sin (v j * (y + a)) / Real.sqrt a * Real.exp (-β * |x - y|) = _
    rw [show x + a - (y + a) = x - y by ring]
    ring
  rw [e1, shift (fun s => Real.sin (v j * s) * Real.exp (-β * |x + a - s|) / Real.sqrt a),
    intervalIntegral.integral_div,
    conv_sine hβ (by linarith [hx.1]) (by linarith [hx.2]) (sin_v j), cos_v,
    show 2 * a - (x + a) = a - x by ring]

/-- `<b, K e_j>`. -/
lemma crossP (e : Bool) (j : ℕ) (hej : -((-1 : ℝ) ^ j) = sg e) (β : ℝ) (hβ : 0 < β) :
    ∫ x, poleFn e x * ∫ y, mode j y * Real.exp (-β * |x - y|)
      = 2 * β / (β ^ 2 + v j ^ 2) * cm e j
        + 2 * v j * Ib e β / ((β ^ 2 + v j ^ 2) * Real.sqrt a) := by
  have mom : ∫ x in (-a)..a, P e x * (Real.sin (v j * (x + a)) / Real.sqrt a) = cm e j := by
    unfold cm
    rw [← pole_moment e j hej, ← win (P e), pole_ind]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    by_cases h : x ∈ Icc (-a) a
    · rw [mode_ind, indicator_of_mem h, indicator_of_mem h, mul_comm]
    · rw [mode_ind, indicator_of_notMem h, indicator_of_notMem h, zero_mul, zero_mul]
  have step : ∫ x, poleFn e x * ∫ y, mode j y * Real.exp (-β * |x - y|)
      = ∫ x in (-a)..a,
        (2 * β / (β ^ 2 + v j ^ 2) * (P e x * (Real.sin (v j * (x + a)) / Real.sqrt a))
          + v j / (β ^ 2 + v j ^ 2) / Real.sqrt a * (P e x * Real.exp (-β * (x + a))
            + sg e * (P e x * Real.exp (-β * (a - x))))) := by
    rw [pole_ind, win]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith [a_pos'])] at hx
    simp only
    rw [kernel_mode j β hβ x hx, ← hej]
    ring
  have c1 : Continuous fun x => 2 * β / (β ^ 2 + v j ^ 2)
      * (P e x * (Real.sin (v j * (x + a)) / Real.sqrt a)) :=
    continuous_const.mul ((P_cont e).mul (by fun_prop))
  have c2 : Continuous fun x => P e x * Real.exp (-β * (x + a)) :=
    (P_cont e).mul (by fun_prop)
  have c3 : Continuous fun x => sg e * (P e x * Real.exp (-β * (a - x))) :=
    continuous_const.mul ((P_cont e).mul (by fun_prop))
  have i2 : IntervalIntegrable (fun x => v j / (β ^ 2 + v j ^ 2) / Real.sqrt a
      * (P e x * Real.exp (-β * (x + a))
        + sg e * (P e x * Real.exp (-β * (a - x))))) volume (-a) a :=
    (continuous_const.mul (c2.add c3)).intervalIntegrable _ _
  rw [step, intervalIntegral.integral_add (c1.intervalIntegrable _ _) i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (c2.intervalIntegrable _ _) (c3.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, Ib_reflect, mom]
  have s := sg_sq e
  unfold Ib
  generalize (∫ x in (-a)..a, P e x * Real.exp (-β * (x + a))) = J
  generalize β ^ 2 + v j ^ 2 = D
  generalize Real.sqrt a = ρ
  linear_combination (v j / D / ρ * J) * s

lemma resM (j : ℕ) (hj : 1 ≤ j) (β : ℝ) (hβ : 0 < β) :
    resG (mode j) β = 2 * β / (β ^ 2 + v j ^ 2)
      + bdry {j} (fun _ => 1) ((-1) ^ j) β := by
  have h : res {j} (fun _ => 1) β = resG (mode j) β := by
    unfold res resG
    rw [q_one]
  have r := res_eq {j} (fun _ => (1:ℝ))
    (fun k hk => by rw [Finset.mem_singleton.mp hk]; exact hj)
    (ε := (-1) ^ j) (fun k hk => by rw [Finset.mem_singleton.mp hk]) (sign_sq j) hβ
  rw [← h, r]
  unfold bulk
  rw [Finset.sum_singleton, one_pow, one_mul]

/-! ## Limits and summability -/

lemma inv_bn : Tendsto (fun n : ℕ => (((n : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
  bn_tendsto.inv_tendsto_atTop

lemma ratio_lim (w : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + w ^ 2)))
      atTop (𝓝 2) := by
  have e : ∀ n : ℕ, ((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + w ^ 2))
      = 2 / (1 + (w * (((n : ℝ) + 1))⁻¹) ^ 2) := by
    intro n
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : ((n : ℝ) + 1) ^ 2 + w ^ 2 ≠ 0 := by positivity
    field_simp
  have l : Tendsto (fun n : ℕ => 2 / (1 + (w * (((n : ℝ) + 1))⁻¹) ^ 2)) atTop
      (𝓝 (2 / (1 + (w * 0) ^ 2))) :=
    Tendsto.div tendsto_const_nhds (((inv_bn.const_mul w).pow 2).const_add 1) (by norm_num)
  rw [mul_zero, zero_pow two_ne_zero, add_zero, div_one] at l
  exact l.congr fun n => (e n).symm

lemma ex_le {β : ℝ} (hβ : 0 ≤ β) : |ex β| ≤ 1 := by
  unfold ex
  rw [abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_one_iff.mpr ?_
  have := mul_nonneg hβ (mul_pos two_pos a_pos').le
  linarith

/-- `I_beta` tends to zero. -/
lemma Ib_lim (e : Bool) : Tendsto (fun n : ℕ => Ib e ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have bound : ∀ n : ℕ, ‖Ib e ((n : ℝ) + 1)‖
      ≤ 4 * (|b0 e| + |b1 e|) * (((n : ℝ) + 1))⁻¹ := by
    intro n
    set β : ℝ := (n : ℝ) + 1 with hβ
    have h1 : 1 ≤ β := by rw [hβ]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have β0 : 0 < β := by linarith
    have q0 : 0 < β ^ 2 - 1/4 := by nlinarith
    rw [Ib_closed e β q0.ne', Real.norm_eq_abs, abs_div, abs_of_pos q0]
    have s : |sg e| = 1 := by cases e <;> simp [sg]
    have u : |β * b0 e + b1 e| ≤ β * (|b0 e| + |b1 e|) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos β0]
      nlinarith [abs_nonneg (b1 e)]
    have w : |β * b0 e - b1 e| ≤ β * (|b0 e| + |b1 e|) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos β0]
      nlinarith [abs_nonneg (b1 e)]
    have t : |sg e * ex β * (β * b0 e - b1 e)| ≤ β * (|b0 e| + |b1 e|) := by
      rw [abs_mul, abs_mul, s, one_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (ex_le β0.le)).trans w
    have num : |β * b0 e + b1 e - sg e * ex β * (β * b0 e - b1 e)|
        ≤ 2 * β * (|b0 e| + |b1 e|) :=
      (abs_sub _ _).trans (by linarith)
    have M : 0 ≤ |b0 e| + |b1 e| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [div_le_iff₀ q0]
    refine num.trans ?_
    have k : 2 * β ≤ 4 * β⁻¹ * (β ^ 2 - 1/4) := by
      have e2 : 4 * β⁻¹ * (β ^ 2 - 1/4) = 4 * β - β⁻¹ := by
        field_simp
      rw [e2]
      have : β⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
      linarith
    calc 2 * β * (|b0 e| + |b1 e|)
        ≤ 4 * β⁻¹ * (β ^ 2 - 1/4) * (|b0 e| + |b1 e|) := mul_le_mul_of_nonneg_right k M
      _ = 4 * (|b0 e| + |b1 e|) * β⁻¹ * (β ^ 2 - 1/4) := by ring
  refine squeeze_zero_norm bound ?_
  simpa using inv_bn.const_mul (4 * (|b0 e| + |b1 e|))

noncomputable def Bm (e : Bool) : ℝ := Real.sinh a + sg e * a

lemma lim_pole (e : Bool) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * resG (poleFn e) ((n : ℝ) + 1)) atTop
      (𝓝 (2 * Bm e)) := by
  have key : ∀ n : ℕ, 1 ≤ n → ((n : ℝ) + 1) * resG (poleFn e) ((n : ℝ) + 1)
      = (2 * Bm e - 2 * (b0 e - b1 e * (((n : ℝ) + 1))⁻¹) * Ib e ((n : ℝ) + 1))
          / (1 - 1/4 * ((((n : ℝ) + 1))⁻¹) ^ 2) := by
    intro n hn
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have β0 : (n : ℝ) + 1 ≠ 0 := by positivity
    have q0 : ((n : ℝ) + 1) ^ 2 - 1/4 ≠ 0 := by
      have : 0 < ((n : ℝ) + 1) ^ 2 - 1/4 := by nlinarith
      exact this.ne'
    have q1 : 1 - 1/4 * ((((n : ℝ) + 1))⁻¹) ^ 2
        = (((n : ℝ) + 1) ^ 2 - 1/4) / ((n : ℝ) + 1) ^ 2 := by
      field_simp
    rw [resP e _ q0, q1]
    unfold Bm
    field_simp
    try ring
  have l : Tendsto (fun n : ℕ =>
      (2 * Bm e - 2 * (b0 e - b1 e * (((n : ℝ) + 1))⁻¹) * Ib e ((n : ℝ) + 1))
        / (1 - 1/4 * ((((n : ℝ) + 1))⁻¹) ^ 2)) atTop
      (𝓝 ((2 * Bm e - 2 * (b0 e - b1 e * 0) * 0) / (1 - 1/4 * 0 ^ 2))) :=
    Tendsto.div
      (tendsto_const_nhds.sub ((((inv_bn.const_mul (b1 e)).const_sub (b0 e)).const_mul 2).mul
        (Ib_lim e)))
      (((inv_bn.pow 2).const_mul (1/4)).const_sub 1) (by norm_num)
  have e0 : (2 * Bm e - 2 * (b0 e - b1 e * 0) * 0) / (1 - 1/4 * 0 ^ 2) = 2 * Bm e := by
    norm_num
  rw [e0] at l
  refine l.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (key n hn).symm

lemma lim_mode (j : ℕ) (hj : 1 ≤ j) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * resG (mode j) ((n : ℝ) + 1)) atTop (𝓝 (2 * 1)) := by
  have l2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)
      * bdry {j} (fun _ => 1) ((-1) ^ j) ((n : ℝ) + 1)) atTop (𝓝 0) := by
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (∑ k ∈ ({j} : Finset ℕ), |(1:ℝ)| * v k) ^ 2 := ⟨_, rfl⟩
    have M0 : 0 ≤ M := by rw [hM]; exact sq_nonneg _
    have hbound : ∀ n : ℕ, ‖((n : ℝ) + 1) * bdry {j} (fun _ => 1) ((-1) ^ j) ((n : ℝ) + 1)‖
        ≤ 4 / a * M * (((n : ℝ) + 1))⁻¹ := by
      intro n
      have bp : (0:ℝ) < (n : ℝ) + 1 := by positivity
      have h1 : (1:ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h := mul_le_mul_of_nonneg_left
        (bdry_bound {j} (fun _ => (1:ℝ)) (sign_sq j) bp) bp.le
      rw [← hM] at h
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos bp]
      refine h.trans ?_
      have e : ((n : ℝ) + 1) * (4 / a * (M / ((n : ℝ) + 1) ^ 4))
          = 4 / a * M * (((n : ℝ) + 1) ^ 3)⁻¹ := by
        have := bp.ne'
        field_simp
      rw [e]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ bp ?_)
        (mul_nonneg (div_nonneg (by norm_num) a_pos'.le) M0)
      exact le_self_pow₀ h1 (by norm_num)
    refine squeeze_zero_norm hbound ?_
    simpa using inv_bn.const_mul (4 / a * M)
  have l := (ratio_lim (v j)).add l2
  rw [add_zero] at l
  rw [mul_one]
  refine l.congr fun n => ?_
  rw [resM j hj _ (by positivity : (0:ℝ) < (n : ℝ) + 1)]
  ring

lemma lim_cross (e : Bool) (j : ℕ) (hej : -((-1 : ℝ) ^ j) = sg e) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1)
        * ∫ x, poleFn e x * ∫ y, mode j y * Real.exp (-((n : ℝ) + 1) * |x - y|)) atTop
      (𝓝 (2 * cm e j)) := by
  have l1 := (ratio_lim (v j)).mul_const (cm e j)
  have l2 : Tendsto (fun n : ℕ => (((n : ℝ) + 1)
      * (2 * ((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + v j ^ 2)))
        * (v j / Real.sqrt a * ((((n : ℝ) + 1))⁻¹ * Ib e ((n : ℝ) + 1)))) atTop
      (𝓝 (2 * (v j / Real.sqrt a * (0 * 0)))) :=
    (ratio_lim (v j)).mul ((inv_bn.mul (Ib_lim e)).const_mul _)
  have l := l1.add l2
  have e0 : 2 * cm e j + 2 * (v j / Real.sqrt a * (0 * 0)) = 2 * cm e j := by ring
  rw [e0] at l
  refine l.congr fun n => ?_
  have bp : (0:ℝ) < (n : ℝ) + 1 := by positivity
  have h1 := bp.ne'
  have h2 : ((n : ℝ) + 1) ^ 2 + v j ^ 2 ≠ 0 := by positivity
  have h3 : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr a_pos').ne'
  rw [crossP e j hej _ bp]
  field_simp

/-! ## The constant series -/

noncomputable def S1c : ℝ := 1 - Real.log 2
noncomputable def S2c : ℝ := 2 * psiR (5/4) - psiR 1 - psiR (3/2)
noncomputable def S4c : ℝ := π ^ 2 / 6 - 1 - 2 * (1 - Real.log 2)

lemma bm_big (n : ℕ) : 5/2 ≤ bm (n+1) := by
  have : (0:ℝ) ≤ n := Nat.cast_nonneg n
  unfold bm
  push_cast
  linarith

lemma q_big (n : ℕ) : 6 ≤ bm (n+1) ^ 2 - 1/4 := by
  nlinarith [bm_big n]

/-- The records' `EC_m`, for `m = n+1`. -/
noncomputable def ec (e : Bool) (n : ℕ) : ℝ :=
  sg e * ex (bm (n+1)) * (bm (n+1) * b0 e - b1 e) / (bm (n+1) ^ 2 - 1/4)

/-- The exponentially small part of the pole-pole sum. -/
noncomputable def gpp (e : Bool) (n : ℕ) : ℝ :=
  ex (bm (n+1)) * (bm (n+1) * b0 e - b1 e) ^ 2 / (bm (n+1) ^ 2 - 1/4) ^ 2

lemma gpp_summable (e : Bool) : Summable (gpp e) := by
  have q0 : ∀ n, 0 < bm (n+1) ^ 2 - 1/4 := fun n => by linarith [q_big n]
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    (f1_summable.mul_left (3 * b0 e ^ 2 + b1 e ^ 2))
  · unfold gpp ex
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (sq_nonneg _)
  · have hb := bm_big n
    have β0 : 0 ≤ bm (n+1) := by linarith
    have x1 : ex (bm (n+1)) ≤ 1 := (le_abs_self _).trans (ex_le β0)
    have num : (bm (n+1) * b0 e - b1 e) ^ 2
        ≤ (3 * b0 e ^ 2 + b1 e ^ 2) * (bm (n+1) ^ 2 - 1/4) := by
      have s : (bm (n+1) * b0 e - b1 e) ^ 2
          ≤ 2 * bm (n+1) ^ 2 * b0 e ^ 2 + 2 * b1 e ^ 2 := by
        nlinarith [sq_nonneg (bm (n+1) * b0 e + b1 e)]
      have u : 2 * bm (n+1) ^ 2 * b0 e ^ 2 ≤ 3 * (bm (n+1) ^ 2 - 1/4) * b0 e ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith [q_big n]) (sq_nonneg _)
      have w : 2 * b1 e ^ 2 ≤ (bm (n+1) ^ 2 - 1/4) * b1 e ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [q_big n]) (sq_nonneg _)
      nlinarith
    have step : gpp e n ≤ (3 * b0 e ^ 2 + b1 e ^ 2) * (bm (n+1) ^ 2 - 1/4)
        / (bm (n+1) ^ 2 - 1/4) ^ 2 := by
      unfold gpp
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      exact (mul_le_of_le_one_left (sq_nonneg _) x1).trans num
    refine step.trans (le_of_eq ?_)
    unfold f1
    have := (q0 n).ne'
    field_simp

lemma ec_bound (e : Bool) (n : ℕ) : |ec e n| ≤ |b0 e| + |b1 e| := by
  have hb := bm_big n
  have β0 : 0 < bm (n+1) := by linarith
  have q0 : 0 < bm (n+1) ^ 2 - 1/4 := by linarith [q_big n]
  have s : |sg e| = 1 := by cases e <;> simp [sg]
  unfold ec
  rw [abs_div, abs_of_pos q0, div_le_iff₀ q0, abs_mul, abs_mul, s, one_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (ex_le β0.le)).trans ?_
  have w : |bm (n+1) * b0 e - b1 e| ≤ bm (n+1) * |b0 e| + |b1 e| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos β0]
  have k1 : bm (n+1) ≤ bm (n+1) ^ 2 - 1/4 := by nlinarith
  have k2 : 1 ≤ bm (n+1) ^ 2 - 1/4 := by linarith [q_big n]
  nlinarith [mul_le_mul_of_nonneg_right k1 (abs_nonneg (b0 e)),
    mul_le_mul_of_nonneg_right k2 (abs_nonneg (b1 e))]

lemma ec_summable (e : Bool) (w : ℝ) :
    Summable (fun n => ec e n / (bm (n+1) ^ 2 + w ^ 2)) := by
  have base : Summable (fun n : ℕ => 1 / bm (n+1) ^ 2) :=
    (summable_nat_add_iff 1).2 summable_bm
  refine Summable.of_norm_bounded (base.mul_left (|b0 e| + |b1 e|)) (fun n => ?_)
  have d := den_pos w (n+1)
  have p : 0 < bm (n+1) ^ 2 := pow_pos (bm_pos _) 2
  rw [Real.norm_eq_abs, abs_div, abs_of_pos d, mul_one_div]
  exact div_le_div₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) (ec_bound e n) p
    (le_add_of_nonneg_right (sq_nonneg w))

/-! ## The two series over `m` -/

/-- `<b, K b>` at the resonance `beta = 1/2`: the records' `kk`. -/
noncomputable def Kh (e : Bool) : ℝ :=
  2 * ((Real.exp (-a/2) / 2) ^ 2 * (Real.exp (2*a) - 1 - 2*a)
    + (Real.exp (-a/2) / 2) * (sg e * Real.exp (a/2) / 2)
        * ((2*a) ^ 2 / 2 + 2*a - 1 + Real.exp (-(2*a)))
    + (sg e * Real.exp (a/2) / 2) ^ 2 * (1 - (2*a + 1) * Real.exp (-(2*a))))

/-- The pole-pole sum over `m >= 1`: the records' `jtail`. -/
noncomputable def jtail (e : Bool) : ℝ :=
  -(Bm e) / 2 * S2c + 2 * b0 e ^ 2 * S1c + 2 * (b0 e ^ 2 / 4 - b1 e ^ 2) * S4c
    - 2 * sg e * ∑' n, gpp e n

lemma alg_pp (B s x y z β Q : ℝ) (β0 : β ≠ 0) (q0 : Q ≠ 0) (hQ : Q = β ^ 2 - 1/4) :
    2 * B / β - (2 * β * B - 2 * (β * y - z) * ((β * y + z - s * x * (β * y - z)) / Q)) / Q
      = -B / 2 * (1 / (β * Q)) + 2 * y ^ 2 * (1 / Q)
        + 2 * (y ^ 2 / 4 - z ^ 2) * (1 / Q) ^ 2 - 2 * s * (x * (β * y - z) ^ 2 / Q ^ 2) := by
  field_simp
  subst hQ
  ring

lemma pole_term_m (e : Bool) (n : ℕ) :
    2 * Bm e / bm (n+1) - resG (poleFn e) (bm (n+1))
      = -(Bm e) / 2 * f2 n + 2 * b0 e ^ 2 * f1 n
        + 2 * (b0 e ^ 2 / 4 - b1 e ^ 2) * f1 n ^ 2 - 2 * sg e * gpp e n := by
  have β0 : bm (n+1) ≠ 0 := (bm_pos _).ne'
  have q0 : bm (n+1) ^ 2 - 1/4 ≠ 0 := by
    have : 0 < bm (n+1) ^ 2 - 1/4 := by linarith [q_big n]
    exact this.ne'
  rw [resP e _ q0, Ib_closed e _ q0]
  unfold Bm f1 f2 gpp
  exact alg_pp (Real.sinh a + sg e * a) (sg e) (ex (bm (n+1))) (b0 e) (b1 e) (bm (n+1)) _
    β0 q0 rfl

lemma pole_tail (e : Bool) :
    HasSum (fun n => 2 * Bm e / bm (n+1) - resG (poleFn e) (bm (n+1))) (jtail e) := by
  have h1 : HasSum f1 S1c := S1_eq
  have h2 : HasSum f2 S2c := S2_eq
  have h4 : HasSum (fun n => f1 n ^ 2) S4c := S4_eq
  have h := (((h2.mul_left (-(Bm e) / 2)).add (h1.mul_left (2 * b0 e ^ 2))).add
    (h4.mul_left (2 * (b0 e ^ 2 / 4 - b1 e ^ 2)))).sub
    ((gpp_summable e).hasSum.mul_left (2 * sg e))
  exact h.congr_fun fun n => pole_term_m e n

lemma bm_zero : bm 0 = 1/2 := by
  unfold bm
  simp

lemma P_exp (e : Bool) (x : ℝ) :
    P e x = Real.exp (-a/2) / 2 * Real.exp ((x + a)/2)
      + sg e * Real.exp (a/2) / 2 * Real.exp (-((x + a)/2)) := by
  have h1 : Real.exp (-a/2) * Real.exp ((x + a)/2) = Real.exp (x/2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (a/2) * Real.exp (-((x + a)/2)) = Real.exp (-(x/2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e1 : Real.exp (-a/2) / 2 * Real.exp ((x + a)/2) = Real.exp (x/2) / 2 := by
    rw [← h1]; ring
  have e2 : sg e * Real.exp (a/2) / 2 * Real.exp (-((x + a)/2))
      = sg e * (Real.exp (-(x/2)) / 2) := by
    rw [← h2]; ring
  rw [e1, e2]
  cases e
  · simp only [P, sg, Bool.false_eq_true, if_false]
    rw [Real.sinh_eq]
    ring
  · simp only [P, sg, if_true]
    rw [Real.cosh_eq]
    ring

lemma resP_half (e : Bool) : resG (poleFn e) (1/2) = Kh e := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = Real.exp (-a/2) / 2 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = sg e * Real.exp (a/2) / 2 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 2 * a := ⟨_, rfl⟩
  have L0 : 0 ≤ L := by rw [hL]; linarith [a_pos']
  obtain ⟨b, hb⟩ : ∃ b : ℝ → ℝ, b = fun t => p * Real.exp (t/2) + m * Real.exp (-(t/2)) :=
    ⟨_, rfl⟩
  have bc : Continuous b := by rw [hb]; fun_prop
  have Pb : ∀ x, P e x = b (x + a) := by
    intro x
    rw [P_exp, hb, hp, hm]
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun t =>
      Real.exp (-(t/2)) * (p * (Real.exp t - 1) + m * t)
        + Real.exp (t/2) * (p * (L - t) + m * (Real.exp (-t) - Real.exp (-L))) := ⟨_, rfl⟩
  have inner : ∀ x ∈ Icc (-a) a,
      ∫ y in (-a)..a, P e y * Real.exp (-(1/2) * |x - y|) = G (x + a) := by
    intro x hx
    have t0 : 0 ≤ x + a := by linarith [hx.1]
    have tL : x + a ≤ L := by rw [hL]; linarith [hx.2]
    have e1 : ∫ y in (-a)..a, P e y * Real.exp (-(1/2) * |x - y|)
        = ∫ y in (-a)..a, b (y + a) * Real.exp (-(1/2) * |x + a - (y + a)|) := by
      refine intervalIntegral.integral_congr fun y _ => ?_
      show P e y * Real.exp (-(1/2) * |x - y|) = _
      rw [Pb, show x + a - (y + a) = x - y by ring]
    rw [e1, shift (fun s => b s * Real.exp (-(1/2) * |x + a - s|)), ← hL]
    generalize x + a = t at t0 tL ⊢
    have hc : Continuous fun s => b s * Real.exp (-(1/2) * |t - s|) := bc.mul (by fun_prop)
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := t)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have l : ∫ s in (0:ℝ)..t, b s * Real.exp (-(1/2) * |t - s|)
        = Real.exp (-(t/2)) * (p * (Real.exp t - 1) + m * t) := by
      have c : ∫ s in (0:ℝ)..t, b s * Real.exp (-(1/2) * |t - s|)
          = ∫ s in (0:ℝ)..t, Real.exp (-(t/2)) * (p * Real.exp s + m) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le t0] at hs
        show b s * Real.exp (-(1/2) * |t - s|) = Real.exp (-(t/2)) * (p * Real.exp s + m)
        have k1 : Real.exp (s/2) * Real.exp (-(1/2) * (t - s))
            = Real.exp (-(t/2)) * Real.exp s := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have k2 : Real.exp (-(s/2)) * Real.exp (-(1/2) * (t - s)) = Real.exp (-(t/2)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [abs_of_nonneg (by linarith [hs.2] : 0 ≤ t - s), hb]
        linear_combination p * k1 + m * k2
      have i : IntervalIntegrable (fun s => p * Real.exp s) volume 0 t :=
        (by fun_prop : Continuous fun s => p * Real.exp s).intervalIntegrable _ _
      rw [c, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add i intervalIntegrable_const,
        intervalIntegral.integral_const_mul, integral_exp, intervalIntegral.integral_const,
        Real.exp_zero, smul_eq_mul, sub_zero]
      ring
    have r : ∫ s in t..L, b s * Real.exp (-(1/2) * |t - s|)
        = Real.exp (t/2) * (p * (L - t) + m * (Real.exp (-t) - Real.exp (-L))) := by
      have c : ∫ s in t..L, b s * Real.exp (-(1/2) * |t - s|)
          = ∫ s in t..L, Real.exp (t/2) * (p + m * Real.exp (-s)) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le tL] at hs
        show b s * Real.exp (-(1/2) * |t - s|) = Real.exp (t/2) * (p + m * Real.exp (-s))
        have k1 : Real.exp (s/2) * Real.exp (-(1/2) * -(t - s)) = Real.exp (t/2) := by
          rw [← Real.exp_add]; congr 1; ring
        have k2 : Real.exp (-(s/2)) * Real.exp (-(1/2) * -(t - s))
            = Real.exp (t/2) * Real.exp (-s) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [abs_of_nonpos (by linarith [hs.1] : t - s ≤ 0), hb]
        linear_combination p * k1 + m * k2
      have i : IntervalIntegrable (fun s => m * Real.exp (-s)) volume t L :=
        (by fun_prop : Continuous fun s => m * Real.exp (-s)).intervalIntegrable _ _
      have ie : ∫ s in t..L, Real.exp (-s) = Real.exp (-t) - Real.exp (-L) := by
        rw [intervalIntegral.integral_comp_neg (fun s => Real.exp s), integral_exp]
      rw [c, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add intervalIntegrable_const i,
        intervalIntegral.integral_const_mul, ie, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [l, r, hG]
  have outer : resG (poleFn e) (1/2) = ∫ t in (0:ℝ)..L, b t * G t := by
    unfold resG
    rw [pole_ind, kern_window, hL, ← shift (fun t => b t * G t)]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith [a_pos'])] at hx
    show P e x * _ = b (x + a) * G (x + a)
    rw [inner x hx, Pb]
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun t =>
      p * Real.exp t * (p * (2 + L - t) - m * Real.exp (-L))
        + t * (p * m * (2 + L) - p ^ 2 - m ^ 2 * Real.exp (-L))
        - m * Real.exp (-t) * (m * (2 + t) - p) := ⟨_, rfl⟩
  have hd : ∀ t ∈ uIcc (0:ℝ) L, HasDerivAt F (b t * G t) t := by
    intro t _
    rw [hF]
    have d1 : HasDerivAt (fun s => p * Real.exp s) (p * Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_mul p
    have d2 : HasDerivAt (fun s => p * (2 + L - s) - m * Real.exp (-L)) (p * -1) t :=
      (((hasDerivAt_id t).const_sub (2 + L)).const_mul p).sub_const _
    have d3 : HasDerivAt (fun s => s * (p * m * (2 + L) - p ^ 2 - m ^ 2 * Real.exp (-L)))
        (1 * (p * m * (2 + L) - p ^ 2 - m ^ 2 * Real.exp (-L))) t :=
      (hasDerivAt_id t).mul_const _
    have d4 : HasDerivAt (fun s => m * Real.exp (-s)) (m * (Real.exp (-t) * -1)) t :=
      ((hasDerivAt_neg t).exp).const_mul m
    have d5 : HasDerivAt (fun s => m * (2 + s) - p) (m * 1) t :=
      (((hasDerivAt_id t).const_add 2).const_mul m).sub_const p
    have d := ((d1.mul d2).add d3).sub (d4.mul d5)
    refine d.congr_deriv ?_
    have E1 : Real.exp t = Real.exp (t/2) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have E2 : Real.exp (-t) = (Real.exp (t/2))⁻¹ ^ 2 := by
      rw [← Real.exp_neg, sq, ← Real.exp_add]; congr 1; ring
    have E3 : Real.exp (-(t/2)) = (Real.exp (t/2))⁻¹ := Real.exp_neg _
    have y0 : Real.exp (t/2) ≠ 0 := (Real.exp_pos _).ne'
    simp only [hb, hG]
    rw [E1, E2, E3]
    generalize Real.exp (t/2) = y at y0 ⊢
    generalize Real.exp (-L) = z
    field_simp
    ring
  have Gc : Continuous G := by rw [hG]; fun_prop
  rw [outer, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((bc.mul Gc).intervalIntegrable _ _), hF]
  have K : Kh e = 2 * (p ^ 2 * (Real.exp L - 1 - L)
      + p * m * (L ^ 2 / 2 + L - 1 + Real.exp (-L))
      + m ^ 2 * (1 - (L + 1) * Real.exp (-L))) := by
    unfold Kh
    rw [← hp, ← hm, ← hL]
  rw [K]
  have E : Real.exp (-L) = (Real.exp L)⁻¹ := Real.exp_neg _
  have y0 : Real.exp L ≠ 0 := (Real.exp_pos _).ne'
  simp only [Real.exp_zero, neg_zero]
  rw [E]
  generalize Real.exp L = y at y0 ⊢
  field_simp
  ring

/-! ## The pole-pole Gamma entry -/

lemma pole_summable (e : Bool) :
    Summable (fun m => 2 * Bm e / bm m - resG (poleFn e) (bm m)) :=
  (summable_nat_add_iff 1).1 (pole_tail e).summable

theorem gamma_pole_pole (e : Bool) :
    (1 / (2 * π)) * ∫ r : ℝ, gammaInt (poleFn e) (poleFn e) r
      = gammaBracket 0 * Bm e + (4 * Bm e - Kh e) + jtail e := by
  rw [integral_congr_ae (Eventually.of_forall fun r => gamma_self (poleFn e) r),
    gamma_general (pole_integrable e) (Bm e) (lim_pole e) (pole_summable e),
    (pole_summable e).tsum_eq_zero_add, (pole_tail e).tsum_eq, bm_zero, resP_half]
  ring

/-! ## The sine-pole Gamma entry -/

/-- The records' `Lambda_j`. -/
noncomputable def Lam (j : ℕ) : ℝ := gammaBracket (v j) - gammaBracket 0

/-- The records' `Es`. -/
noncomputable def EsP (e : Bool) (j : ℕ) : ℝ :=
  (Ib e (1/2) - 2 * b0 e + b1 e * (S1c - (Rs (v j) - 1 / (v j ^ 2 + 1/4)))
      + b0 e / 4 * (S2c - (Lam j / (2 * v j ^ 2) - 2 / (v j ^ 2 + 1/4))))
        / (v j ^ 2 + 1/4)
    - ∑' n, ec e n / (bm (n+1) ^ 2 + v j ^ 2)

lemma Lam_eq (j : ℕ) : Lam j = (Complex.digamma (zv (v j))).re - (Complex.digamma x0).re := by
  unfold Lam
  rw [gammaBracket_eq, gammaBracket_eq, zv_zero]
  ring

lemma alg_mp (s x y z β w Q D E : ℝ) (β0 : β ≠ 0) (q0 : Q ≠ 0) (d : D ≠ 0) (den : E ≠ 0)
    (hQ : Q = β ^ 2 - 1/4) (hD : D = β ^ 2 + w ^ 2) (hE : E = w ^ 2 + 1/4) :
    (β * y + z - s * x * (β * y - z)) / Q / D
      = y * (1 / (β * D)) + (z * (1 / Q - 1 / D) + y / 4 * (1 / (β * Q) - 1 / (β * D))) / E
        - s * x * (β * y - z) / Q / D := by
  field_simp
  subst hQ hD hE
  ring

lemma Ib_tail (e : Bool) (j : ℕ) (u0 : v j ≠ 0) :
    HasSum (fun n => Ib e (bm (n+1)) / (bm (n+1) ^ 2 + v j ^ 2))
      (b0 e * (Lam j / (2 * v j ^ 2) - 2 / (v j ^ 2 + 1/4))
        + (b1 e * (S1c - (Rs (v j) - 1 / (v j ^ 2 + 1/4)))
          + b0 e / 4 * (S2c - (Lam j / (2 * v j ^ 2) - 2 / (v j ^ 2 + 1/4))))
            / (v j ^ 2 + 1/4)
        - ∑' n, ec e n / (bm (n+1) ^ 2 + v j ^ 2)) := by
  have den : v j ^ 2 + 1/4 ≠ 0 := by positivity
  have hR : HasSum (fun n => 1 / (bm (n+1) ^ 2 + v j ^ 2))
      (Rs (v j) - 1 / (v j ^ 2 + 1/4)) := by
    have h : HasSum (fun m => 1 / ((bm m) ^ 2 + v j ^ 2)) (Rs (v j)) := R_eq (v j) u0
    have t := (hasSum_nat_add_iff' (f := fun m => 1 / ((bm m) ^ 2 + v j ^ 2)) 1).2 h
    rw [Finset.sum_range_one, bm_zero] at t
    rwa [show (1/2 : ℝ) ^ 2 + v j ^ 2 = v j ^ 2 + 1/4 by ring] at t
  have hall : HasSum (fun m => 1 / (bm m * (bm m ^ 2 + v j ^ 2)))
      (Lam j / (2 * v j ^ 2)) := by
    have h := (symbol_series (v j)).div_const (2 * v j ^ 2)
    rw [← Lam_eq] at h
    refine h.congr_fun fun m => ?_
    have h1 := (bm_pos m).ne'
    have h2 := (den_pos (v j) m).ne'
    field_simp
  have hS3 : HasSum (fun n => 1 / (bm (n+1) * (bm (n+1) ^ 2 + v j ^ 2)))
      (Lam j / (2 * v j ^ 2) - 2 / (v j ^ 2 + 1/4)) := by
    have t := (hasSum_nat_add_iff'
      (f := fun m => 1 / (bm m * (bm m ^ 2 + v j ^ 2))) 1).2 hall
    rw [Finset.sum_range_one, bm_zero] at t
    have z : 1 / ((1/2 : ℝ) * ((1/2) ^ 2 + v j ^ 2)) = 2 / (v j ^ 2 + 1/4) := by
      rw [show (1/2 : ℝ) ^ 2 + v j ^ 2 = v j ^ 2 + 1/4 by ring]
      field_simp
    rwa [z] at t
  have h1 : HasSum f1 S1c := S1_eq
  have h2 : HasSum f2 S2c := S2_eq
  have h := ((hS3.mul_left (b0 e)).add
    ((((h1.sub hR).mul_left (b1 e)).add ((h2.sub hS3).mul_left (b0 e / 4))).div_const
      (v j ^ 2 + 1/4))).sub (ec_summable e (v j)).hasSum
  refine h.congr_fun fun n => ?_
  have β0 : bm (n+1) ≠ 0 := (bm_pos _).ne'
  have q0 : bm (n+1) ^ 2 - 1/4 ≠ 0 := by
    have : 0 < bm (n+1) ^ 2 - 1/4 := by linarith [q_big n]
    exact this.ne'
  have d := (den_pos (v j) (n+1)).ne'
  rw [Ib_closed e _ q0]
  unfold f1 f2 ec
  exact alg_mp (sg e) (ex (bm (n+1))) (b0 e) (b1 e) (bm (n+1)) (v j) _ _ _
    β0 q0 d den rfl rfl rfl

/-- The term `m` of the sine-pole series. -/
noncomputable def xm (e : Bool) (j : ℕ) (m : ℕ) : ℝ :=
  2 * cm e j / bm m
    - ∫ x, poleFn e x * ∫ y, mode j y * Real.exp (-(bm m) * |x - y|)

lemma xm_eq (e : Bool) (j : ℕ) (hej : -((-1 : ℝ) ^ j) = sg e) (m : ℕ) :
    xm e j m = cm e j * (2 * v j ^ 2 / (bm m * (bm m ^ 2 + v j ^ 2)))
      - 2 * v j / Real.sqrt a * (Ib e (bm m) / (bm m ^ 2 + v j ^ 2)) := by
  unfold xm
  rw [crossP e j hej _ (bm_pos m)]
  have h1 := (bm_pos m).ne'
  have h2 := (den_pos (v j) m).ne'
  have h3 : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr a_pos').ne'
  field_simp
  ring

lemma xm_sum (e : Bool) (j : ℕ) (hj : 1 ≤ j) (hej : -((-1 : ℝ) ^ j) = sg e) :
    HasSum (xm e j) (cm e j * Lam j
      - 2 * v j / Real.sqrt a
        * (b0 e * Lam j / (2 * v j ^ 2) + EsP e j)) := by
  have u0 : v j ≠ 0 := (v_pos hj).ne'
  have den : v j ^ 2 + 1/4 ≠ 0 := by positivity
  have sym := (symbol_series (v j)).mul_left (cm e j)
  rw [← Lam_eq] at sym
  have tail := Ib_tail e j u0
  have full : HasSum (fun m => Ib e (bm m) / (bm m ^ 2 + v j ^ 2))
      (b0 e * Lam j / (2 * v j ^ 2) + EsP e j) := by
    refine (hasSum_nat_add_iff' (f := fun m => Ib e (bm m) / (bm m ^ 2 + v j ^ 2)) 1).1 ?_
    rw [Finset.sum_range_one, bm_zero]
    convert tail using 1
    unfold EsP
    rw [show (1/2 : ℝ) ^ 2 + v j ^ 2 = v j ^ 2 + 1/4 by ring]
    ring
  exact (sym.sub (full.mul_left (2 * v j / Real.sqrt a))).congr_fun fun m => xm_eq e j hej m

theorem gamma_mode_pole (e : Bool) (j : ℕ) (hj : 1 ≤ j) (hej : -((-1 : ℝ) ^ j) = sg e) :
    (1 / (2 * π)) * ∫ r : ℝ, gammaInt (mode j) (poleFn e) r
      = gammaBracket 0 * cm e j + Lam j * (cm e j - b0 e / (Real.sqrt a * v j))
        - 2 * v j / Real.sqrt a * EsP e j := by
  have mi := mode_integrable j
  have pi' := pole_integrable e
  have si : Integrable (mode j + poleFn e) := mi.add pi'
  have am : Summable (fun m => 2 * 1 / bm m - resG (mode j) (bm m)) := by
    have h1 := (symbol_series (v j)).summable
    have h2 := (one_mode j hj).1
    refine (h1.sub h2).congr fun m => ?_
    have b := (bm_pos m).ne'
    have d := (den_pos (v j) m).ne'
    rw [resM j hj _ (bm_pos m)]
    field_simp
    ring
  have pm := pole_summable e
  have xs := xm_sum e j hj hej
  have split : ∀ β : ℝ, 0 ≤ β → resG (mode j + poleFn e) β
      = resG (mode j) β + resG (poleFn e) β
        + 2 * ∫ x, poleFn e x * ∫ y, mode j y * Real.exp (-β * |x - y|) :=
    fun β hβ => resG_add mi pi' hβ
  have sl : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * resG (mode j + poleFn e) ((n : ℝ) + 1)) atTop
      (𝓝 (2 * (1 + Bm e + 2 * cm e j))) := by
    have l := ((lim_mode j hj).add (lim_pole e)).add ((lim_cross e j hej).const_mul 2)
    have v0 : 2 * 1 + 2 * Bm e + 2 * (2 * cm e j) = 2 * (1 + Bm e + 2 * cm e j) := by ring
    rw [v0] at l
    refine l.congr fun n => ?_
    rw [split _ (by positivity)]
    ring
  have term : ∀ m, 2 * (1 + Bm e + 2 * cm e j) / bm m - resG (mode j + poleFn e) (bm m)
      = (2 * 1 / bm m - resG (mode j) (bm m))
        + (2 * Bm e / bm m - resG (poleFn e) (bm m)) + 2 * xm e j m := by
    intro m
    rw [split _ (bm_pos m).le]
    unfold xm
    ring
  have s2 : HasSum (fun m => 2 * (1 + Bm e + 2 * cm e j) / bm m
        - resG (mode j + poleFn e) (bm m))
      ((∑' m, (2 * 1 / bm m - resG (mode j) (bm m)))
        + (∑' m, (2 * Bm e / bm m - resG (poleFn e) (bm m)))
        + 2 * (cm e j * Lam j - 2 * v j / Real.sqrt a
          * (b0 e * Lam j / (2 * v j ^ 2) + EsP e j))) :=
    ((am.hasSum.add pm.hasSum).add (xs.mul_left 2)).congr_fun term
  have G1 := gamma_general mi 1 (lim_mode j hj) am
  have G2 := gamma_general pi' (Bm e) (lim_pole e) pm
  have G3 := gamma_general si _ sl s2.summable
  rw [s2.tsum_eq] at G3
  have pol := gamma_polar (mode_dom j) (pole_dom e)
  rw [integral_congr_ae (Eventually.of_forall fun r => gamma_self (mode j + poleFn e) r),
    integral_congr_ae (Eventually.of_forall fun r => gamma_self (mode j) r),
    integral_congr_ae (Eventually.of_forall fun r => gamma_self (poleFn e) r)] at pol
  have lhs : (1 / (2 * π)) * ∫ r : ℝ, gammaInt (mode j) (poleFn e) r
      = ((1 / (2 * π)) * (∫ r : ℝ, ‖FT (mode j + poleFn e) r‖ ^ 2 * gammaBracket r)
          - (1 / (2 * π)) * (∫ r : ℝ, ‖FT (mode j) r‖ ^ 2 * gammaBracket r)
          - (1 / (2 * π)) * ∫ r : ℝ, ‖FT (poleFn e) r‖ ^ 2 * gammaBracket r) / 2 := by
    rw [pol]
    ring
  rw [lhs, G1, G2, G3]
  have u0 : v j ≠ 0 := (v_pos hj).ne'
  have h3 : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr a_pos').ne'
  field_simp
  ring

/-! ## The pole entries of the form -/

theorem form_mode_pole (e : Bool) (j : ℕ) (hj : 1 ≤ j) (hej : -((-1 : ℝ) ^ j) = sg e) :
    Wb (mode j) (poleFn e)
      = 2 * sg e * cm e j * Bm e
        - (∑ n ∈ PrimeNorm.S, W n * (2 * (v j * (P e (Real.log n - a)
            + P e (-a) * Real.cos (v j * Real.log n))
            - P' e (-a) * Real.sin (v j * Real.log n))
              / (Real.sqrt a * (v j ^ 2 + 1/4))))
        + (gammaBracket 0 * cm e j + Lam j * (cm e j - b0 e / (Real.sqrt a * v j))
          - 2 * v j / Real.sqrt a * EsP e j) := by
  have mass : ∫ x, poleFn e x * poleFn e x = Bm e := by
    unfold Bm
    rw [← pole_mass e]
    exact integral_congr_ae (Eventually.of_forall fun x => (sq _).symm)
  unfold Wb
  rw [pole_term (mode_dom j) (pole_dom e) e (mode_pole_par hej) (pole_par e),
    pole_moment e j hej, mass, prime_mode_pole e j hej, gamma_mode_pole e j hj hej]
  unfold cm
  ring

theorem form_pole_pole (e : Bool) :
    Wb (poleFn e) (poleFn e)
      = 2 * sg e * Bm e * Bm e
        - (∑ n ∈ PrimeNorm.S, W n * (2 * Real.sinh (a - Real.log n / 2)
            + sg e * ((2*a - Real.log n) * Real.cosh (Real.log n / 2))))
        + (gammaBracket 0 * Bm e + (4 * Bm e - Kh e) + jtail e) := by
  have mass : ∫ x, poleFn e x * poleFn e x = Bm e := by
    unfold Bm
    rw [← pole_mass e]
    exact integral_congr_ae (Eventually.of_forall fun x => (sq _).symm)
  unfold Wb
  rw [pole_term (pole_dom e) (pole_dom e) e (pole_par e) (pole_par e), mass,
    prime_pole_pole e, gamma_pole_pole]

end CRALP.PoleGamma

#print axioms CRALP.PoleGamma.gamma_general
#print axioms CRALP.PoleGamma.resP
#print axioms CRALP.PoleGamma.resP_half
#print axioms CRALP.PoleGamma.gamma_pole_pole
#print axioms CRALP.PoleGamma.gamma_mode_pole
#print axioms CRALP.PoleGamma.form_mode_pole
#print axioms CRALP.PoleGamma.form_pole_pole
