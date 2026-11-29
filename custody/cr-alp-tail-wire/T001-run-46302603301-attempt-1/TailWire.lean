import TailCore
import Attachment

/-! The comparison form on the actual log domain and its floor and comparator properties on
each parity tail; the final theorem with those fields removed from the unproven input. -/

namespace CRALP.TailWire

open MeasureTheory Set Finset CRALP.Assembly CRALP.Attachment CRALP.Tail
open scoped ComplexConjugate Real FourierTransform InnerProduct

/-! ## Plancherel on the domain -/

theorem plan {u : ℝ → ℝ} (hu : Dom u) :
    Integrable (fun r : ℝ => ‖FT u r‖ ^ 2) ∧
      ∫ r : ℝ, ‖FT u r‖ ^ 2 = 2 * π * normSq u := by
  refine ⟨ReturnBridge.FT_sq_integrable hu, ?_⟩
  have hm := ReturnBridge.ofReal_memLp hu.1
  let F : WeilDefect.MasterReturn.RealComplexL2 := hm.toLp (fun x => (u x : ℂ))
  have hFae : (F : ℝ → ℂ) =ᵐ[volume] fun x => (u x : ℂ) := hm.coeFn_toLp
  have hsupp : ∀ᵐ x ∂volume, x ∉ Set.Icc (-a) a → F x = 0 := by
    filter_upwards [hFae] with x hx
    intro hout
    rw [hx, hu.2.1 x hout, Complex.ofReal_zero]
  have e : ∀ r : ℝ, Zeta23.paperFT (F : ℝ → ℂ) (r : ℂ) = FT u (r : ℂ) := by
    intro r
    unfold Zeta23.paperFT FT
    apply integral_congr_ae
    filter_upwards [hFae] with x hx
    rw [hx]
  have h1 : ∫ ξ, ‖(𝓕 F : WeilDefect.MasterReturn.RealComplexL2) ξ‖ ^ 2 = normSq u := by
    rw [← ReturnBridge.l2_norm_sq]
    have iso : ‖(𝓕 F : WeilDefect.MasterReturn.RealComplexL2)‖ = ‖F‖ :=
      (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map F
    rw [iso, ReturnBridge.l2_norm_sq]
    unfold normSq
    apply integral_congr_ae
    filter_upwards [hFae] with x hx
    rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h2 : ∫ ξ, ‖(𝓕 F : WeilDefect.MasterReturn.RealComplexL2) ξ‖ ^ 2
      = ∫ ξ : ℝ, (fun r : ℝ => ‖FT u r‖ ^ 2) ((-2 * π) * ξ) := by
    apply integral_congr_ae
    filter_upwards [ReturnBridge.l2_fourier_paperFT _ F hsupp] with ξ hξ
    rw [hξ, e]
  rw [h2, Measure.integral_comp_mul_left (fun r : ℝ => ‖FT u r‖ ^ 2)] at h1
  have p : |(-2 * π)⁻¹| = (2 * π)⁻¹ := by
    rw [abs_inv, neg_mul, abs_neg, abs_of_pos Real.two_pi_pos]
  rw [p, smul_eq_mul] at h1
  have := Real.pi_ne_zero
  rw [← h1]
  field_simp

lemma q_dom (J : Finset ℕ) (c : ℕ → ℝ) : Dom (GammaSine.q J c) := by
  have e : GammaSine.q J c = ∑ j ∈ J, c j • mode j := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [e]
  exact D.sum_mem fun j _ => D.smul_mem _ (mode_dom j)

/-- A domain function of one parity, pole-null, with the low modes removed, is a tail
element. -/
theorem tailFn {even : Bool} {f : ℝ → ℝ} (hf : Dom f)
    (hpar : ∀ x, f (-x) = (if even then 1 else -1) * f x)
    (hlow : ∀ j, j < 86 → j % 2 = par even → coef f j = 0)
    (hpole : ∫ x, f x * poleFn even x = 0) : TailFn even f where
  memLp := hf.1
  supp := hf.2.1
  parity := hpar
  low := hlow
  pole := hpole
  cont := ReturnBridge.FT_continuous hf
  plan := plan hf
  diff J c := by
    have hq := q_dom J c
    have hd : Dom (f - GammaSine.q J c) := by
      have h := D.sub_mem (show f ∈ D from hf) (show GammaSine.q J c ∈ D from hq)
      exact h
    have e : ∀ r : ℝ, FT f r - FT (GammaSine.q J c) r = FT (f - GammaSine.q J c) r := by
      intro r
      have s : f - GammaSine.q J c = f + (-1 : ℝ) • GammaSine.q J c := by
        funext x
        simp [sub_eq_add_neg]
      rw [s, FT_add hf (dom_smul _ hq), FT_smul]
      push_cast
      ring
    simp only [e]
    exact plan hd
  gamma := by
    refine (gamma_int hf hf).congr (Filter.Eventually.of_forall fun r => ?_)
    unfold gammaInt
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-! ## The comparison form -/

lemma coef_add {f g : ℝ → ℝ} (hf : Dom f) (hg : Dom g) (j : ℕ) :
    coef (f + g) j = coef f j + coef g j := by
  have i1 : Integrable (fun x => f x * mode j x) := hf.1.integrable_mul (mode_memLp j)
  have i2 : Integrable (fun x => g x * mode j x) := hg.1.integrable_mul (mode_memLp j)
  unfold coef
  rw [← integral_add i1 i2]
  congr 1
  funext x
  rw [Pi.add_apply]
  ring

lemma coef_smul (c : ℝ) (f : ℝ → ℝ) (j : ℕ) : coef (c • f) j = c * coef f j := by
  unfold coef
  rw [← integral_const_mul]
  congr 1
  funext x
  rw [Pi.smul_apply, smul_eq_mul]
  ring

lemma diag_summable {f g : ℝ → ℝ} (hf : Dom f) (hg : Dom g) :
    Summable fun j => Comparator.Dcap j * (coef f j * coef g j) := by
  have s1 := (sine_parseval hf.1 hf.2.1).summable
  have s2 := (sine_parseval hg.1 hg.2.1).summable
  refine Summable.of_norm_bounded ((s1.add s2).mul_left 5) fun j => ?_
  have d0 : 0 ≤ Comparator.Dcap j := le_trans (by norm_num) (Comparator.dcap_floor j)
  rw [norm_mul, Real.norm_of_nonneg d0, Real.norm_eq_abs]
  refine mul_le_mul (dcap_up j) ?_ (abs_nonneg _) (by norm_num)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (coef f j - coef g j), sq_nonneg (coef f j + coef g j)]

noncomputable def Cf (f g : ℝ → ℝ) : ℝ :=
  (∑' j, Comparator.Dcap j * (coef f j * coef g j)) - ∑' n : ℕ, primeTerm f g n

lemma Cf_symm (f g : ℝ → ℝ) : Cf f g = Cf g f := by
  have h1 : ∀ j, Comparator.Dcap j * (coef f j * coef g j)
      = Comparator.Dcap j * (coef g j * coef f j) := fun j => by ring
  have h2 : ∀ n : ℕ, primeTerm f g n = primeTerm g f n := by
    intro n
    unfold primeTerm
    rw [add_comm]
  unfold Cf
  rw [tsum_congr h1, tsum_congr h2]

lemma Cf_add {f f' g : ℝ → ℝ} (hf : Dom f) (hf' : Dom f') (hg : Dom g) :
    Cf (f + f') g = Cf f g + Cf f' g := by
  have h1 : ∀ j, Comparator.Dcap j * (coef (f + f') j * coef g j)
      = Comparator.Dcap j * (coef f j * coef g j)
        + Comparator.Dcap j * (coef f' j * coef g j) := by
    intro j
    rw [coef_add hf hf']
    ring
  have h2 : ∀ n : ℕ, primeTerm (f + f') g n = primeTerm f g n + primeTerm f' g n := by
    intro n
    have c1 : corr2 (f + f') g (Real.log n)
        = corr2 f g (Real.log n) + corr2 f' g (Real.log n) := by
      unfold corr2
      rw [← integral_add (corr_int hf.1 hg.1 _) (corr_int hf'.1 hg.1 _)]
      congr 1
      funext x
      rw [Pi.add_apply]
      ring
    have c2 : corr2 g (f + f') (Real.log n)
        = corr2 g f (Real.log n) + corr2 g f' (Real.log n) := by
      unfold corr2
      rw [← integral_add (corr_int hg.1 hf.1 _) (corr_int hg.1 hf'.1 _)]
      congr 1
      funext x
      rw [Pi.add_apply]
      ring
    unfold primeTerm
    rw [c1, c2]
    ring
  unfold Cf
  rw [tsum_congr h1, tsum_congr h2, (diag_summable hf hg).tsum_add (diag_summable hf' hg),
    (prime_summable hf hg).tsum_add (prime_summable hf' hg)]
  ring

lemma Cf_smul (c : ℝ) (f g : ℝ → ℝ) : Cf (c • f) g = c * Cf f g := by
  have h1 : ∀ j, Comparator.Dcap j * (coef (c • f) j * coef g j)
      = c * (Comparator.Dcap j * (coef f j * coef g j)) := by
    intro j
    rw [coef_smul]
    ring
  have h2 : ∀ n : ℕ, primeTerm (c • f) g n = c * primeTerm f g n := by
    intro n
    have c1 : corr2 (c • f) g (Real.log n) = c * corr2 f g (Real.log n) := by
      unfold corr2
      rw [← integral_const_mul]
      congr 1
      funext x
      rw [Pi.smul_apply, smul_eq_mul]
      ring
    have c2 : corr2 g (c • f) (Real.log n) = c * corr2 g f (Real.log n) := by
      unfold corr2
      rw [← integral_const_mul]
      congr 1
      funext x
      rw [Pi.smul_apply, smul_eq_mul]
      ring
    unfold primeTerm
    rw [c1, c2]
    ring
  unfold Cf
  rw [tsum_congr h1, tsum_congr h2, tsum_mul_left, tsum_mul_left]
  ring

noncomputable def CD : D →ₗ[ℝ] D →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f g : D => Cf (f : ℝ → ℝ) (g : ℝ → ℝ))
    (fun f f' g => Cf_add f.2 f'.2 g.2)
    (fun c f g => Cf_smul c _ _)
    (fun f g g' => by
      show Cf (f : ℝ → ℝ) ((g : ℝ → ℝ) + (g' : ℝ → ℝ)) = _
      rw [Cf_symm, Cf_add g.2 g'.2 f.2, Cf_symm (g : ℝ → ℝ), Cf_symm (g' : ℝ → ℝ)])
    (fun c f g => by
      show Cf (f : ℝ → ℝ) (c • (g : ℝ → ℝ)) = c * Cf (f : ℝ → ℝ) (g : ℝ → ℝ)
      rw [Cf_symm, Cf_smul, Cf_symm])

/-- The comparison form on one parity space. -/
noncomputable def C (s : ℝ) : paritySub D s →ₗ[ℝ] paritySub D s →ₗ[ℝ] ℝ :=
  CD.compl₁₂ (paritySub D s).subtype (paritySub D s).subtype

lemma C_symm (s : ℝ) (x y : paritySub D s) : C s x y = C s y x := Cf_symm _ _

lemma Cf_diag (f : ℝ → ℝ) : Cf f f = (∑' j, Comparator.Dcap j * coef f j ^ 2)
    - ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / Real.sqrt n * (2 * corr f (Real.log n)) := by
  have h1 : ∀ j, Comparator.Dcap j * (coef f j * coef f j)
      = Comparator.Dcap j * coef f j ^ 2 := fun j => by ring
  have h2 : ∀ n : ℕ, primeTerm f f n
      = (ArithmeticFunction.vonMangoldt n / Real.sqrt n) * (2 * corr f (Real.log n)) := by
    intro n
    unfold primeTerm
    have e : corr2 f f (Real.log n) = corr f (Real.log n) := rfl
    rw [e]
    ring
  unfold Cf
  rw [tsum_congr h1, tsum_congr h2]

/-- Floor and comparator for a tail element of either parity space. -/
theorem C_bounds (s : ℝ) (even : Bool) (hs : s = if even then 1 else -1)
    (q : paritySub D s)
    (hlow : ∀ j, j < 86 → j % 2 = par even → coef ((q : D) : ℝ → ℝ) j = 0)
    (hpole : ∫ x, ((q : D) : ℝ → ℝ) x * poleFn even x = 0) :
    (51/200 : ℝ) * normSq ((q : D) : ℝ → ℝ) ≤ C s q q ∧ C s q q ≤ B (q : D) (q : D) := by
  have T : TailFn even ((q : D) : ℝ → ℝ) :=
    tailFn (q : D).2 (fun x => by rw [← hs]; exact q.2 x) hlow hpole
  obtain ⟨c1, c2⟩ := tail_comparison T
  have e : C s q q = Cf ((q : D) : ℝ → ℝ) ((q : D) : ℝ → ℝ) := rfl
  rw [e, Cf_diag, B_diag]
  exact ⟨c2, c1⟩

lemma coef_mode_zero (f : ℝ → ℝ) : coef f 0 = 0 := by
  unfold coef
  have : ∀ x, f x * mode 0 x = 0 := by
    intro x
    unfold mode
    by_cases h : x ∈ Set.Icc (-a) a
    · rw [Set.indicator_of_mem h]; simp
    · rw [Set.indicator_of_notMem h, mul_zero]
  simp only [this, integral_zero]

lemma low_even (f : ℝ → ℝ)
    (h : ∀ i : Fin 43, ∫ x, f x * mode (2 * (i : ℕ) + 1) x = 0) :
    ∀ j, j < 86 → j % 2 = par true → coef f j = 0 := by
  intro j hj hp
  have hp' : j % 2 = 1 := hp
  have hi : (j - 1) / 2 < 43 := by omega
  have e : 2 * ((j - 1) / 2) + 1 = j := by omega
  have := h ⟨(j - 1) / 2, hi⟩
  simp only [e] at this
  exact this

lemma low_odd (f : ℝ → ℝ)
    (h : ∀ i : Fin 42, ∫ x, f x * mode (2 * (i : ℕ) + 2) x = 0) :
    ∀ j, j < 86 → j % 2 = par false → coef f j = 0 := by
  intro j hj hp
  have hp' : j % 2 = 0 := hp
  by_cases j0 : j = 0
  · rw [j0]; exact coef_mode_zero f
  have hi : j / 2 - 1 < 42 := by omega
  have e : 2 * (j / 2 - 1) + 2 = j := by omega
  have := h ⟨j / 2 - 1, hi⟩
  simp only [e] at this
  exact this

/-! ## What remains unproven -/

/-- `SectorInput` without the comparison form and its three properties. -/
structure Rest (s : ℝ) (even : Bool) (n : ℕ) (idx : Fin n → ℕ) (ρ uMax xMax : ℝ) where
  m : paritySub D s →ₗ[ℝ] ℝ
  m_eq : ∀ f : paritySub D s, m f = ∫ x, ((f : D) : ℝ → ℝ) x * poleFn even x
  V : (Fin n → ℝ) →ₗ[ℝ] paritySub D s
  V_eq : ∀ z x, ((V z : D) : ℝ → ℝ) x = ∑ i, z i * proj even (idx i) x
  T : Submodule ℝ (paritySub D s)
  T_eq : ∀ q : paritySub D s, q ∈ T ↔
    m q = 0 ∧ ∀ i, ∫ x, ((q : D) : ℝ → ℝ) x * mode (idx i) x = 0
  M : (Fin n → ℝ) →ₗ[ℝ] paritySub D s
  Hm : (Fin n → ℝ) → ℝ
  f0 : paritySub D s
  qhat : paritySub D s
  U : ℝ
  β : ℝ
  rho_nonneg : 0 ≤ ρ
  rho_lt_one : ρ < 1
  Vker : ∀ z, m (V z) = 0
  Mmem : ∀ z, M z ∈ T
  split : ∀ g, m g = 0 → ∃ z, ∃ q ∈ T, g = V z + q
  Hfloor : ∃ h : ℝ, 0 < h ∧ ∀ z, h * ∑ i, z i ^ 2 ≤ Hm z
  frame : ∃ K : ℝ, ∀ z,
    normSq (((V z - M z : paritySub D s) : D) : ℝ → ℝ) ≤ K * ∑ i, z i ^ 2
  corrected : ∀ z, Hm z ≤
    B (V z : D) (V z : D) - 2 * B (V z : D) (M z : D) + C s (M z) (M z)
  cross : ∀ z, ∀ r ∈ T, (B (V z : D) (r : D) - C s (M z) r)^2 ≤ ρ * Hm z * C s r r
  moment_f0 : m f0 = 1
  qhat_mem : qhat ∈ T
  U_nonneg : 0 ≤ U
  beta_nonneg : 0 ≤ β
  high_residual : ∀ r ∈ T, (B (f0 : D) (r : D) + C s qhat r)^2 ≤ U * C s r r
  low_residual : ∀ z,
    (B (f0 : D) (V z : D) - B (f0 : D) (M z : D) + B (V z : D) (qhat : D) - C s qhat (M z))^2
      ≤ β * Hm z
  value_pos : 0 < B (f0 : D) (f0 : D) + 2 * B (f0 : D) (qhat : D) + C s qhat qhat
  U_le : U ≤ uMax * (B (f0 : D) (f0 : D) + 2 * B (f0 : D) (qhat : D) + C s qhat qhat)
  beta_le : β ≤ (1 - ρ) * xMax
    * (B (f0 : D) (f0 : D) + 2 * B (f0 : D) (qhat : D) + C s qhat qhat)

noncomputable def Rest.input {s : ℝ} {even : Bool} {n : ℕ} {idx : Fin n → ℕ}
    {ρ uMax xMax : ℝ} (R : Rest s even n idx ρ uMax xMax)
    (hs : s = if even then 1 else -1)
    (hlow : ∀ f : ℝ → ℝ, (∀ i, ∫ x, f x * mode (idx i) x = 0) →
      ∀ j, j < 86 → j % 2 = par even → coef f j = 0) :
    SectorInput D B s even n idx ρ uMax xMax :=
  have bounds : ∀ q ∈ R.T, (51/200 : ℝ) * normSq ((q : D) : ℝ → ℝ) ≤ C s q q
      ∧ C s q q ≤ B (q : D) (q : D) := fun q hq =>
    have h := (R.T_eq q).1 hq
    C_bounds s even hs q (hlow _ h.2) ((R.m_eq q).symm.trans h.1)
  { m := R.m, m_eq := R.m_eq, V := R.V, V_eq := R.V_eq, T := R.T, T_eq := R.T_eq, M := R.M
    C := C s, Csymm := C_symm s, Hm := R.Hm, f0 := R.f0, qhat := R.qhat, U := R.U, β := R.β
    rho_nonneg := R.rho_nonneg, rho_lt_one := R.rho_lt_one, Vker := R.Vker, Mmem := R.Mmem
    split := R.split, Cfloor := fun q hq => (bounds q hq).1
    comparator := fun q hq => (bounds q hq).2, Hfloor := R.Hfloor, frame := R.frame
    corrected := R.corrected, cross := R.cross, moment_f0 := R.moment_f0
    qhat_mem := R.qhat_mem, U_nonneg := R.U_nonneg, beta_nonneg := R.beta_nonneg
    high_residual := R.high_residual, low_residual := R.low_residual
    value_pos := R.value_pos, U_le := R.U_le, beta_le := R.beta_le }

/-- CONDITIONAL on the remaining sector inputs only. -/
theorem fixed_collar_from_rest
    (even : Rest 1 true 43 (fun i => 2 * (i : ℕ) + 1)
      (251443/500000) (425975815994492321 / 1000000000000000000)
      (277101 / 250000000000000000000000000000))
    (odd : Rest (-1) false 42 (fun i => 2 * (i : ℕ) + 2)
      (108431/250000) (188882199696291911 / 500000000000000000)
      (170643 / 1000000000000000000000000000000)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f, Dom f → ε * (normSq f + elog f) ≤ Wlit f :=
  fixed_collar_from_sectors
    { even := even.input (by simp) low_even
      odd := odd.input (by simp) low_odd }

end CRALP.TailWire

#print axioms CRALP.TailWire.plan
#print axioms CRALP.TailWire.tailFn
#print axioms CRALP.TailWire.C_bounds
#print axioms CRALP.TailWire.fixed_collar_from_rest
