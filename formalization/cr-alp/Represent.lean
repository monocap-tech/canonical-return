import Assemble

/-! The two representation identities. The form without its pole term, and the tail correction,
are bounded in the L² norm of the second argument for the sector fields. So each is given on any
function of the domain by the series of its values on the sine modes. On pole-null tail elements
this gives `cross_rep` and `high_rep` with explicit coefficients, and square summability. -/

namespace CRALP.Represent

open MeasureTheory Filter Finset Set Topology CRALP.Assembly CRALP.Attachment CRALP.Tail
  CRALP.Comparator CRALP.Short CRALP.Reduce CRALP.Entries CRALP.GammaSine CRALP.GammaEntries
  CRALP.PoleGamma CRALP.Assemble
open WeilDefect WeilDefect.MasterRecon
open WeilDefect.MasterReturn
open WeilDefect.MasterReturn.LogCarrierContinuous
open WeilDefect.MasterReturn.LogCarrierClosedDomainIdentity
open WeilDefect.MasterReturn.LogCarrierCompactFactor
open scoped ComplexConjugate Real Topology BigOperators Classical

/-! ## The form without its pole term -/

noncomputable def R (g f : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * (∫ r : ℝ, gammaInt g f r) - ∑' n : ℕ, primeTerm g f n

lemma Wb_split (g f : ℝ → ℝ) : Wb g f = poleB g f + R g f := by
  unfold Wb R
  ring

lemma R_symm (g f : ℝ → ℝ) : R g f = R f g := by
  have h2 : ∀ n : ℕ, primeTerm g f n = primeTerm f g n := by
    intro n
    unfold primeTerm
    rw [add_comm]
  have h3 : ∀ r : ℝ, gammaInt g f r = gammaInt f g r := fun r => gamma_comm g f r
  unfold R
  rw [tsum_congr h2, integral_congr_ae (Eventually.of_forall h3)]

lemma poleB_add_left {f f' g : ℝ → ℝ} (hf : Dom f) (hf' : Dom f') :
    poleB (f + f') g = poleB f g + poleB f' g := by
  unfold poleB
  rw [FT_add hf hf', FT_add hf hf', map_add, ← Complex.add_re]
  congr 1
  ring

lemma poleB_smul_left (c : ℝ) (f g : ℝ → ℝ) : poleB (c • f) g = c * poleB f g := by
  unfold poleB
  rw [FT_smul, FT_smul, map_mul, Complex.conj_ofReal, ← Complex.re_ofReal_mul]
  congr 1
  ring

lemma R_add_left {f f' g : ℝ → ℝ} (hf : Dom f) (hf' : Dom f') (hg : Dom g) :
    R (f + f') g = R f g + R f' g := by
  have h := Wb_add_left hf hf' hg
  rw [Wb_split, Wb_split f g, Wb_split f' g, poleB_add_left hf hf'] at h
  linarith

lemma R_smul_left (c : ℝ) (f g : ℝ → ℝ) : R (c • f) g = c * R f g := by
  have h := Wb_smul_left c f g
  rw [Wb_split, Wb_split f g, poleB_smul_left, mul_add] at h
  linarith

noncomputable def RD : D →ₗ[ℝ] D →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun g f : D => R (g : ℝ → ℝ) (f : ℝ → ℝ))
    (fun g g' f => R_add_left g.2 g'.2 f.2)
    (fun c g f => R_smul_left c _ _)
    (fun g f f' => by
      show R (g : ℝ → ℝ) ((f : ℝ → ℝ) + (f' : ℝ → ℝ))
        = R (g : ℝ → ℝ) (f : ℝ → ℝ) + R (g : ℝ → ℝ) (f' : ℝ → ℝ)
      rw [R_symm, R_add_left f.2 f'.2 g.2, R_symm (f : ℝ → ℝ), R_symm (f' : ℝ → ℝ)])
    (fun c g f => by
      show R (g : ℝ → ℝ) (c • (f : ℝ → ℝ)) = c • R (g : ℝ → ℝ) (f : ℝ → ℝ)
      rw [R_symm, R_smul_left, R_symm (f : ℝ → ℝ), smul_eq_mul])

/-! ## Representation of an L²-bounded linear functional by sine modes -/

noncomputable def md (j : ℕ) : D := ⟨mode j, mode_dom j⟩

noncomputable def coefL (k : ℕ) : D →ₗ[ℝ] ℝ where
  toFun f := coef (f : ℝ → ℝ) k
  map_add' f g := TailWire.coef_add f.2 g.2 k
  map_smul' c f := by
    rw [RingHom.id_apply, smul_eq_mul]
    exact TailWire.coef_smul c _ k

noncomputable def sN (N : ℕ) (b : ℕ → ℝ) : D := ∑ j ∈ range N, b j • md j

lemma coef_sN (N : ℕ) (b : ℕ → ℝ) (h0 : b 0 = 0) (k : ℕ) :
    coef ((sN N b : D) : ℝ → ℝ) k = if k ∈ range N then b k else 0 := by
  show coefL k (sN N b) = _
  unfold sN
  rw [map_sum]
  have e : ∀ j, coefL k (b j • md j) = if k = j then b k else 0 := by
    intro j
    rw [map_smul, smul_eq_mul]
    show b j * coef (mode j) k = _
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      rw [h0, zero_mul]
      split_ifs with h
      · rw [h, h0]
      · rfl
    · rw [coef_mode j k hj]
      split_ifs with h
      · rw [h, mul_one]
      · rw [mul_zero]
  simp only [e, Finset.sum_ite_eq]

lemma norm_sN (N : ℕ) (b : ℕ → ℝ) (h0 : b 0 = 0) :
    normSq ((sN N b : D) : ℝ → ℝ) = ∑ k ∈ range N, b k ^ 2 := by
  have hp := sine_parseval (sN N b).2.1 (sN N b).2.2.1
  have hf : HasSum (fun k => coef ((sN N b : D) : ℝ → ℝ) k ^ 2)
      (∑ k ∈ range N, coef ((sN N b : D) : ℝ → ℝ) k ^ 2) := by
    refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
    rw [coef_sN N b h0, if_neg hk]
    ring
  rw [hp.unique hf]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [coef_sN N b h0, if_pos hk]

lemma norm_rest (f : D) (N : ℕ) :
    normSq (((f - sN N (coef (f : ℝ → ℝ)) : D)) : ℝ → ℝ)
      = normSq (f : ℝ → ℝ) - ∑ k ∈ range N, coef (f : ℝ → ℝ) k ^ 2 := by
  have h0 : coef (f : ℝ → ℝ) 0 = 0 := TailWire.coef_mode_zero _
  have hp := sine_parseval (f - sN N (coef (f : ℝ → ℝ))).2.1
    (f - sN N (coef (f : ℝ → ℝ))).2.2.1
  have hf : HasSum (fun k => if k ∈ range N then coef (f : ℝ → ℝ) k ^ 2 else 0)
      (∑ k ∈ range N, coef (f : ℝ → ℝ) k ^ 2) := by
    have h : HasSum (fun k => if k ∈ range N then coef (f : ℝ → ℝ) k ^ 2 else 0)
        (∑ k ∈ range N, if k ∈ range N then coef (f : ℝ → ℝ) k ^ 2 else 0) :=
      hasSum_sum_of_ne_finset_zero fun k hk => if_neg hk
    rwa [Finset.sum_congr rfl fun k hk => if_pos hk] at h
  have all := (sine_parseval f.2.1 f.2.2.1).sub hf
  refine hp.unique (all.congr_fun fun k => ?_)
  have e : coef (((f - sN N (coef (f : ℝ → ℝ)) : D)) : ℝ → ℝ) k
      = coef (f : ℝ → ℝ) k - coef ((sN N (coef (f : ℝ → ℝ)) : D) : ℝ → ℝ) k :=
    map_sub (coefL k) f (sN N (coef (f : ℝ → ℝ)))
  rw [e, coef_sN N _ h0]
  split_ifs <;> ring

theorem rep (L : D →ₗ[ℝ] ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ f : D, ∀ t : ℝ, 0 < t → |L f| ≤ K * (t + normSq (f : ℝ → ℝ) / t)) :
    Summable (fun j => L (md j) ^ 2)
      ∧ ∀ f : D, HasSum (fun j => L (md j) * coef (f : ℝ → ℝ) j) (L f) := by
  have z : md 0 = 0 := by
    refine Subtype.ext (funext fun x => ?_)
    show mode 0 x = 0
    simp [mode]
  have a0 : L (md 0) = 0 := by rw [z, map_zero]
  have Ls : ∀ N (b : ℕ → ℝ), L (sN N b) = ∑ j ∈ range N, b j * L (md j) := by
    intro N b
    unfold sN
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  have sq : Summable (fun j => L (md j) ^ 2) := by
    refine summable_of_sum_range_le (c := 2 * K * (2 * K + 1))
      (fun j => sq_nonneg _) fun N => ?_
    have h1 : L (sN N fun j => L (md j)) = ∑ j ∈ range N, L (md j) ^ 2 := by
      rw [Ls]
      exact Finset.sum_congr rfl fun j _ => (_root_.sq _).symm
    have ht : (0:ℝ) < 2 * K + 1 := by linarith
    have h2 := hb (sN N fun j => L (md j)) (2 * K + 1) ht
    rw [h1, norm_sN N _ a0] at h2
    have n0 : 0 ≤ ∑ j ∈ range N, L (md j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [abs_of_nonneg n0] at h2
    have h3 : K * ((∑ j ∈ range N, L (md j) ^ 2) / (2 * K + 1))
        ≤ (∑ j ∈ range N, L (md j) ^ 2) / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ ht two_pos]
      nlinarith
    rw [mul_add] at h2
    linarith
  refine ⟨sq, fun f => ?_⟩
  have h0 : coef (f : ℝ → ℝ) 0 = 0 := TailWire.coef_mode_zero _
  have hp := sine_parseval f.2.1 f.2.2.1
  have hs : Summable (fun j => L (md j) * coef (f : ℝ → ℝ) j) := by
    refine Summable.of_norm_bounded (sq.add hp.summable) fun j => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have := sq_nonneg (|L (md j)| - |coef (f : ℝ → ℝ) j|)
    rw [sub_sq, sq_abs, sq_abs] at this
    have n : 0 ≤ |L (md j)| * |coef (f : ℝ → ℝ) j| :=
      mul_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  rw [hs.hasSum_iff_tendsto_nat]
  have ps : ∀ N, ∑ j ∈ range N, L (md j) * coef (f : ℝ → ℝ) j
      = L (sN N (coef (f : ℝ → ℝ))) := by
    intro N
    rw [Ls]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have small : Tendsto (fun N => normSq (f : ℝ → ℝ)
      - ∑ k ∈ range N, coef (f : ℝ → ℝ) k ^ 2) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := normSq (f : ℝ → ℝ))).sub hp.tendsto_sum_nat
    rwa [sub_self] at h
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hK1 : (0:ℝ) < K + 1 := by linarith
  set t : ℝ := ε / (2 * (K + 1)) with htdef
  have ht : 0 < t := by positivity
  have half : K * t < ε / 2 := by
    have e : (K + 1) * t = ε / 2 := by
      rw [htdef]
      field_simp
    nlinarith
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (small.eventually_lt_const (mul_pos ht ht))
  refine ⟨N0, fun N hN => ?_⟩
  rw [Real.dist_eq, ps, abs_sub_comm, ← map_sub]
  have h := hb (f - sN N (coef (f : ℝ → ℝ))) t ht
  rw [norm_rest] at h
  have h4 : (normSq (f : ℝ → ℝ) - ∑ k ∈ range N, coef (f : ℝ → ℝ) k ^ 2) / t ≤ t := by
    rw [div_le_iff₀ ht]
    exact (hN0 N hN).le
  have h5 := mul_le_mul_of_nonneg_left h4 hK
  rw [mul_add] at h
  linarith

/-! ## The L² bounds -/

lemma amgm (t x y : ℝ) (ht : 0 < t) : |x * y| ≤ (t * x ^ 2 + y ^ 2 / t) / 2 := by
  have h : 0 ≤ (t * |x| - |y|) ^ 2 / t := div_nonneg (sq_nonneg _) ht.le
  have e : (t * |x| - |y|) ^ 2 / t = t * x ^ 2 + y ^ 2 / t - 2 * (|x| * |y|) := by
    rw [← sq_abs x, ← sq_abs y]
    field_simp
    ring
  rw [abs_mul]
  linarith

lemma int_cs (t : ℝ) (ht : 0 < t) (u w : ℝ → ℝ) (hu : MemLp u 2 volume)
    (hw : MemLp w 2 volume) :
    |∫ x, u x * w x| ≤ (t * (∫ x, u x ^ 2) + (∫ x, w x ^ 2) / t) / 2 := by
  have i0 : Integrable (fun x => u x * w x) := hu.integrable_mul hw
  have i1 : Integrable (fun x => t * u x ^ 2) := hu.integrable_sq.const_mul t
  have i2 : Integrable (fun x => w x ^ 2 / t) := hw.integrable_sq.div_const t
  have i3 : Integrable (fun x => (t * u x ^ 2 + w x ^ 2 / t) / 2) := (i1.add i2).div_const 2
  refine le_trans abs_integral_le_integral_abs
    (le_trans (integral_mono i0.abs i3 fun x => amgm t (u x) (w x) ht) (le_of_eq ?_))
  rw [integral_div, integral_add i1 i2, integral_const_mul, integral_div]

noncomputable def Wsum : ℝ := ∑ n ∈ PrimeNorm.S, W n

lemma W_nonneg (n : ℕ) : 0 ≤ W n := by
  unfold W
  exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)

lemma Wsum_nonneg : 0 ≤ Wsum := Finset.sum_nonneg fun n _ => W_nonneg n

lemma prime_bound {g f : ℝ → ℝ} (hg : Dom g) (hf : Dom f) (t : ℝ) (ht : 0 < t) :
    |∑' n : ℕ, primeTerm g f n| ≤ Wsum * (t * normSq g + normSq f / t) := by
  have shift : ∀ (u : ℝ → ℝ) (h : ℝ), (∫ x, u (x - h) ^ 2) = normSq u := fun u h =>
    integral_sub_right_eq_self (fun x => u x ^ 2) h
  have c1 : ∀ h : ℝ, |corr2 g f h| ≤ (t * normSq g + normSq f / t) / 2 := by
    intro h
    have := int_cs t ht g (fun x => f (x - h)) hg.1
      (hf.1.comp_measurePreserving (measurePreserving_sub_right volume h))
    rw [shift f h] at this
    exact this
  have c2 : ∀ h : ℝ, |corr2 f g h| ≤ (t * normSq g + normSq f / t) / 2 := by
    intro h
    have := int_cs t ht (fun x => g (x - h)) f
      (hg.1.comp_measurePreserving (measurePreserving_sub_right volume h)) hf.1
    rw [shift g h] at this
    have e : corr2 f g h = ∫ x, g (x - h) * f x := by
      unfold corr2
      exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    rw [e]
    exact this
  rw [prime_sum hg hf]
  unfold Wsum
  rw [Finset.sum_mul]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun n _ => ?_)
  have e : primeTerm g f n
      = W n * (corr2 g f (Real.log n) + corr2 f g (Real.log n)) := rfl
  rw [e, abs_mul, abs_of_nonneg (W_nonneg n)]
  refine mul_le_mul_of_nonneg_left ?_ (W_nonneg n)
  have := abs_add_le (corr2 g f (Real.log n)) (corr2 f g (Real.log n))
  have h1 := c1 (Real.log n)
  have h2 := c2 (Real.log n)
  linarith

lemma absorb (t G F : ℝ) (ht : 0 < t) (hG : 0 ≤ G) (hF : 0 ≤ F) :
    t * G + F / t ≤ (G + 1) * (t + F / t) := by
  have h1 : 0 ≤ G * (F / t) := mul_nonneg hG (div_nonneg hF ht.le)
  have e : (G + 1) * (t + F / t) = t * G + F / t + (t + G * (F / t)) := by ring
  linarith

lemma normSq_nn (f : ℝ → ℝ) : 0 ≤ normSq f := integral_nonneg fun _ => sq_nonneg _

lemma diag_bound {g f : ℝ → ℝ} (hg : Dom g) (hf : Dom f) (t : ℝ) (ht : 0 < t) :
    |∑' j, Dcap j * (coef g j * coef f j)| ≤ 5 * ((t * normSq g + normSq f / t) / 2) := by
  have pg := sine_parseval hg.1 hg.2.1
  have pf := sine_parseval hf.1 hf.2.1
  have hs : HasSum (fun j => 5 * ((t * coef g j ^ 2 + coef f j ^ 2 / t) / 2))
      (5 * ((t * normSq g + normSq f / t) / 2)) :=
    (((pg.mul_left t).add (pf.div_const t)).div_const 2).mul_left 5
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hs fun j => ?_
  have d0 : 0 ≤ Dcap j := le_trans (by norm_num) (dcap_floor j)
  rw [norm_mul, Real.norm_of_nonneg d0, Real.norm_eq_abs]
  exact mul_le_mul (dcap_up j) (amgm t _ _ ht) (abs_nonneg _) (by norm_num)

lemma C_rep (g : D) :
    Summable (fun j => TailWire.CD g (md j) ^ 2)
      ∧ ∀ f : D, HasSum (fun j => TailWire.CD g (md j) * coef (f : ℝ → ℝ) j)
          (TailWire.CD g f) := by
  have W0 := Wsum_nonneg
  have G0 := normSq_nn (g : ℝ → ℝ)
  refine rep (TailWire.CD g) ((5/2 + Wsum) * (normSq (g : ℝ → ℝ) + 1))
    (mul_nonneg (by linarith) (by linarith)) fun f t ht => ?_
  show |TailWire.Cf (g : ℝ → ℝ) (f : ℝ → ℝ)| ≤ _
  have h1 := diag_bound g.2 f.2 t ht
  have h2 := prime_bound g.2 f.2 t ht
  have h3 := absorb t (normSq (g : ℝ → ℝ)) (normSq (f : ℝ → ℝ)) ht G0 (normSq_nn _)
  have h4 := mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ 5/2 + Wsum by linarith)
  unfold TailWire.Cf
  refine le_trans (abs_sub _ _) ?_
  rw [mul_assoc]
  refine le_trans ?_ h4
  rw [add_mul]
  linarith

/-! ## The Gamma part needs decay of the Fourier transform -/

/-- The Gamma weight times the transform is square integrable. -/
def Reg (g : ℝ → ℝ) : Prop :=
  Integrable (fun r : ℝ => (‖FT g r‖ * |gammaBracket r|) ^ 2)

lemma R_rep_of_reg (g : D) (hr : Reg (g : ℝ → ℝ)) :
    Summable (fun j => RD g (md j) ^ 2)
      ∧ ∀ f : D, HasSum (fun j => RD g (md j) * coef (f : ℝ → ℝ) j) (RD g f) := by
  have W0 := Wsum_nonneg
  have G0 := normSq_nn (g : ℝ → ℝ)
  set A : ℝ := ∫ r : ℝ, (‖FT (g : ℝ → ℝ) r‖ * |gammaBracket r|) ^ 2 with hA
  have A0 : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have K0 : 0 ≤ (A + 1) + Wsum * (normSq (g : ℝ → ℝ) + 1) :=
    add_nonneg (by linarith) (mul_nonneg W0 (by linarith))
  refine rep (RD g) _ K0 fun f t ht => ?_
  show |R (g : ℝ → ℝ) (f : ℝ → ℝ)| ≤ _
  have F0 := normSq_nn (f : ℝ → ℝ)
  have h2 := prime_bound g.2 f.2 t ht
  have h3 := mul_le_mul_of_nonneg_left
    (absorb t (normSq (g : ℝ → ℝ)) (normSq (f : ℝ → ℝ)) ht G0 F0) W0
  have plan := TailWire.plan f.2
  have gam : |∫ r : ℝ, gammaInt (g : ℝ → ℝ) (f : ℝ → ℝ) r|
      ≤ (t * A + (2 * Real.pi * normSq (f : ℝ → ℝ)) / t) / 2 := by
    have i1 : Integrable (fun r : ℝ => t * (‖FT (g : ℝ → ℝ) r‖ * |gammaBracket r|) ^ 2) :=
      hr.const_mul t
    have i2 : Integrable (fun r : ℝ => ‖FT (f : ℝ → ℝ) r‖ ^ 2 / t) := plan.1.div_const t
    have i3 : Integrable (fun r : ℝ => (t * (‖FT (g : ℝ → ℝ) r‖ * |gammaBracket r|) ^ 2
        + ‖FT (f : ℝ → ℝ) r‖ ^ 2 / t) / 2) := (i1.add i2).div_const 2
    have ig := gamma_int g.2 f.2
    refine le_trans abs_integral_le_integral_abs
      (le_trans (integral_mono ig.abs i3 fun r => ?_) (le_of_eq ?_))
    · have b1 : |gammaInt (g : ℝ → ℝ) (f : ℝ → ℝ) r|
          ≤ |(‖FT (g : ℝ → ℝ) r‖ * |gammaBracket r|) * ‖FT (f : ℝ → ℝ) r‖| := by
        unfold gammaInt
        rw [abs_mul]
        have c : |(FT (g : ℝ → ℝ) (r : ℂ) * conj (FT (f : ℝ → ℝ) (r : ℂ))).re|
            ≤ ‖FT (g : ℝ → ℝ) r‖ * ‖FT (f : ℝ → ℝ) r‖ := by
          refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
          rw [norm_mul, RCLike.norm_conj]
        refine (mul_le_mul_of_nonneg_right c (abs_nonneg _)).trans (le_of_eq ?_)
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _))
          (norm_nonneg _))]
        ring
      exact b1.trans (amgm t _ _ ht)
    · rw [integral_div, integral_add i1 i2, integral_const_mul, integral_div, plan.2]
  have pp : (0:ℝ) < 2 * Real.pi := Real.two_pi_pos
  have g1 : |(1 / (2 * Real.pi)) * ∫ r : ℝ, gammaInt (g : ℝ → ℝ) (f : ℝ → ℝ) r|
      ≤ (A + 1) * (t + normSq (f : ℝ → ℝ) / t) := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr pp)]
    refine (mul_le_mul_of_nonneg_left gam (one_div_pos.mpr pp).le).trans ?_
    have e : 1 / (2 * Real.pi) * ((t * A + (2 * Real.pi * normSq (f : ℝ → ℝ)) / t) / 2)
        = t * A / (4 * Real.pi) + normSq (f : ℝ → ℝ) / t / 2 := by
      have := Real.pi_ne_zero
      field_simp
      ring
    rw [e]
    have p1 : (1:ℝ) ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]
    have b1 : t * A / (4 * Real.pi) ≤ t * A :=
      div_le_self (mul_nonneg ht.le A0) p1
    have q : 0 ≤ normSq (f : ℝ → ℝ) / t := div_nonneg F0 ht.le
    have q2 : 0 ≤ A * (normSq (f : ℝ → ℝ) / t) := mul_nonneg A0 q
    have e2 : (A + 1) * (t + normSq (f : ℝ → ℝ) / t)
        = t * A + t + A * (normSq (f : ℝ → ℝ) / t) + normSq (f : ℝ → ℝ) / t := by ring
    linarith
  unfold R
  refine le_trans (abs_sub _ _) ?_
  rw [add_mul, mul_assoc Wsum]
  linarith

lemma gamma_up : ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ,
    |gammaBracket r| ≤ K * (Real.log 2 + Real.log (1 + |r|)) := by
  obtain ⟨K, hK, hb⟩ := LogCarrierGammaGrowth.gamma_logWeight_bound
  refine ⟨K, hK, fun r => ?_⟩
  show |Zeta23.EF.gammaBracket r| ≤ _
  have h := hb (r / (2 * Real.pi))
  have e : 2 * Real.pi * (r / (2 * Real.pi)) = r := by
    have := Real.pi_ne_zero
    field_simp
  rw [e] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hK)
  unfold V08I.logWeight
  rw [e]
  have hr := abs_nonneg r
  rw [← Real.log_mul (by norm_num) (by positivity)]
  exact Real.log_le_log (by positivity) (by linarith)

lemma reg_of_decay {g : ℝ → ℝ} (hg : Dom g) (hi : Integrable g) (M : ℝ)
    (hM : ∀ r : ℝ, r ≠ 0 → ‖FT g r‖ ≤ M / |r|) : Reg g := by
  obtain ⟨K, hK, hb⟩ := gamma_up
  set B : ℝ := ∫ u, ‖g u‖ with hB
  set C : ℝ := K ^ 2 * (16 * (8:ℝ) ^ (1/4 : ℝ)) * (2 * (B ^ 2 + M ^ 2)) with hC
  have hI : Integrable (fun r : ℝ => (1 + ‖r‖ ^ 2) ^ (-(3/2 : ℝ) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by rw [Module.finrank_self]; norm_num)
  have cont : Continuous (fun r : ℝ => (‖FT g r‖ * |gammaBracket r|) ^ 2) := by
    have c1 := ReturnBridge.FT_continuous hg
    have c2 : Continuous gammaBracket := WeilDefect.neutralActualZetaGammaBracket_continuous
    exact (c1.norm.mul c2.abs).pow 2
  refine (hI.const_mul C).mono' cont.aestronglyMeasurable
    (Eventually.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
  have q1 : (0:ℝ) < 1 + r ^ 2 := by positivity
  have N1 : ‖FT g r‖ ^ 2 ≤ 2 * (B ^ 2 + M ^ 2) / (1 + r ^ 2) := by
    rw [le_div_iff₀ q1]
    have n0 : 0 ≤ ‖FT g r‖ := norm_nonneg _
    by_cases h : |r| ≤ 1
    · have b : ‖FT g r‖ ≤ B := FT_boundG hi r
      have b2 : ‖FT g r‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ n0 b 2
      have r2 : r ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) h
      have := mul_le_mul b2 (show 1 + r ^ 2 ≤ 2 by linarith) q1.le (sq_nonneg _)
      nlinarith [sq_nonneg M]
    · have h1 : 1 < |r| := lt_of_not_ge h
      have r0 : r ≠ 0 := by
        intro e
        rw [e, abs_zero] at h1
        linarith
      have b := hM r r0
      rw [le_div_iff₀ (by linarith : (0:ℝ) < |r|)] at b
      have b2 : (‖FT g r‖ * |r|) ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg n0 (abs_nonneg _)) b 2
      rw [mul_pow, sq_abs] at b2
      have r2 : 1 ≤ r ^ 2 := by
        rw [← sq_abs]
        exact one_le_pow₀ h1.le
      have := mul_le_mul_of_nonneg_left (show 1 + r ^ 2 ≤ 2 * r ^ 2 by linarith)
        (sq_nonneg ‖FT g r‖)
      nlinarith [sq_nonneg B]
  have G1 : gammaBracket r ^ 2
      ≤ K ^ 2 * (16 * (8:ℝ) ^ (1/4 : ℝ)) * (1 + r ^ 2) ^ (1/4 : ℝ) := by
    set y : ℝ := 2 * (1 + |r|) with hy
    have y0 : 0 ≤ y := by positivity
    have eL : Real.log 2 + Real.log (1 + |r|) = Real.log y := by
      rw [hy, Real.log_mul (by norm_num) (by positivity)]
    have L0 : 0 ≤ Real.log y := by
      refine Real.log_nonneg ?_
      have := abs_nonneg r
      linarith
    have L1 : Real.log y ≤ y ^ (1/4 : ℝ) / (1/4) := Real.log_le_rpow_div y0 (by norm_num)
    have L2 : Real.log y ^ 2 ≤ 16 * (y ^ 2) ^ (1/4 : ℝ) := by
      refine (pow_le_pow_left₀ L0 L1 2).trans (le_of_eq ?_)
      have e : (y ^ (1/4 : ℝ)) ^ 2 = (y ^ 2) ^ (1/4 : ℝ) := by
        rw [← Real.rpow_natCast (y ^ (1/4 : ℝ)) 2, ← Real.rpow_mul y0,
          ← Real.rpow_natCast y 2, ← Real.rpow_mul y0, mul_comm]
      rw [div_pow, e]
      ring
    have y2 : y ^ 2 ≤ 8 * (1 + r ^ 2) := by
      have := sq_nonneg (|r| - 1)
      have e : |r| ^ 2 = r ^ 2 := sq_abs r
      rw [hy]
      nlinarith
    have L3 : (y ^ 2) ^ (1/4 : ℝ) ≤ (8:ℝ) ^ (1/4 : ℝ) * (1 + r ^ 2) ^ (1/4 : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) q1.le]
      exact Real.rpow_le_rpow (sq_nonneg _) y2 (by norm_num)
    have h := hb r
    rw [eL] at h
    have h2 : |gammaBracket r| ^ 2 ≤ (K * Real.log y) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, mul_pow] at h2
    refine h2.trans ?_
    rw [mul_assoc (K ^ 2), mul_assoc 16]
    exact mul_le_mul_of_nonneg_left
      (L2.trans (mul_le_mul_of_nonneg_left L3 (by norm_num))) (sq_nonneg _)
  have P1 : (1 + r ^ 2) ^ (-(3/2 : ℝ) / 2) = (1 + r ^ 2) ^ (1/4 : ℝ) / (1 + r ^ 2) := by
    have e : (-(3/2 : ℝ) / 2) = 1/4 - 1 := by norm_num
    rw [e, Real.rpow_sub q1, Real.rpow_one]
  rw [mul_pow, sq_abs, P1]
  have num : 0 ≤ 2 * (B ^ 2 + M ^ 2) / (1 + r ^ 2) :=
    div_nonneg (by positivity) q1.le
  refine (mul_le_mul N1 G1 (sq_nonneg _) num).trans (le_of_eq ?_)
  rw [hC]
  field_simp

lemma ft_decay (h h' : ℝ → ℝ) (hd : ∀ x, HasDerivAt h (h' x) x) (hc : Continuous h')
    (r : ℝ) (hr : r ≠ 0) :
    ‖FT ((Icc (-a) a).indicator h) r‖
      ≤ (|h a| + |h (-a)| + ∫ x in (-a)..a, |h' x|) / |r| := by
  have ha : (-a) ≤ a := by
    have : 0 < a := by unfold a; norm_num
    linarith
  set w : ℂ := Complex.I * (r : ℂ) with hw
  set E : ℝ → ℂ := fun u => Complex.exp (w * (u : ℂ)) with hE
  have e1 : FT ((Icc (-a) a).indicator h) r = ∫ u in (-a)..a, (h u : ℂ) * E u := by
    unfold FT
    rw [intervalIntegral.integral_of_le ha, ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ Icc (-a) a
    · simp only [indicator_of_mem hu, hE, hw]
    · simp only [indicator_of_notMem hu, Complex.ofReal_zero, zero_mul]
  have dE : ∀ u : ℝ, HasDerivAt E (w * E u) u := by
    intro u
    have c := ((hasDerivAt_id u).ofReal_comp.const_mul w).cexp
    refine c.congr_deriv ?_
    simp only [hE, id_eq, Complex.ofReal_one, mul_one]
    ring
  have cE : Continuous E := by
    rw [hE]
    fun_prop
  have ch : Continuous h :=
    continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have i1 : IntervalIntegrable (fun u => (h' u : ℂ) * E u) volume (-a) a :=
    ((Complex.continuous_ofReal.comp hc).mul cE).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun u => (h u : ℂ) * (w * E u)) volume (-a) a :=
    ((Complex.continuous_ofReal.comp ch).mul (continuous_const.mul cE)).intervalIntegrable _ _
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u (_ : u ∈ uIcc (-a) a) => (hd u).ofReal_comp.mul (dE u)) (i1.add i2)
  rw [intervalIntegral.integral_add i1 i2] at ftc
  have e2 : (∫ u in (-a)..a, (h u : ℂ) * (w * E u))
      = w * ∫ u in (-a)..a, (h u : ℂ) * E u := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    ring
  rw [e2, ← e1] at ftc
  have nE : ∀ u : ℝ, ‖E u‖ = 1 := by
    intro u
    have e : w * (u : ℂ) = ((r * u : ℝ) : ℂ) * Complex.I := by
      rw [hw]
      push_cast
      ring
    simp only [hE]
    rw [e, Complex.norm_exp_ofReal_mul_I]
  have nw : ‖w‖ = |r| := by
    rw [hw, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
  have key : w * FT ((Icc (-a) a).indicator h) r
      = (h a : ℂ) * E a - (h (-a) : ℂ) * E (-a) - ∫ u in (-a)..a, (h' u : ℂ) * E u := by
    simp only [Pi.mul_apply] at ftc
    rw [← ftc]
    ring
  have b1 : ‖∫ u in (-a)..a, (h' u : ℂ) * E u‖ ≤ ∫ x in (-a)..a, |h' x| := by
    refine (intervalIntegral.norm_integral_le_integral_norm ha).trans (le_of_eq ?_)
    congr 1
    funext u
    rw [norm_mul, nE, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have b2 : ∀ x y : ℝ, ‖(h x : ℂ) * E y‖ = |h x| := by
    intro x y
    rw [norm_mul, nE, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have n := congrArg (fun z : ℂ => ‖z‖) key
  simp only [norm_mul, nw] at n
  rw [le_div_iff₀ (abs_pos.mpr hr), mul_comm, n]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) b1)
  rw [b2, b2]

lemma reg_mode (j : ℕ) : Reg (mode j) := by
  set k : ℝ := Real.pi * j / (2*a) with hk
  set h : ℝ → ℝ := fun x => Real.sin (k * (x + a)) / Real.sqrt a with hh
  set h' : ℝ → ℝ := fun x => Real.cos (k * (x + a)) * k / Real.sqrt a with hh'
  have e : mode j = (Icc (-a) a).indicator h := rfl
  have hd : ∀ x, HasDerivAt h (h' x) x := by
    intro x
    have h1 : HasDerivAt (fun y => k * (y + a)) k x := by
      simpa using ((hasDerivAt_id x).add_const a).const_mul k
    exact h1.sin.div_const _
  have hc : Continuous h' := by
    rw [hh']
    fun_prop
  refine reg_of_decay (mode_dom j) (mode_integrable j)
    (|h a| + |h (-a)| + ∫ x in (-a)..a, |h' x|) fun r hr => ?_
  rw [e]
  exact ft_decay h h' hd hc r hr

lemma reg_pole (e : Bool) : Reg (poleFn e) := by
  refine reg_of_decay (pole_dom e) (pole_integrable e)
    (|P e a| + |P e (-a)| + ∫ x in (-a)..a, |P' e x|) fun r hr => ?_
  rw [pole_ind]
  exact ft_decay (P e) (P' e) (P_deriv e) (P'_cont e) r hr

/-! ## The functions with a representation form a subspace -/

def Rp (g : D) : Prop :=
  Summable (fun j => RD g (md j) ^ 2)
    ∧ ∀ f : D, HasSum (fun j => RD g (md j) * coef (f : ℝ → ℝ) j) (RD g f)

lemma sq_add_summable {x y : ℕ → ℝ} (hx : Summable (fun j => x j ^ 2))
    (hy : Summable (fun j => y j ^ 2)) : Summable (fun j => (x j + y j) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => ?_)
    ((hx.mul_left 2).add (hy.mul_left 2))
  have := sq_nonneg (x j - y j)
  nlinarith

noncomputable def RepS : Submodule ℝ D where
  carrier := {g | Rp g}
  add_mem' := by
    intro g g' h h'
    have e : ∀ f : D, RD (g + g') f = RD g f + RD g' f := fun f => by
      rw [map_add, LinearMap.add_apply]
    refine ⟨(sq_add_summable h.1 h'.1).congr fun j => by rw [e], fun f => ?_⟩
    rw [e]
    exact ((h.2 f).add (h'.2 f)).congr_fun fun j => by rw [e, add_mul]
  zero_mem' := by
    have e : ∀ f : D, RD 0 f = 0 := fun f => by rw [map_zero, LinearMap.zero_apply]
    refine ⟨summable_zero.congr fun j => by rw [e]; ring, fun f => ?_⟩
    rw [e]
    exact hasSum_zero.congr_fun fun j => by rw [e, zero_mul]
  smul_mem' := by
    intro c g h
    have e : ∀ f : D, RD (c • g) f = c * RD g f := fun f => by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    refine ⟨(h.1.mul_left (c ^ 2)).congr fun j => by rw [e, mul_pow], fun f => ?_⟩
    rw [e]
    exact ((h.2 f).mul_left c).congr_fun fun j => by rw [e, mul_assoc]

lemma md_rep (j : ℕ) : md j ∈ RepS := R_rep_of_reg (md j) (reg_mode j)

variable (F : Frame)

lemma gen_rep (g : Gen F) : (gen F g : D) ∈ RepS := by
  rcases g with (i | j) | u
  · exact md_rep (F.idx i)
  · exact md_rep (F.bank j)
  · exact R_rep_of_reg ⟨poleFn F.even, pole_dom F.even⟩ (reg_pole F.even)

lemma comb_rep (x : Gen F → ℝ) : (comb F x : D) ∈ RepS := by
  unfold comb
  rw [Submodule.coe_sum]
  exact RepS.sum_mem fun g _ => RepS.smul_mem (x g) (gen_rep F g)

lemma V_rep (z : Fin F.n → ℝ) : (V F z : D) ∈ RepS := by
  rw [V_eq]
  exact comb_rep F _

lemma f0_rep (d : Fin F.n → ℝ) : (f0 F d : D) ∈ RepS := by
  rw [f0_eq]
  exact comb_rep F _

/-! ## Pole-null tail elements -/

/-- The frequencies a tail element can carry. -/
def Tl (j : ℕ) : Prop := 1 ≤ j ∧ -((-1 : ℝ) ^ j) = F.s ∧ ∀ i, j ≠ F.idx i

lemma coef_off (r : paritySub D F.s) (hr : r ∈ T F) (j : ℕ) (h : ¬ Tl F j) :
    coef ((r : D) : ℝ → ℝ) j = 0 := by
  rcases Nat.eq_zero_or_pos j with h0 | hj
  · subst h0
    exact TailWire.coef_mode_zero _
  have hj' : 1 ≤ j := hj
  by_cases hp : -((-1 : ℝ) ^ j) = F.s
  · obtain ⟨i, hi⟩ : ∃ i, j = F.idx i := by
      by_contra hc
      exact h ⟨hj', hp, fun i e => hc ⟨i, e⟩⟩
    rw [hi]
    exact ((mem_T F r).mp hr).2 i
  · have hs : F.s * -((-1 : ℝ) ^ j) = -1 := by
      have s1 : F.s = 1 ∨ F.s = -1 := by
        rw [F.hs]
        cases F.even <;> simp
      rcases neg_one_pow_eq_or ℝ j with h1 | h1 <;> rcases s1 with s2 | s2
      · rw [h1, s2]
        norm_num
      · exact False.elim (hp (by rw [h1, s2]))
      · exact False.elim (hp (by rw [h1, s2]; norm_num))
      · rw [h1, s2]
        norm_num
    have key : coef ((r : D) : ℝ → ℝ) j
        = (F.s * -((-1 : ℝ) ^ j)) * coef ((r : D) : ℝ → ℝ) j := by
      unfold coef
      rw [← integral_const_mul]
      conv_lhs => rw [← integral_neg_eq_self
        (fun x => ((r : D) : ℝ → ℝ) x * mode j x) volume]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show ((r : D) : ℝ → ℝ) (-x) * mode j (-x) = _
      rw [r.2 x, mode_par]
      ring
    rw [hs] at key
    linarith

lemma parseval2 {f g : ℝ → ℝ} (hf : Dom f) (hg : Dom g) :
    HasSum (fun j => coef f j * coef g j) (∫ x, f x * g x) := by
  have hfg := dom_add hf hg
  have h := (((sine_parseval hfg.1 hfg.2.1).sub (sine_parseval hf.1 hf.2.1)).sub
    (sine_parseval hg.1 hg.2.1)).div_const 2
  have i1 : Integrable (fun x => f x ^ 2) := hf.1.integrable_sq
  have i2 : Integrable (fun x => g x ^ 2) := hg.1.integrable_sq
  have i3 : Integrable (fun x => 2 * (f x * g x)) :=
    (hf.1.integrable_mul hg.1).const_mul 2
  have e : normSq (f + g) = normSq f + 2 * (∫ x, f x * g x) + normSq g := by
    unfold normSq
    have p : (fun x => (f + g) x ^ 2)
        = fun x => f x ^ 2 + 2 * (f x * g x) + g x ^ 2 := by
      funext x
      rw [Pi.add_apply]
      ring
    have i4 : Integrable (fun x => f x ^ 2 + 2 * (f x * g x)) := i1.add i3
    rw [p, integral_add i4 i2, integral_add i1 i3, integral_const_mul]
  have v : (normSq (f + g) - normSq f - normSq g) / 2 = ∫ x, f x * g x := by
    rw [e]
    ring
  rw [v] at h
  refine h.congr_fun fun j => ?_
  rw [TailWire.coef_add hf hg]
  ring

lemma coef_pole_c (j : ℕ) : coef (poleFn F.even) j = c F j := by
  unfold coef c
  exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)

lemma pole_null (r : paritySub D F.s) (hr : r ∈ T F) :
    HasSum (fun j => c F j * coef ((r : D) : ℝ → ℝ) j) 0 := by
  have h := parseval2 (pole_dom F.even) (r : D).2
  have z : (∫ x, poleFn F.even x * ((r : D) : ℝ → ℝ) x) = 0 := by
    have m0 := ((mem_T F r).mp hr).1
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)) m0
  rw [z] at h
  exact h.congr_fun fun j => by rw [coef_pole_c]

lemma c_sq : Summable (fun j => c F j ^ 2) :=
  (sine_parseval (pole_dom F.even).1 (pole_dom F.even).2.1).summable.congr
    fun j => by rw [coef_pole_c]

lemma B_T (g r : paritySub D F.s) (hr : r ∈ T F) :
    B (g : D) (r : D) = RD (g : D) (r : D) := by
  show Wb ((g : D) : ℝ → ℝ) ((r : D) : ℝ → ℝ)
    = R ((g : D) : ℝ → ℝ) ((r : D) : ℝ → ℝ)
  have pg : ∀ x, ((g : D) : ℝ → ℝ) (-x) = sg F.even * ((g : D) : ℝ → ℝ) x := by
    rw [sg_s]
    exact g.2
  have pr : ∀ x, ((r : D) : ℝ → ℝ) (-x) = sg F.even * ((r : D) : ℝ → ℝ) x := by
    rw [sg_s]
    exact r.2
  have m0 : (∫ x, ((r : D) : ℝ → ℝ) x * poleFn F.even x) = 0 := ((mem_T F r).mp hr).1
  rw [Wb_split, pole_term (g : D).2 (r : D).2 F.even pg pr, m0, mul_zero, zero_add]

/-! ## The coefficients -/

/-- The response residual as a linear function of the low vector, at frequency `j`. -/
noncomputable def phi (Q : Matrix (Fin F.N) (Fin F.n) ℝ) (lam : Fin F.n → ℝ) (j : ℕ) :
    (Fin F.n → ℝ) →ₗ[ℝ] ℝ :=
  (RD.flip (md j)).comp ((paritySub D F.s).subtype.comp (V F))
    - (TailWire.CD.flip (md j)).comp ((paritySub D F.s).subtype.comp (M F Q))
    - c F j • ∑ i, lam i • (LinearMap.proj i : (Fin F.n → ℝ) →ₗ[ℝ] ℝ)

lemma phi_apply (Q : Matrix (Fin F.N) (Fin F.n) ℝ) (lam : Fin F.n → ℝ) (j : ℕ)
    (z : Fin F.n → ℝ) :
    phi F Q lam j z = RD (V F z : D) (md j) - TailWire.CD (M F Q z : D) (md j)
      - c F j * ∑ i, lam i * z i := by
  unfold phi
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.flip_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.proj_apply, smul_eq_mul,
    Submodule.coe_subtype]

/-- Response coefficients. `lam` is a free multiple of the pole coefficients. -/
noncomputable def Zc (Q : Matrix (Fin F.N) (Fin F.n) ℝ) (lam : Fin F.n → ℝ)
    (j : ℕ) (i : Fin F.n) : ℝ :=
  if Tl F j then phi F Q lam j (fun k => if i = k then 1 else 0) else 0

lemma Zc_sum (Q : Matrix (Fin F.N) (Fin F.n) ℝ) (lam : Fin F.n → ℝ) (j : ℕ)
    (z : Fin F.n → ℝ) :
    ∑ i, Zc F Q lam j i * z i = if Tl F j then phi F Q lam j z else 0 := by
  unfold Zc
  by_cases h : Tl F j
  · simp only [if_pos h]
    rw [LinearMap.pi_apply_eq_sum_univ (phi F Q lam j) z]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, mul_comm]
  · simp only [if_neg h, zero_mul, Finset.sum_const_zero]

/-- Trial residual coefficients. `mu` is a free multiple of the pole coefficients. -/
noncomputable def ec' (q : Fin F.N → ℝ) (d : Fin F.n → ℝ) (mu : ℝ) (j : ℕ) : ℝ :=
  if Tl F j then RD (f0 F d : D) (md j) + TailWire.CD (qhat F q : D) (md j) - mu * c F j
  else 0

/-! ## The two identities -/

theorem cross_rep (Q : Matrix (Fin F.N) (Fin F.n) ℝ) (lam : Fin F.n → ℝ)
    (z : Fin F.n → ℝ) (r : paritySub D F.s) (hr : r ∈ T F) :
    B (V F z : D) (r : D) - TailWire.C F.s (M F Q z) r
      = ∑' j, (∑ i, Zc F Q lam j i * z i) * coef ((r : D) : ℝ → ℝ) j := by
  have h1 := (V_rep F z).2 (r : D)
  have h2 := (C_rep (M F Q z : D)).2 (r : D)
  have h3 := (pole_null F r hr).mul_left (∑ i, lam i * z i)
  have h := (h1.sub h2).sub h3
  rw [mul_zero, sub_zero] at h
  have e : B (V F z : D) (r : D) - TailWire.C F.s (M F Q z) r
      = RD (V F z : D) (r : D) - TailWire.CD (M F Q z : D) (r : D) := by
    rw [B_T F (V F z) r hr]
    rfl
  rw [e]
  refine ((h.congr_fun fun j => ?_).tsum_eq).symm
  rw [Zc_sum]
  by_cases ht : Tl F j
  · rw [if_pos ht, phi_apply]
    ring
  · rw [if_neg ht, coef_off F r hr j ht]
    ring

theorem high_rep (q : Fin F.N → ℝ) (d : Fin F.n → ℝ) (mu : ℝ)
    (r : paritySub D F.s) (hr : r ∈ T F) :
    B (f0 F d : D) (r : D) + TailWire.C F.s (qhat F q) r
      = ∑' j, ec' F q d mu j * coef ((r : D) : ℝ → ℝ) j := by
  have h1 := (f0_rep F d).2 (r : D)
  have h2 := (C_rep (qhat F q : D)).2 (r : D)
  have h3 := (pole_null F r hr).mul_left mu
  have h := (h1.add h2).sub h3
  rw [mul_zero, sub_zero] at h
  have e : B (f0 F d : D) (r : D) + TailWire.C F.s (qhat F q) r
      = RD (f0 F d : D) (r : D) + TailWire.CD (qhat F q : D) (r : D) := by
    rw [B_T F (f0 F d) r hr]
    rfl
  rw [e]
  refine ((h.congr_fun fun j => ?_).tsum_eq).symm
  unfold ec'
  by_cases ht : Tl F j
  · rw [if_pos ht]
    ring
  · rw [if_neg ht, coef_off F r hr j ht]
    ring

lemma three_sq {x y w u : ℕ → ℝ} (hx : Summable (fun j => x j ^ 2))
    (hy : Summable (fun j => y j ^ 2)) (hw : Summable (fun j => w j ^ 2))
    (hu : ∀ j, u j = x j + y j + w j ∨ u j = 0) : Summable (fun j => u j ^ 2) := by
  have h := sq_add_summable (sq_add_summable hx hy) hw
  refine Summable.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => ?_) h
  rcases hu j with e | e
  · rw [e]
  · rw [e, zero_pow two_ne_zero]
    exact sq_nonneg _

theorem cross_summable (Q : Matrix (Fin F.N) (Fin F.n) ℝ) (lam : Fin F.n → ℝ)
    (z : Fin F.n → ℝ) :
    Summable (fun j => (∑ i, Zc F Q lam (j + 2049) i * z i) ^ 2) := by
  have all : Summable (fun j => (∑ i, Zc F Q lam j i * z i) ^ 2) := by
    refine three_sq (x := fun j => RD (V F z : D) (md j))
      (y := fun j => -TailWire.CD (M F Q z : D) (md j))
      (w := fun j => -(∑ i, lam i * z i) * c F j) (V_rep F z).1 ?_ ?_ fun j => ?_
    · exact (C_rep (M F Q z : D)).1.congr fun j => (neg_sq _).symm
    · exact ((c_sq F).mul_left ((∑ i, lam i * z i) ^ 2)).congr fun j => by ring
    · rw [Zc_sum]
      by_cases ht : Tl F j
      · left
        rw [if_pos ht, phi_apply]
        ring
      · right
        exact if_neg ht
  exact (summable_nat_add_iff (f := fun j => (∑ i, Zc F Q lam j i * z i) ^ 2) 2049).mpr all

theorem high_summable (q : Fin F.N → ℝ) (d : Fin F.n → ℝ) (mu : ℝ) :
    Summable (fun j => ec' F q d mu (j + 2049) ^ 2) := by
  have all : Summable (fun j => ec' F q d mu j ^ 2) := by
    refine three_sq (x := fun j => RD (f0 F d : D) (md j))
      (y := fun j => TailWire.CD (qhat F q : D) (md j))
      (w := fun j => -mu * c F j) (f0_rep F d).1 (C_rep (qhat F q : D)).1 ?_ fun j => ?_
    · exact ((c_sq F).mul_left (mu ^ 2)).congr fun j => by ring
    · unfold ec'
      by_cases ht : Tl F j
      · left
        rw [if_pos ht]
        ring
      · right
        exact if_neg ht
  exact (summable_nat_add_iff (f := fun j => ec' F q d mu j ^ 2) 2049).mpr all

/-! ## The coefficients in closed form -/

noncomputable def mom (e : Bool) : Option ℕ → ℝ
  | some i => cm e i
  | none => Bm e

lemma R_entry (e : Bool) (l : Option ℕ) (hl : Good e l) (j : ℕ) (hj : 1 ≤ j)
    (hej : -((-1 : ℝ) ^ j) = sg e) :
    R (fn e l) (mode j) = bE e l (some j) - 2 * sg e * mom e l * cm e j := by
  have hg : Good e (some j) := fun k hk => by
    obtain rfl : j = k := Option.some.inj hk
    exact ⟨hj, hej⟩
  have h : Wb (fn e l) (mode j) = bE e l (some j) := B_entry e l (some j) hl hg
  have mj : (∫ x, mode j x * poleFn e x) = cm e j := by
    rw [pole_moment e j hej]
    unfold cm
    ring
  have key : poleB (fn e l) (mode j) = 2 * sg e * mom e l * cm e j := by
    rcases l with _ | i
    · show poleB (poleFn e) (mode j) = 2 * sg e * Bm e * cm e j
      have mass : (∫ x, poleFn e x * poleFn e x) = Bm e := by
        unfold Bm
        rw [← pole_mass e]
        exact integral_congr_ae (Eventually.of_forall fun x => (sq _).symm)
      rw [pole_term (pole_dom e) (mode_dom j) e (pole_par e) (mode_pole_par hej), mass, mj]
    · show poleB (mode i) (mode j) = 2 * sg e * cm e i * cm e j
      have hi := hl i rfl
      have mi : (∫ x, mode i x * poleFn e x) = cm e i := by
        rw [pole_moment e i hi.2]
        unfold cm
        ring
      rw [pole_term (mode_dom i) (mode_dom j) e (mode_pole_par hi.2) (mode_pole_par hej),
        mi, mj]
  rw [Wb_split, key] at h
  linarith

lemma C_value (e : Bool) (l : Option ℕ) (hl : Good e l) (j : ℕ) (hj : 1 ≤ j)
    (hej : -((-1 : ℝ) ^ j) = sg e) :
    TailWire.Cf (fn e l) (mode j) = cE e l (some j) := by
  have hg : Good e (some j) := fun k hk => by
    obtain rfl : j = k := Option.some.inj hk
    exact ⟨hj, hej⟩
  exact C_entry e l (some j) hl hg

/-! ## The input without the identities -/

/-- `Coeffs` with the coefficients defined, and the two identities and the two summability
conditions no longer assumed. -/
structure Bounds (F : Frame) (ρ uMax xMax : ℝ) where
  Q : Matrix (Fin F.N) (Fin F.n) ℝ
  q : Fin F.N → ℝ
  d : Fin F.n → ℝ
  lam : Fin F.n → ℝ
  mu : ℝ
  Hm : (Fin F.n → ℝ) → ℝ
  β : ℝ
  beta_nonneg : 0 ≤ β
  Hfloor : ∃ h : ℝ, 0 < h ∧ ∀ z, h * ∑ i, z i ^ 2 ≤ Hm z
  corrected : ∀ z, Hm z ≤
    B (V F z : D) (V F z : D) - 2 * B (V F z : D) (M F Q z : D)
      + TailWire.C F.s (M F Q z) (M F Q z)
  p : ℝ
  τ : ℝ
  cross_prefix : ∀ z, ∑ j ∈ range 2049, (∑ i, Zc F Q lam j i * z i) ^ 2 / wt j ≤ p * Hm z
  cross_tail : ∀ z : Fin F.n → ℝ,
    ∑' j, (∑ i, Zc F Q lam (j + 2049) i * z i) ^ 2 ≤ τ * Hm z
  cross_ratio : p + τ / dc ≤ ρ
  t : ℝ
  high_tail : ∑' j, ec' F q d mu (j + 2049) ^ 2 ≤ t
  low_residual : ∀ z,
    (B (f0 F d : D) (V F z : D) - B (f0 F d : D) (M F Q z : D)
      + B (V F z : D) (qhat F q : D) - TailWire.C F.s (qhat F q) (M F Q z))^2
      ≤ β * Hm z
  value_pos : 0 < B (f0 F d : D) (f0 F d : D) + 2 * B (f0 F d : D) (qhat F q : D)
    + TailWire.C F.s (qhat F q) (qhat F q)
  U_le : ∑ j ∈ range 2049, ec' F q d mu j ^ 2 / wt j + t / dc
    ≤ uMax * (B (f0 F d : D) (f0 F d : D) + 2 * B (f0 F d : D) (qhat F q : D)
      + TailWire.C F.s (qhat F q) (qhat F q))
  beta_le : β ≤ (1 - ρ) * xMax
    * (B (f0 F d : D) (f0 F d : D) + 2 * B (f0 F d : D) (qhat F q : D)
      + TailWire.C F.s (qhat F q) (qhat F q))

noncomputable def Bounds.coeffs {F : Frame} {ρ uMax xMax : ℝ} (K : Bounds F ρ uMax xMax) :
    Coeffs F ρ uMax xMax where
  Q := K.Q
  q := K.q
  d := K.d
  Hm := K.Hm
  β := K.β
  beta_nonneg := K.beta_nonneg
  Hfloor := K.Hfloor
  corrected := K.corrected
  Z := Zc F K.Q K.lam
  p := K.p
  τ := K.τ
  cross_rep := fun z r hr => Represent.cross_rep F K.Q K.lam z r hr
  cross_prefix := K.cross_prefix
  cross_summable := Represent.cross_summable F K.Q K.lam
  cross_tail := K.cross_tail
  cross_ratio := K.cross_ratio
  e := ec' F K.q K.d K.mu
  t := K.t
  high_rep := fun r hr => Represent.high_rep F K.q K.d K.mu r hr
  high_summable := Represent.high_summable F K.q K.d K.mu
  high_tail := K.high_tail
  low_residual := K.low_residual
  value_pos := K.value_pos
  U_le := K.U_le
  beta_le := K.beta_le

/-- CONDITIONAL on the two `Bounds` inputs only. -/
theorem fixed_collar_from_bounds
    (even : Bounds evenFrame (51/100) (43/100) (1 / 100000000000000000000))
    (odd : Bounds oddFrame (45/100) (39/100) (1 / 100000000000000000000)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f, Dom f → ε * (normSq f + elog f) ≤ Wlit f :=
  fixed_collar_from_coeffs even.coeffs odd.coeffs

end CRALP.Represent

#print axioms CRALP.Represent.rep
#print axioms CRALP.Represent.C_rep
#print axioms CRALP.Represent.reg_mode
#print axioms CRALP.Represent.reg_pole
#print axioms CRALP.Represent.cross_rep
#print axioms CRALP.Represent.high_rep
#print axioms CRALP.Represent.cross_summable
#print axioms CRALP.Represent.high_summable
#print axioms CRALP.Represent.R_entry
#print axioms CRALP.Represent.fixed_collar_from_bounds
