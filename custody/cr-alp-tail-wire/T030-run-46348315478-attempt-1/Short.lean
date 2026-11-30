import TailWire

/-! The five short sector fields (response in the tail, trial in the tail, trial moment,
splitting, frame bound), with the response, trial and pole trial built from coefficients.
The final theorem then takes the smaller input `Core`. -/

namespace CRALP.Short

open MeasureTheory Set Finset CRALP.Assembly CRALP.Attachment CRALP.Tail

/-! ## Sine modes are orthonormal -/

lemma cos_int (k : ℤ) (hk : k ≠ 0) :
    ∫ x in (-a)..a, Real.cos (k * (Real.pi / (2*a)) * (x + a)) = 0 := by
  have ha : a ≠ 0 := by unfold a; norm_num
  have hw : (k : ℝ) * (Real.pi / (2*a)) ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hk)
      (div_ne_zero Real.pi_ne_zero (mul_ne_zero two_ne_zero ha))
  have hd : ∀ x ∈ uIcc (-a) a, HasDerivAt
      (fun y => Real.sin (k * (Real.pi / (2*a)) * (y + a)) / (k * (Real.pi / (2*a))))
      (Real.cos (k * (Real.pi / (2*a)) * (x + a))) x := by
    intro x _
    have h1 : HasDerivAt (fun y => (k : ℝ) * (Real.pi / (2*a)) * (y + a))
        ((k : ℝ) * (Real.pi / (2*a))) x := by
      simpa using ((hasDerivAt_id x).add_const a).const_mul ((k : ℝ) * (Real.pi / (2*a)))
    have h2 := h1.sin.div_const ((k : ℝ) * (Real.pi / (2*a)))
    rwa [mul_div_cancel_right₀ _ hw] at h2
  have hc : IntervalIntegrable (fun x => Real.cos (k * (Real.pi / (2*a)) * (x + a)))
      volume (-a) a := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc]
  have e1 : (k : ℝ) * (Real.pi / (2*a)) * (a + a) = (k : ℝ) * Real.pi := by
    field_simp
    ring
  have e2 : (k : ℝ) * (Real.pi / (2*a)) * (-a + a) = 0 := by ring
  rw [e1, e2, Real.sin_int_mul_pi, Real.sin_zero]
  simp

lemma mode_ortho (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    ∫ x, mode i x * mode j x = if i = j then 1 else 0 := by
  have ha : 0 < a := by unfold a; norm_num
  have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
  have hs : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  rw [supp_int (fun x => mode i x * mode j x) (fun x hx => by rw [mode_supp i hx, zero_mul])]
  have e : EqOn (fun x => mode i x * mode j x)
      (fun x => (Real.cos ((((i:ℤ) - j : ℤ) : ℝ) * (Real.pi / (2*a)) * (x + a))
        - Real.cos ((((i:ℤ) + j : ℤ) : ℝ) * (Real.pi / (2*a)) * (x + a))) / (2*a))
      (uIcc (-a) a) := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    show mode i x * mode j x = _
    unfold mode
    rw [indicator_of_mem hx, indicator_of_mem hx]
    have e1 : (((i:ℤ) - j : ℤ) : ℝ) * (Real.pi / (2*a)) * (x + a)
        = Real.pi * i / (2*a) * (x + a) - Real.pi * j / (2*a) * (x + a) := by
      push_cast
      ring
    have e2 : (((i:ℤ) + j : ℤ) : ℝ) * (Real.pi / (2*a)) * (x + a)
        = Real.pi * i / (2*a) * (x + a) + Real.pi * j / (2*a) * (x + a) := by
      push_cast
      ring
    dsimp only
    rw [e1, e2, Real.cos_sub, Real.cos_add, div_mul_div_comm, hsq]
    field_simp
    ring
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_div]
  have c1 : IntervalIntegrable
      (fun x => Real.cos ((((i:ℤ) - j : ℤ) : ℝ) * (Real.pi / (2*a)) * (x + a)))
      volume (-a) a := by
    apply Continuous.intervalIntegrable
    fun_prop
  have c2 : IntervalIntegrable
      (fun x => Real.cos ((((i:ℤ) + j : ℤ) : ℝ) * (Real.pi / (2*a)) * (x + a)))
      volume (-a) a := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_sub c1 c2, cos_int ((i:ℤ) + j) (by omega)]
  by_cases h : i = j
  · subst h
    simp only [sub_self, Int.cast_zero, zero_mul, Real.cos_zero, if_true,
      intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    rw [div_eq_one_iff_eq (by positivity)]
    ring
  · rw [cos_int ((i:ℤ) - j) (by omega), if_neg h]
    simp

/-! ## The frame data -/

/-- The index data of one parity sector: low modes and response bank. -/
structure Frame where
  s : ℝ
  even : Bool
  n : ℕ
  idx : Fin n → ℕ
  N : ℕ
  bank : Fin N → ℕ
  hs : s = if even then 1 else -1
  idx_par : ∀ i, -((-1 : ℝ) ^ (idx i)) = s
  bank_par : ∀ j, -((-1 : ℝ) ^ (bank j)) = s
  idx_pos : ∀ i, 1 ≤ idx i
  bank_pos : ∀ j, 1 ≤ bank j
  idx_inj : Function.Injective idx
  bank_new : ∀ j i, bank j ≠ idx i

variable (F : Frame)

noncomputable def c (j : ℕ) : ℝ := ∫ y, mode j y * poleFn F.even y

noncomputable def Bp : ℝ := ∫ y, poleFn F.even y ^ 2

noncomputable def st : ℝ := Bp F - ∑ i, c F (F.idx i) ^ 2

noncomputable def modeEl (j : ℕ) (h : -((-1 : ℝ) ^ j) = F.s) : paritySub D F.s :=
  ⟨⟨mode j, mode_dom j⟩, fun x => mode_parity j F.s h x⟩

noncomputable def poleEl : paritySub D F.s :=
  ⟨⟨poleFn F.even, pole_dom F.even⟩, fun x => by
    have h := pole_parity F.even x
    rw [← F.hs] at h
    exact h⟩

noncomputable def lowEl (i : Fin F.n) : paritySub D F.s :=
  modeEl F (F.idx i) (F.idx_par i)

/-- The pole function with its low modes removed. -/
noncomputable def hEl : paritySub D F.s :=
  poleEl F - ∑ i, c F (F.idx i) • lowEl F i

/-- A bank mode made pole-null and kept orthogonal to the low modes. -/
noncomputable def rEl (j : Fin F.N) : paritySub D F.s :=
  modeEl F (F.bank j) (F.bank_par j) - (c F (F.bank j) / st F) • hEl F

noncomputable def projEl (i : Fin F.n) : paritySub D F.s :=
  lowEl F i - (c F (F.idx i) / Bp F) • poleEl F

noncomputable def pair (w : ℝ → ℝ) (hw : MemLp w 2 volume) : paritySub D F.s →ₗ[ℝ] ℝ where
  toFun f := ∫ x, ((f : D) : ℝ → ℝ) x * w x
  map_add' f g := by
    have i1 : Integrable (fun x => ((f : D) : ℝ → ℝ) x * w x) :=
      MemLp.integrable_mul (f : D).2.1 hw
    have i2 : Integrable (fun x => ((g : D) : ℝ → ℝ) x * w x) :=
      MemLp.integrable_mul (g : D).2.1 hw
    rw [← integral_add i1 i2]
    congr 1
    funext x
    show (((f : D) : ℝ → ℝ) x + ((g : D) : ℝ → ℝ) x) * w x = _
    ring
  map_smul' r f := by
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    congr 1
    funext x
    show (r * ((f : D) : ℝ → ℝ) x) * w x = _
    ring

noncomputable def m : paritySub D F.s →ₗ[ℝ] ℝ :=
  pair F (poleFn F.even) (pole_dom F.even).1

noncomputable def low (i : Fin F.n) : paritySub D F.s →ₗ[ℝ] ℝ :=
  pair F (mode (F.idx i)) (mode_dom (F.idx i)).1

noncomputable def T : Submodule ℝ (paritySub D F.s) :=
  LinearMap.ker (m F) ⊓ ⨅ i, LinearMap.ker (low F i)

lemma mem_T (q : paritySub D F.s) : q ∈ T F ↔ m F q = 0 ∧ ∀ i, low F i q = 0 := by
  unfold T
  simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]

noncomputable def V : (Fin F.n → ℝ) →ₗ[ℝ] paritySub D F.s :=
  Fintype.linearCombination ℝ (projEl F)

noncomputable def M (Q : Matrix (Fin F.N) (Fin F.n) ℝ) :
    (Fin F.n → ℝ) →ₗ[ℝ] paritySub D F.s :=
  (Fintype.linearCombination ℝ (rEl F)).comp Q.mulVecLin

noncomputable def qhat (q : Fin F.N → ℝ) : paritySub D F.s := ∑ j, q j • rEl F j

/-- Pole trial: free low sine coefficients, pole coefficient fixed by the moment. -/
noncomputable def f0 (d : Fin F.n → ℝ) : paritySub D F.s :=
  ∑ i, d i • lowEl F i + ((1 - ∑ i, d i * c F (F.idx i)) / Bp F) • poleEl F

/-! ## Pairings -/

lemma lsub (l : paritySub D F.s →ₗ[ℝ] ℝ) (x y : paritySub D F.s) :
    l (x - y) = l x - l y := LinearMap.map_sub l x y

lemma Bp_pos : 0 < Bp F := pole_sq_pos F.even

lemma m_mode (j : ℕ) (h : -((-1 : ℝ) ^ j) = F.s) : m F (modeEl F j h) = c F j := rfl

lemma m_pole : m F (poleEl F) = Bp F := by
  show ∫ x, poleFn F.even x * poleFn F.even x = ∫ y, poleFn F.even y ^ 2
  congr 1
  funext x
  ring

lemma low_pole (i : Fin F.n) : low F i (poleEl F) = c F (F.idx i) := by
  show ∫ x, poleFn F.even x * mode (F.idx i) x = ∫ y, mode (F.idx i) y * poleFn F.even y
  congr 1
  funext x
  ring

lemma low_mode (i : Fin F.n) (j : ℕ) (h : -((-1 : ℝ) ^ j) = F.s) (hj : 1 ≤ j) :
    low F i (modeEl F j h) = if j = F.idx i then 1 else 0 :=
  mode_ortho j (F.idx i) hj (F.idx_pos i)

lemma low_low (i k : Fin F.n) : low F i (lowEl F k) = if k = i then 1 else 0 := by
  unfold lowEl
  rw [low_mode F i (F.idx k) (F.idx_par k) (F.idx_pos k)]
  by_cases h : k = i
  · rw [if_pos h, if_pos (by rw [h])]
  · rw [if_neg h, if_neg (fun e => h (F.idx_inj e))]

lemma m_low (i : Fin F.n) : m F (lowEl F i) = c F (F.idx i) := rfl

lemma m_h : m F (hEl F) = st F := by
  unfold hEl st
  rw [lsub, map_sum, m_pole]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, m_low, smul_eq_mul, sq]

lemma low_h (i : Fin F.n) : low F i (hEl F) = 0 := by
  unfold hEl
  rw [lsub, map_sum, low_pole]
  have e : ∑ k, low F i (c F (F.idx k) • lowEl F k) = c F (F.idx i) := by
    simp only [map_smul, low_low, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [e, sub_self]

/-! ## The pole is not a combination of the low modes -/

lemma coe_h (x : ℝ) : ((hEl F : D) : ℝ → ℝ) x
    = poleFn F.even x - ∑ i, c F (F.idx i) * mode (F.idx i) x := by
  unfold hEl
  simp only [AddSubgroupClass.coe_sub, Submodule.coe_sum, Submodule.coe_smul,
    Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

lemma normSq_h : normSq ((hEl F : D) : ℝ → ℝ) = st F := by
  have hm : MemLp ((hEl F : D) : ℝ → ℝ) 2 volume := (hEl F : D).2.1
  have e0 : normSq ((hEl F : D) : ℝ → ℝ) = pair F _ hm (hEl F) := by
    show ∫ x, ((hEl F : D) : ℝ → ℝ) x ^ 2
      = ∫ x, ((hEl F : D) : ℝ → ℝ) x * ((hEl F : D) : ℝ → ℝ) x
    congr 1
    funext x
    ring
  have flip : ∀ g : paritySub D F.s, ∀ w : paritySub D F.s, ∀ hg hw,
      pair F ((w : D) : ℝ → ℝ) hw g = pair F ((g : D) : ℝ → ℝ) hg w := by
    intro g w hg hw
    show ∫ x, ((g : D) : ℝ → ℝ) x * ((w : D) : ℝ → ℝ) x
      = ∫ x, ((w : D) : ℝ → ℝ) x * ((g : D) : ℝ → ℝ) x
    congr 1
    funext x
    ring
  have e1 : pair F _ hm (poleEl F) = st F := by
    rw [flip (poleEl F) (hEl F) (pole_dom F.even).1 hm]
    exact m_h F
  have e2 : ∀ i, pair F _ hm (lowEl F i) = 0 := by
    intro i
    rw [flip (lowEl F i) (hEl F) (mode_dom (F.idx i)).1 hm]
    exact low_h F i
  have e3 : pair F _ hm (hEl F)
      = pair F _ hm (poleEl F) - ∑ i, c F (F.idx i) * pair F _ hm (lowEl F i) := by
    conv_lhs => arg 2; unfold hEl
    rw [lsub, map_sum]
    simp only [map_smul, smul_eq_mul]
  rw [e0, e3, e1]
  simp only [e2, mul_zero, Finset.sum_const_zero, sub_zero]

lemma st_pos : 0 < st F := by
  have ha : 0 < a := by unfold a; norm_num
  rw [← normSq_h]
  refine lt_of_le_of_ne (normSq_nonneg _) fun h0 => ?_
  have hm : MemLp ((hEl F : D) : ℝ → ℝ) 2 volume := (hEl F : D).2.1
  have hz : (fun x => ((hEl F : D) : ℝ → ℝ) x ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hm.integrable_sq).mp h0.symm
  set g : ℝ → ℝ := fun x => (if F.even then Real.cosh (x/2) else Real.sinh (x/2))
    - ∑ i, c F (F.idx i)
      * (Real.sin (Real.pi * (F.idx i) / (2*a) * (x + a)) / Real.sqrt a) with hg
  have hgc : Continuous g := by
    have h1 : Continuous fun x : ℝ =>
        if F.even then Real.cosh (x/2) else Real.sinh (x/2) := by
      cases F.even <;> simp <;> fun_prop
    rw [hg]
    exact h1.sub (by fun_prop)
  have heq : ∀ x ∈ Icc (-a) a, ((hEl F : D) : ℝ → ℝ) x = g x := by
    intro x hx
    rw [coe_h, hg]
    unfold poleFn mode
    simp only [indicator_of_mem hx]
  have hae : g =ᵐ[volume.restrict (Icc (-a) a)] fun _ => (0:ℝ) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hz] with x hx hmem
    rw [← heq x hmem]
    exact pow_eq_zero_iff two_ne_zero |>.mp hx
  have hon := Measure.eqOn_Icc_of_ae_eq volume (show (-a) ≠ a by linarith) hae
    hgc.continuousOn continuousOn_const
  have hend : g a = 0 := hon (right_mem_Icc.mpr (by linarith))
  have hsin : ∀ i, Real.sin (Real.pi * (F.idx i) / (2*a) * (a + a)) = 0 := by
    intro i
    have e : Real.pi * (F.idx i) / (2*a) * (a + a) = (F.idx i : ℝ) * Real.pi := by
      field_simp
      ring
    rw [e, Real.sin_nat_mul_pi]
  rw [hg] at hend
  simp only [hsin, zero_div, mul_zero, Finset.sum_const_zero, sub_zero] at hend
  have hp : 0 < (if F.even then Real.cosh (a/2) else Real.sinh (a/2)) := by
    cases F.even
    · simp only [Bool.false_eq_true, if_false]
      exact Real.sinh_pos_iff.mpr (by linarith)
    · simp only [if_true]
      exact Real.cosh_pos _
  exact hp.ne' hend

/-! ## The five fields -/

lemma m_proj (i : Fin F.n) : m F (projEl F i) = 0 := by
  unfold projEl
  rw [lsub, map_smul, m_low, m_pole, smul_eq_mul, div_mul_cancel₀ _ (Bp_pos F).ne',
    sub_self]

lemma Vker (z : Fin F.n → ℝ) : m F (V F z) = 0 := by
  unfold V
  rw [Fintype.linearCombination_apply, map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul, m_proj, smul_zero]

lemma r_mem (j : Fin F.N) : rEl F j ∈ T F := by
  rw [mem_T]
  constructor
  · unfold rEl
    rw [lsub, map_smul, m_mode, m_h, smul_eq_mul, div_mul_cancel₀ _ (st_pos F).ne',
      sub_self]
  · intro i
    unfold rEl
    rw [lsub, map_smul, low_mode F i _ (F.bank_par j) (F.bank_pos j), low_h,
      if_neg (F.bank_new j i), smul_zero, sub_zero]

lemma M_mem (Q : Matrix (Fin F.N) (Fin F.n) ℝ) (z : Fin F.n → ℝ) : M F Q z ∈ T F := by
  unfold M
  rw [LinearMap.comp_apply, Fintype.linearCombination_apply]
  exact (T F).sum_mem fun j _ => (T F).smul_mem _ (r_mem F j)

lemma qhat_mem (q : Fin F.N → ℝ) : qhat F q ∈ T F :=
  (T F).sum_mem fun j _ => (T F).smul_mem _ (r_mem F j)

lemma moment_f0 (d : Fin F.n → ℝ) : m F (f0 F d) = 1 := by
  unfold f0
  rw [map_add, map_sum, map_smul, m_pole, smul_eq_mul,
    div_mul_cancel₀ _ (Bp_pos F).ne']
  simp only [map_smul, m_low, smul_eq_mul]
  ring

lemma low_proj (i k : Fin F.n) : low F i (projEl F k)
    = (if k = i then 1 else 0) - c F (F.idx k) / Bp F * c F (F.idx i) := by
  unfold projEl
  rw [lsub, map_smul, low_low, low_pole, smul_eq_mul]

lemma split (g : paritySub D F.s) (hg : m F g = 0) :
    ∃ z, ∃ q ∈ T F, g = V F z + q := by
  have hB := (Bp_pos F).ne'
  have hst := (st_pos F).ne'
  obtain ⟨gi, hgi⟩ : ∃ gi : Fin F.n → ℝ, ∀ i, gi i = low F i g := ⟨_, fun _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ k, c F (F.idx k) * gi k := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : Fin F.n → ℝ, ∀ i, z i = gi i + S * c F (F.idx i) / st F :=
    ⟨_, fun _ => rfl⟩
  have hsum : ∑ k, z k * c F (F.idx k) = S * Bp F / st F := by
    have e : ∀ k, z k * c F (F.idx k)
        = c F (F.idx k) * gi k + S / st F * c F (F.idx k) ^ 2 := by
      intro k
      rw [hz]
      ring
    simp only [e]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hS]
    have e2 : ∑ k, c F (F.idx k) ^ 2 = Bp F - st F := by
      unfold st
      ring
    rw [e2]
    field_simp
    ring
  have hlow : ∀ i, low F i (V F z) = gi i := by
    intro i
    unfold V
    rw [Fintype.linearCombination_apply, map_sum]
    have e : ∀ k, low F i (z k • projEl F k)
        = z k * (if k = i then 1 else 0)
          - c F (F.idx i) / Bp F * (z k * c F (F.idx k)) := by
      intro k
      rw [map_smul, low_proj, smul_eq_mul]
      ring
    simp only [e]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hz]
    field_simp
    ring
  refine ⟨z, g - V F z, ?_, by abel⟩
  rw [mem_T]
  constructor
  · rw [lsub, hg, Vker, sub_zero]
  · intro i
    rw [lsub, hlow, hgi, sub_self]

lemma frame (Q : Matrix (Fin F.N) (Fin F.n) ℝ) : ∃ K : ℝ, ∀ z,
    normSq (((V F z - M F Q z : paritySub D F.s) : D) : ℝ → ℝ) ≤ K * ∑ i, z i ^ 2 := by
  obtain ⟨w, hw⟩ : ∃ w : Fin F.n → paritySub D F.s,
      ∀ i, w i = projEl F i - ∑ j, Q j i • rEl F j := ⟨_, fun _ => rfl⟩
  refine ⟨∑ i, normSq ((w i : D) : ℝ → ℝ), fun z => ?_⟩
  -- the identity is checked on real values, not in the nested function space
  have hpt : ∀ x, (((V F z - M F Q z : paritySub D F.s) : D) : ℝ → ℝ) x
      = ∑ i, z i * ((w i : D) : ℝ → ℝ) x := by
    intro x
    have eM : M F Q z = ∑ j, (∑ i, Q j i * z i) • rEl F j := by
      unfold M
      rw [LinearMap.comp_apply, Fintype.linearCombination_apply]
      rfl
    have eV : V F z = ∑ i, z i • projEl F i := by
      unfold V
      rw [Fintype.linearCombination_apply]
    have hV : ((V F z : D) : ℝ → ℝ) x
        = ∑ i, z i * ((projEl F i : D) : ℝ → ℝ) x := by
      rw [eV]
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
    have hM : ((M F Q z : D) : ℝ → ℝ) x
        = ∑ i, z i * ∑ j, Q j i * ((rEl F j : D) : ℝ → ℝ) x := by
      rw [eM]
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hwx : ∀ i, ((w i : D) : ℝ → ℝ) x = ((projEl F i : D) : ℝ → ℝ) x
        - ∑ j, Q j i * ((rEl F j : D) : ℝ → ℝ) x := by
      intro i
      have e1 : ((w i : D) : ℝ → ℝ) x = ((projEl F i : D) : ℝ → ℝ) x
          - (((∑ j, Q j i • rEl F j : paritySub D F.s) : D) : ℝ → ℝ) x := by
        rw [hw]
        rfl
      rw [e1]
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
    have e0 : (((V F z - M F Q z : paritySub D F.s) : D) : ℝ → ℝ) x
        = ((V F z : D) : ℝ → ℝ) x - ((M F Q z : D) : ℝ → ℝ) x := rfl
    rw [e0, hV, hM, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hwx, mul_sub]
  have hi : ∀ i, Integrable (fun x => ((w i : D) : ℝ → ℝ) x ^ 2) :=
    fun i => ((w i : D).2.1).integrable_sq
  have hl : Integrable
      (fun x => (((V F z - M F Q z : paritySub D F.s) : D) : ℝ → ℝ) x ^ 2) :=
    (((V F z - M F Q z : paritySub D F.s) : D).2.1).integrable_sq
  have hr : Integrable
      (fun x => (∑ i, z i ^ 2) * ∑ i, ((w i : D) : ℝ → ℝ) x ^ 2) :=
    (integrable_finsetSum _ fun i _ => hi i).const_mul _
  have hle := integral_mono hl hr fun x => by
    show (((V F z - M F Q z : paritySub D F.s) : D) : ℝ → ℝ) x ^ 2
      ≤ (∑ i, z i ^ 2) * ∑ i, ((w i : D) : ℝ → ℝ) x ^ 2
    rw [hpt]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i] at hle
  unfold normSq
  rw [mul_comm]
  exact hle

/-! ## The smaller input -/

/-- What a sector still needs. Data: response coefficients `Q`, trial coefficients `q`,
low pole-trial coefficients `d`, lower matrix `Hm`, ceilings `U` and `β`. -/
structure Core (F : Frame) (ρ uMax xMax : ℝ) where
  Q : Matrix (Fin F.N) (Fin F.n) ℝ
  q : Fin F.N → ℝ
  d : Fin F.n → ℝ
  Hm : (Fin F.n → ℝ) → ℝ
  U : ℝ
  β : ℝ
  U_nonneg : 0 ≤ U
  beta_nonneg : 0 ≤ β
  Hfloor : ∃ h : ℝ, 0 < h ∧ ∀ z, h * ∑ i, z i ^ 2 ≤ Hm z
  corrected : ∀ z, Hm z ≤
    B (V F z : D) (V F z : D) - 2 * B (V F z : D) (M F Q z : D)
      + TailWire.C F.s (M F Q z) (M F Q z)
  cross : ∀ z, ∀ r ∈ T F,
    (B (V F z : D) (r : D) - TailWire.C F.s (M F Q z) r)^2
      ≤ ρ * Hm z * TailWire.C F.s r r
  high_residual : ∀ r ∈ T F,
    (B (f0 F d : D) (r : D) + TailWire.C F.s (qhat F q) r)^2
      ≤ U * TailWire.C F.s r r
  low_residual : ∀ z,
    (B (f0 F d : D) (V F z : D) - B (f0 F d : D) (M F Q z : D)
      + B (V F z : D) (qhat F q : D) - TailWire.C F.s (qhat F q) (M F Q z))^2
      ≤ β * Hm z
  value_pos : 0 < B (f0 F d : D) (f0 F d : D) + 2 * B (f0 F d : D) (qhat F q : D)
    + TailWire.C F.s (qhat F q) (qhat F q)
  U_le : U ≤ uMax * (B (f0 F d : D) (f0 F d : D) + 2 * B (f0 F d : D) (qhat F q : D)
    + TailWire.C F.s (qhat F q) (qhat F q))
  beta_le : β ≤ (1 - ρ) * xMax
    * (B (f0 F d : D) (f0 F d : D) + 2 * B (f0 F d : D) (qhat F q : D)
      + TailWire.C F.s (qhat F q) (qhat F q))

noncomputable def Core.rest {F : Frame} {ρ uMax xMax : ℝ} (K : Core F ρ uMax xMax)
    (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    TailWire.Rest F.s F.even F.n F.idx ρ uMax xMax where
  m := Short.m F
  m_eq _ := rfl
  V := Short.V F
  V_eq z x := by
    unfold Short.V
    rw [Fintype.linearCombination_apply]
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rfl
  T := Short.T F
  T_eq q := mem_T F q
  M := Short.M F K.Q
  Hm := K.Hm
  f0 := Short.f0 F K.d
  qhat := Short.qhat F K.q
  U := K.U
  β := K.β
  rho_nonneg := h0
  rho_lt_one := h1
  Vker := Short.Vker F
  Mmem := M_mem F K.Q
  split := Short.split F
  Hfloor := K.Hfloor
  frame := Short.frame F K.Q
  corrected := K.corrected
  cross := K.cross
  moment_f0 := Short.moment_f0 F K.d
  qhat_mem := Short.qhat_mem F K.q
  U_nonneg := K.U_nonneg
  beta_nonneg := K.beta_nonneg
  high_residual := K.high_residual
  low_residual := K.low_residual
  value_pos := K.value_pos
  U_le := K.U_le
  beta_le := K.beta_le

/-! ## The two recorded index sets -/

lemma par_odd (k : ℕ) : -((-1 : ℝ) ^ (2 * k + 1)) = 1 := by
  rw [pow_succ, pow_mul]
  norm_num

lemma par_even (k : ℕ) : -((-1 : ℝ) ^ (2 * k + 2)) = -1 := by
  rw [pow_add, pow_mul]
  norm_num

/-- Even sector: low modes 1, 3, ..., 85 and bank 87, 89, ..., 849. -/
def evenFrame : Frame where
  s := 1
  even := true
  n := 43
  idx i := 2 * (i : ℕ) + 1
  N := 382
  bank j := 2 * ((j : ℕ) + 43) + 1
  hs := by simp
  idx_par i := par_odd _
  bank_par j := par_odd _
  idx_pos i := by omega
  bank_pos j := by omega
  idx_inj i k h := Fin.ext (by simp only at h; omega)
  bank_new j i := by
    have := i.isLt
    omega

/-- Odd sector: low modes 2, 4, ..., 84 and bank 86, 88, ..., 850. -/
def oddFrame : Frame where
  s := -1
  even := false
  n := 42
  idx i := 2 * (i : ℕ) + 2
  N := 383
  bank j := 2 * ((j : ℕ) + 42) + 2
  hs := by simp
  idx_par i := par_even _
  bank_par j := par_even _
  idx_pos i := by omega
  bank_pos j := by omega
  idx_inj i k h := Fin.ext (by simp only at h; omega)
  bank_new j i := by
    have := i.isLt
    omega

/-- CONDITIONAL on the two `Core` inputs only. -/
theorem fixed_collar_from_core
    (even : Core evenFrame (51/100) (43/100) (1 / 100000000000000000000))
    (odd : Core oddFrame (45/100) (39/100) (1 / 100000000000000000000)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f, Dom f → ε * (normSq f + elog f) ≤ Wlit f :=
  TailWire.fixed_collar_from_rest
    (even.rest (by norm_num) (by norm_num))
    (odd.rest (by norm_num) (by norm_num))

end CRALP.Short

#print axioms CRALP.Short.mode_ortho
#print axioms CRALP.Short.st_pos
#print axioms CRALP.Short.M_mem
#print axioms CRALP.Short.qhat_mem
#print axioms CRALP.Short.moment_f0
#print axioms CRALP.Short.split
#print axioms CRALP.Short.frame
#print axioms CRALP.Short.fixed_collar_from_core
