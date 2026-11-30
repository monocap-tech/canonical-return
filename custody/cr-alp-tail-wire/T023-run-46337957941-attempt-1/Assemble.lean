import PoleGamma

/-! Assembly of the sector matrices. The final theorem evaluates the form `B` and the tail
correction `C` on `V z`, `M Q z`, `qhat q` and `f0 d`. All of these are combinations of low
modes, bank modes and the pole function. Here both forms are given on those generators in closed
form (one finite sum for the correction of the pole with itself), together with the coefficient
vectors of the four fields. -/

namespace CRALP.Assemble

open MeasureTheory Filter Finset CRALP.Assembly CRALP.Attachment CRALP.Tail CRALP.Comparator
  CRALP.Short CRALP.Reduce CRALP.Entries CRALP.GammaSine CRALP.GammaEntries CRALP.PoleGamma

/-! ## The entries -/

/-- The function behind a label: a sine mode, or the pole function. -/
noncomputable def fn (e : Bool) : Option ℕ → ℝ → ℝ
  | some j => mode j
  | none => poleFn e

noncomputable def bD (e : Bool) (j : ℕ) : ℝ :=
  2 * sg e * cm e j * cm e j
    - (∑ n ∈ PrimeNorm.S, W n * (((2*a - Real.log n) * Real.cos (v j * Real.log n)
        + Real.sin (v j * Real.log n) / v j) / a))
    + (gammaBracket (v j)
      - 2 / a * v j ^ 2 * (R2s (v j) - -(sg e) * E2s (v j)))

noncomputable def bN (e : Bool) (i j : ℕ) : ℝ :=
  2 * sg e * cm e i * cm e j + -(2 / a) * (v j * AI e i - v i * AI e j) / (v j ^ 2 - v i ^ 2)

noncomputable def bMP (e : Bool) (j : ℕ) : ℝ :=
  2 * sg e * cm e j * Bm e
    - (∑ n ∈ PrimeNorm.S, W n * (2 * (v j * (P e (Real.log n - a)
        + P e (-a) * Real.cos (v j * Real.log n))
        - P' e (-a) * Real.sin (v j * Real.log n))
          / (Real.sqrt a * (v j ^ 2 + 1/4))))
    + (gammaBracket 0 * cm e j + Lam j * (cm e j - b0 e / (Real.sqrt a * v j))
      - 2 * v j / Real.sqrt a * EsP e j)

noncomputable def bPP (e : Bool) : ℝ :=
  2 * sg e * Bm e * Bm e
    - (∑ n ∈ PrimeNorm.S, W n * (2 * Real.sinh (a - Real.log n / 2)
        + sg e * ((2*a - Real.log n) * Real.cosh (Real.log n / 2))))
    + (gammaBracket 0 * Bm e + (4 * Bm e - Kh e) + jtail e)

noncomputable def bE (e : Bool) : Option ℕ → Option ℕ → ℝ
  | some i, some j => if i = j then bD e i else bN e i j
  | some j, none => bMP e j
  | none, some j => bMP e j
  | none, none => bPP e

noncomputable def pD (j : ℕ) : ℝ :=
  ∑ n ∈ PrimeNorm.S, W n * (((2*a - Real.log n) * Real.cos (v j * Real.log n)
    + Real.sin (v j * Real.log n) / v j) / a)

noncomputable def pN (i j : ℕ) : ℝ :=
  ∑ n ∈ PrimeNorm.S, W n * (2 / a * (v j * Real.sin (v i * Real.log n)
    - v i * Real.sin (v j * Real.log n)) / (v j ^ 2 - v i ^ 2))

noncomputable def pMP (e : Bool) (j : ℕ) : ℝ :=
  ∑ n ∈ PrimeNorm.S, W n * (2 * (v j * (P e (Real.log n - a)
    + P e (-a) * Real.cos (v j * Real.log n))
    - P' e (-a) * Real.sin (v j * Real.log n))
      / (Real.sqrt a * (v j ^ 2 + 1/4)))

noncomputable def pPP (e : Bool) : ℝ :=
  ∑ n ∈ PrimeNorm.S, W n * (2 * Real.sinh (a - Real.log n / 2)
    + sg e * ((2*a - Real.log n) * Real.cosh (Real.log n / 2)))

/-- The sine coefficient of the pole function. -/
noncomputable def pc (e : Bool) (i : ℕ) : ℝ :=
  if 1 ≤ i ∧ -((-1 : ℝ) ^ i) = sg e then cm e i else 0

/-- The correction of the pole with itself: its infinite capped sum is a finite sum. -/
noncomputable def cPP (e : Bool) : ℝ :=
  (21/8 + dc) * Bm e + (∑ i ∈ range 2049, (Dcap i - (21/8 + dc)) * pc e i ^ 2) - pPP e

noncomputable def cE (e : Bool) : Option ℕ → Option ℕ → ℝ
  | some i, some j => if i = j then Dcap i - pD i else -pN i j
  | some j, none => Dcap j * cm e j - pMP e j
  | none, some j => Dcap j * cm e j - pMP e j
  | none, none => cPP e

/-- A mode label must have positive frequency and the parity of the sector. -/
def Good (e : Bool) (l : Option ℕ) : Prop :=
  ∀ j, l = some j → 1 ≤ j ∧ -((-1 : ℝ) ^ j) = sg e

theorem B_entry (e : Bool) (l k : Option ℕ) (hl : Good e l) (hk : Good e k) :
    Wb (fn e l) (fn e k) = bE e l k := by
  rcases l with _ | i <;> rcases k with _ | j
  · exact form_pole_pole e
  · show Wb (poleFn e) (mode j) = bMP e j
    rw [Wb_symm]
    exact form_mode_pole e j (hk j rfl).1 (hk j rfl).2
  · exact form_mode_pole e i (hl i rfl).1 (hl i rfl).2
  · show Wb (mode i) (mode j) = if i = j then bD e i else bN e i j
    by_cases h : i = j
    · subst h
      rw [if_pos rfl]
      exact form_diag e i (hl i rfl).1 (hl i rfl).2
    · rw [if_neg h]
      exact form_ne e i j (hl i rfl).1 (hk j rfl).1 h (hl i rfl).2 (hk j rfl).2

/-! ## The sine coefficients and the capped sums -/

lemma coef_mode (j i : ℕ) (hj : 1 ≤ j) : coef (mode j) i = if i = j then 1 else 0 := by
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h
    rw [TailWire.coef_mode_zero, if_neg (by omega)]
  · show ∫ x, mode j x * mode i x = _
    rw [mode_ortho j i hj h]
    by_cases e : j = i
    · rw [if_pos e, if_pos e.symm]
    · rw [if_neg e, if_neg (Ne.symm e)]

lemma coef_pole (e : Bool) (i : ℕ) : coef (poleFn e) i = pc e i := by
  unfold pc
  split_ifs with h
  · show ∫ x, poleFn e x * mode i x = cm e i
    have c : (fun x => poleFn e x * mode i x) = fun x => mode i x * poleFn e x :=
      funext fun x => mul_comm _ _
    rw [c, pole_moment e i h.2]
    unfold cm
    ring
  · rcases Nat.eq_zero_or_pos i with h0 | hi
    · subst h0
      exact TailWire.coef_mode_zero _
    have hi' : 1 ≤ i := hi
    have hs : sg e * -((-1 : ℝ) ^ i) = -1 := by
      have hne : -((-1 : ℝ) ^ i) ≠ sg e := fun q => h ⟨hi', q⟩
      rcases neg_one_pow_eq_or ℝ i with h1 | h1 <;> cases e
      · exact False.elim (hne (by rw [h1]; norm_num [sg]))
      · rw [h1]
        norm_num [sg]
      · rw [h1]
        norm_num [sg]
      · exact False.elim (hne (by rw [h1]; norm_num [sg]))
    have key : (∫ x, poleFn e x * mode i x)
        = (sg e * -((-1 : ℝ) ^ i)) * ∫ x, poleFn e x * mode i x := by
      rw [← integral_const_mul]
      conv_lhs => rw [← integral_neg_eq_self (fun x => poleFn e x * mode i x) volume]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show poleFn e (-x) * mode i (-x) = _
      rw [pole_par, mode_par]
      ring
    rw [hs] at key
    show ∫ x, poleFn e x * mode i x = 0
    linarith

lemma sum_mm (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ∑' i, Dcap i * (coef (mode k) i * coef (mode l) i) = if k = l then Dcap k else 0 := by
  rw [tsum_eq_single k]
  · rw [coef_mode k k hk, if_pos rfl, one_mul, coef_mode l k hl]
    split_ifs <;> simp
  · intro i hi
    rw [coef_mode k i hk, if_neg hi, zero_mul, mul_zero]

lemma sum_mp (e : Bool) (j : ℕ) (hj : 1 ≤ j) (hej : -((-1 : ℝ) ^ j) = sg e) :
    ∑' i, Dcap i * (coef (mode j) i * coef (poleFn e) i) = Dcap j * cm e j := by
  rw [tsum_eq_single j]
  · rw [coef_mode j j hj, if_pos rfl, one_mul, coef_pole]
    unfold pc
    rw [if_pos ⟨hj, hej⟩]
  · intro i hi
    rw [coef_mode j i hj, if_neg hi, zero_mul, mul_zero]

lemma sum_pp (e : Bool) :
    ∑' i, Dcap i * (coef (poleFn e) i * coef (poleFn e) i)
      = (21/8 + dc) * Bm e + ∑ i ∈ range 2049, (Dcap i - (21/8 + dc)) * pc e i ^ 2 := by
  have hp := sine_parseval (pole_dom e).1 (pole_dom e).2.1
  have hn : normSq (poleFn e) = Bm e := by
    unfold normSq Bm
    exact pole_mass e
  rw [hn] at hp
  have hfin : HasSum (fun i => (Dcap i - (21/8 + dc)) * coef (poleFn e) i ^ 2)
      (∑ i ∈ range 2049, (Dcap i - (21/8 + dc)) * coef (poleFn e) i ^ 2) := by
    refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 2049 := ⟨i - 2049, by omega⟩
    have h := wt_tail k
    unfold wt at h
    have z : Dcap (k + 2049) - (21/8 + dc) = 0 := by linarith
    rw [z, zero_mul]
  have all := (hp.mul_left (21/8 + dc)).add hfin
  have all' : HasSum (fun i => Dcap i * (coef (poleFn e) i * coef (poleFn e) i))
      ((21/8 + dc) * Bm e
        + ∑ i ∈ range 2049, (Dcap i - (21/8 + dc)) * coef (poleFn e) i ^ 2) :=
    all.congr_fun fun i => by ring
  rw [all'.tsum_eq]
  simp only [coef_pole]

theorem C_entry (e : Bool) (l k : Option ℕ) (hl : Good e l) (hk : Good e k) :
    TailWire.Cf (fn e l) (fn e k) = cE e l k := by
  have mp : ∀ j, 1 ≤ j → -((-1 : ℝ) ^ j) = sg e →
      TailWire.Cf (mode j) (poleFn e) = Dcap j * cm e j - pMP e j := by
    intro j hj hej
    unfold TailWire.Cf pMP
    rw [sum_mp e j hj hej, prime_mode_pole e j hej]
  rcases l with _ | i <;> rcases k with _ | j
  · show TailWire.Cf (poleFn e) (poleFn e) = cPP e
    unfold TailWire.Cf cPP pPP
    rw [sum_pp, prime_pole_pole e]
  · show TailWire.Cf (poleFn e) (mode j) = Dcap j * cm e j - pMP e j
    rw [TailWire.Cf_symm]
    exact mp j (hk j rfl).1 (hk j rfl).2
  · exact mp i (hl i rfl).1 (hl i rfl).2
  · show TailWire.Cf (mode i) (mode j) = if i = j then Dcap i - pD i else -pN i j
    have hi := hl i rfl
    have hj := hk j rfl
    unfold TailWire.Cf
    rw [sum_mm i j hi.1 hj.1]
    by_cases h : i = j
    · subst h
      rw [if_pos rfl, if_pos rfl, prime_modes_diag i hi.1]
      rfl
    · have hp : (-1 : ℝ) ^ i = (-1) ^ j := by
        rw [sign_of hi.2, sign_of hj.2]
      rw [if_neg h, if_neg h, prime_modes_ne i j hi.1 hj.1 h hp, zero_sub]
      rfl

/-! ## The generators of a sector -/

variable (F : Frame)

/-- Low modes, bank modes, pole function. -/
abbrev Gen := (Fin F.n ⊕ Fin F.N) ⊕ Unit

def lab : Gen F → Option ℕ :=
  Sum.elim (Sum.elim (fun i => some (F.idx i)) (fun j => some (F.bank j))) (fun _ => none)

noncomputable def gen : Gen F → paritySub D F.s :=
  Sum.elim (Sum.elim (lowEl F) (fun j => modeEl F (F.bank j) (F.bank_par j)))
    (fun _ => poleEl F)

lemma sg_s : sg F.even = F.s := by
  rw [F.hs]
  rfl

lemma gen_fn (g : Gen F) : ((gen F g : D) : ℝ → ℝ) = fn F.even (lab F g) := by
  rcases g with (i | j) | u <;> rfl

lemma good (g : Gen F) : Good F.even (lab F g) := by
  intro k hk
  rcases g with (i | j) | u
  · obtain rfl : F.idx i = k := Option.some.inj hk
    exact ⟨F.idx_pos i, by rw [sg_s]; exact F.idx_par i⟩
  · obtain rfl : F.bank j = k := Option.some.inj hk
    exact ⟨F.bank_pos j, by rw [sg_s]; exact F.bank_par j⟩
  · exact absurd hk (by simp [lab])

noncomputable def Bs : paritySub D F.s →ₗ[ℝ] paritySub D F.s →ₗ[ℝ] ℝ :=
  Attachment.B.compl₁₂ (paritySub D F.s).subtype (paritySub D F.s).subtype

lemma gram_B (g h : Gen F) : Bs F (gen F g) (gen F h) = bE F.even (lab F g) (lab F h) := by
  show Wb ((gen F g : D) : ℝ → ℝ) ((gen F h : D) : ℝ → ℝ) = _
  rw [gen_fn, gen_fn]
  exact B_entry _ _ _ (good F g) (good F h)

lemma gram_C (g h : Gen F) :
    TailWire.C F.s (gen F g) (gen F h) = cE F.even (lab F g) (lab F h) := by
  show TailWire.Cf ((gen F g : D) : ℝ → ℝ) ((gen F h : D) : ℝ → ℝ) = _
  rw [gen_fn, gen_fn]
  exact C_entry _ _ _ (good F g) (good F h)

noncomputable def comb (x : Gen F → ℝ) : paritySub D F.s := ∑ g, x g • gen F g

lemma expand (L : paritySub D F.s →ₗ[ℝ] paritySub D F.s →ₗ[ℝ] ℝ) (x y : Gen F → ℝ) :
    L (comb F x) (comb F y) = ∑ g, ∑ h, x g * y h * L (gen F g) (gen F h) := by
  have h1 : ∀ z, L (comb F x) z = ∑ g, x g * L (gen F g) z := by
    intro z
    unfold comb
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [h1]
  refine Finset.sum_congr rfl fun g _ => ?_
  unfold comb
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [map_smul, smul_eq_mul]
  ring

theorem B_comb (x y : Gen F → ℝ) :
    Attachment.B (comb F x : D) (comb F y : D)
      = ∑ g, ∑ h, x g * y h * bE F.even (lab F g) (lab F h) := by
  show Bs F (comb F x) (comb F y) = _
  rw [expand]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
  rw [gram_B]

theorem C_comb (x y : Gen F → ℝ) :
    TailWire.C F.s (comb F x) (comb F y)
      = ∑ g, ∑ h, x g * y h * cE F.even (lab F g) (lab F h) := by
  rw [expand]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
  rw [gram_C]

/-! ## The four fields as coefficient vectors -/

def cvec (u : Fin F.n → ℝ) (w : Fin F.N → ℝ) (p : ℝ) : Gen F → ℝ :=
  Sum.elim (Sum.elim u w) (fun _ => p)

lemma comb_cvec (u : Fin F.n → ℝ) (w : Fin F.N → ℝ) (p : ℝ) :
    comb F (cvec F u w p) = ∑ i, u i • lowEl F i
      + ∑ j, w j • modeEl F (F.bank j) (F.bank_par j) + p • poleEl F := by
  unfold comb cvec gen
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]

lemma c_mode (j : ℕ) (h : -((-1 : ℝ) ^ j) = F.s) : c F j = cm F.even j := by
  unfold c
  rw [pole_moment F.even j (by rw [sg_s]; exact h)]
  unfold cm
  ring

lemma Bp_eq : Bp F = Bm F.even := by
  unfold Bp Bm
  exact pole_mass F.even

lemma st_eq : st F = Bm F.even - ∑ i, cm F.even (F.idx i) ^ 2 := by
  unfold st
  rw [Bp_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [c_mode F _ (F.idx_par i)]

lemma alg_V {X : Type*} [AddCommGroup X] [Module ℝ X] {n : ℕ} (z κ : Fin n → ℝ)
    (l : Fin n → X) (p : X) :
    ∑ i, z i • (l i - κ i • p) = ∑ i, z i • l i + (-(∑ i, z i * κ i)) • p := by
  simp only [smul_sub, smul_smul]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, neg_smul, sub_eq_add_neg]

lemma alg_q {X : Type*} [AddCommGroup X] [Module ℝ X] {n N : ℕ} (q κ : Fin N → ℝ)
    (m : Fin N → X) (γ : Fin n → ℝ) (l : Fin n → X) (p : X) :
    ∑ j, q j • (m j - κ j • (p - ∑ i, γ i • l i))
      = ∑ i, ((∑ j, q j * κ j) * γ i) • l i + ∑ j, q j • m j
        + (-(∑ j, q j * κ j)) • p := by
  have e : ∀ j, q j • (m j - κ j • (p - ∑ i, γ i • l i))
      = q j • m j - (q j * κ j) • (p - ∑ i, γ i • l i) := by
    intro j
    rw [smul_sub, smul_smul]
  simp only [e]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, smul_sub, Finset.smul_sum]
  simp only [smul_smul]
  rw [neg_smul]
  abel

theorem V_eq (z : Fin F.n → ℝ) :
    V F z = comb F (cvec F z (fun _ => 0) (-(∑ i, z i * (c F (F.idx i) / Bp F)))) := by
  rw [comb_cvec]
  simp only [zero_smul, Finset.sum_const_zero, add_zero]
  unfold V
  rw [Fintype.linearCombination_apply]
  exact alg_V z (fun i => c F (F.idx i) / Bp F) (lowEl F) (poleEl F)

/-- The combined bank correction carried by the pole and the low modes. -/
noncomputable def kap (q : Fin F.N → ℝ) : ℝ := ∑ j, q j * (c F (F.bank j) / st F)

theorem qhat_eq (q : Fin F.N → ℝ) :
    qhat F q = comb F (cvec F (fun i => kap F q * c F (F.idx i)) q (-(kap F q))) := by
  rw [comb_cvec]
  unfold qhat kap
  exact alg_q q (fun j => c F (F.bank j) / st F)
    (fun j => modeEl F (F.bank j) (F.bank_par j)) (fun i => c F (F.idx i)) (lowEl F) (poleEl F)

theorem M_eq (Q : Matrix (Fin F.N) (Fin F.n) ℝ) (z : Fin F.n → ℝ) :
    M F Q z = qhat F (Q.mulVec z) := by
  unfold M qhat
  rw [LinearMap.comp_apply, Fintype.linearCombination_apply]
  rfl

theorem f0_eq (d : Fin F.n → ℝ) :
    f0 F d = comb F (cvec F d (fun _ => 0)
      ((1 - ∑ i, d i * c F (F.idx i)) / Bp F)) := by
  rw [comb_cvec]
  simp only [zero_smul, Finset.sum_const_zero, add_zero]
  rfl

end CRALP.Assemble

#print axioms CRALP.Assemble.B_entry
#print axioms CRALP.Assemble.C_entry
#print axioms CRALP.Assemble.B_comb
#print axioms CRALP.Assemble.C_comb
#print axioms CRALP.Assemble.V_eq
#print axioms CRALP.Assemble.qhat_eq
#print axioms CRALP.Assemble.M_eq
#print axioms CRALP.Assemble.f0_eq
