import JoinCore
import CertSound
import FarBoxSound

/-! The two `Checks` fields that remain are Boolean: enclosing boxes of the sector quantities,
integer data and passing checks give `Checks`. -/

namespace CRALP.Join

set_option autoImplicit false

open Finset Matrix CRALP.Pilot CRALP.Freq CRALP.Rows CRALP.Cert CRALP.Assembly CRALP.Short
  CRALP.Reduce CRALP.Checks
open scoped Real BigOperators

lemma tab_ent {α : Type} (n : ℕ) (f : ℕ → ℕ → α) (d : α) (i k : ℕ) (hi : i < n) (hk : k < n) :
    (((tab n f).getD i []).getD k d) = f i k := by
  unfold tab
  have e1 : ((List.range n).map fun i => (List.range n).map fun k => f i k).getD i []
      = (List.range n).map fun k => f i k := by
    rw [getD_lt _ _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
  rw [e1, getD_lt _ _ _ (by simpa using hk), List.getElem_map, List.getElem_range]

/-- Boxes on a grid of size `s` around the entries of `M`, certified, give `Psd M`. -/
theorem psd_of_boxes {n : ℕ} (s : ℝ) (hs : 0 < s) (M : Matrix (Fin n) (Fin n) ℝ)
    (B : List (List Box)) (L : List (List ℤ))
    (h : ∀ i k : Fin n, ((bent B i k).lo : ℝ) ≤ M i k * s ∧ M i k * s ≤ ((bent B i k).hi : ℝ))
    (ok : certB n B L = true) : Psd M := by
  refine certOk_sound n gS (2 * s) (by linarith) M (midM n B) (radM n B) L (fun i k => ?_) ok
  have a1 := h i k
  have a2 := h k i
  unfold ent midM radM
  rw [tab_ent n _ 0 i k i.isLt k.isLt, tab_ent n _ 0 i k i.isLt k.isLt]
  rw [abs_le]
  push_cast
  constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2]

lemma encl_pt (x : ℤ) : Encl (pt x) ((x:ℝ) / gS) := by
  have g0 : (0:ℝ) < (gS:ℝ) := by exact_mod_cast CRALP.Pilot.gS_pos
  rw [encl_iff, div_mul_cancel₀ _ g0.ne']
  exact ⟨le_rfl, le_rfl⟩

/-- The matrix read from integers on the grid 10^-80. -/
noncomputable def imat (n : ℕ) (H : List (List ℤ)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k => (iget H i k : ℝ) / gS

lemma of_encl {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (B : List (List Box)) (L : List (List ℤ))
    (h : ∀ i k : Fin n, Encl (bent B i k) (M i k)) (ok : certB n B L = true) : Psd M :=
  psd_of_boxes (gS:ℝ) (by exact_mod_cast CRALP.Pilot.gS_pos) M B L
    (fun i k => (encl_iff _ _).1 (h i k)) ok

lemma bent_tab (n : ℕ) (f : ℕ → ℕ → Box) (i k : Fin n) : bent (tab n f) i k = f i k :=
  tab_ent n f _ i k i.isLt k.isLt

theorem corrected_psd {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (Eb : List (List Box))
    (H L : List (List ℤ)) (hE : ∀ i k : Fin n, Encl (bent Eb i k) (E i k))
    (ok : certB n (correctedB n Eb H) L = true) : Psd (E - imat n H) := by
  refine of_encl _ _ L (fun i k => ?_) ok
  unfold correctedB
  rw [bent_tab]
  exact encl_sub (hE i k) (encl_pt _)

lemma venc_ptRow (n : ℕ) (W : List (List ℤ)) (a : ℕ) :
    VEncl n (ptRow n W a) (fun k => (iget W a k : ℝ) / gS) := by
  refine ⟨by simp [ptRow], fun k hk => ?_⟩
  have e : (ptRow n W a).getD k ⟨0, 0⟩ = pt (iget W a k) := by
    unfold ptRow
    rw [getD_lt _ _ _ (by simpa using hk), List.getElem_map, List.getElem_range]
  rw [e]
  exact encl_pt _

lemma sum_range_map (n : ℕ) (f : ℕ → ℝ) : ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  rw [← List.sum_toFinset f List.nodup_range, List.toFinset_range, Finset.sum_range]

theorem basis_psd {n : ℕ} (kz : ℤ) (H W L : List (List ℤ))
    (ok : certB n (basisB n kz H W) L = true) :
    Psd (((kz:ℝ) / gS) • ((imat n W)ᵀ * imat n H * imat n W) - 1) := by
  have hw : ∀ a, a < n → VEncl n ((hwB n H W).getD a [])
      (fun k => ∑ b : Fin n, (iget H a b : ℝ) / gS * ((iget W b k : ℝ) / gS)) := by
    intro a ha
    have e : (hwB n H W).getD a []
        = sumScaled ((List.range n).map fun b => (pt (iget H a b), ptRow n W b)) (zeros n) := by
      unfold hwB
      rw [getD_lt _ _ _ (by simpa using ha), List.getElem_map, List.getElem_range]
    rw [e]
    have S := sumScaled_sound (m := n) (fun b => pt (iget H a b)) (fun b => ptRow n W b)
      (fun b => (iget H a b : ℝ) / gS) (fun b k => (iget W b k : ℝ) / gS) (List.range n)
      (fun b _ => encl_pt _) (fun b _ => venc_ptRow n W b) _ _ (venc_zeros n)
    refine venc_congr S fun k _ => ?_
    try dsimp only
    rw [zero_add, sum_range_map]
  have M := sumOuter_sound (n := n) (m := n) (fun a => ptRow n W a)
    (fun a => (hwB n H W).getD a []) (fun a i => (iget W a i : ℝ) / gS)
    (fun a k => ∑ b : Fin n, (iget H a b : ℝ) / gS * ((iget W b k : ℝ) / gS)) (List.range n)
    (fun a _ => venc_ptRow n W a) (fun a ha => hw a (List.mem_range.1 ha)) _ _
    (menc_zmat n n)
  refine of_encl _ _ L (fun i k => ?_) ok
  have m : Encl (bent (whwB n H W) i k) (((imat n W)ᵀ * imat n H * imat n W) i k) := by
    have h := (M.2 i i.isLt).2 k k.isLt
    try dsimp only at h
    have e : (0:ℝ) + ((List.range n).map fun a => (iget W a i : ℝ) / gS
          * ∑ b : Fin n, (iget H a b : ℝ) / gS * ((iget W b k : ℝ) / gS)).sum
        = ((imat n W)ᵀ * imat n H * imat n W) i k := by
      rw [zero_add, sum_range_map, Matrix.mul_assoc, Matrix.mul_apply]
      refine sum_congr rfl fun a _ => ?_
      rw [Matrix.transpose_apply, Matrix.mul_apply]
      rfl
    rw [e] at h
    exact h
  have one : Encl (if ((i:ℕ) == (k:ℕ)) = true then ofQ 1 1 else ⟨0, 0⟩)
      ((1 : Matrix (Fin n) (Fin n) ℝ) i k) := by
    rw [Matrix.one_apply]
    by_cases c : i = k
    · rw [if_pos c, if_pos (by rw [c]; exact beq_self_eq_true _)]
      exact encl_q 1 1 (by norm_num) _ (by norm_num)
    · have cn : ¬ (i:ℕ) = (k:ℕ) := fun h => c (Fin.ext h)
      rw [if_neg c, if_neg (by simpa using cn)]
      exact encl_zero
  unfold basisB
  rw [bent_tab, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  exact encl_sub (encl_mul (encl_pt kz) m) one

theorem prefix_psd {n : ℕ} (pz : ℤ) (H L : List (List ℤ)) (G : Matrix (Fin n) (Fin n) ℝ)
    (Gb : List (List Box)) (hG : ∀ i k : Fin n, Encl (bent Gb i k) (G i k))
    (ok : certB n (prefixM n pz H Gb) L = true) :
    Psd (((pz:ℝ) / gS) • imat n H - G) := by
  refine of_encl _ _ L (fun i k => ?_) ok
  unfold prefixM
  rw [bent_tab, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  exact encl_sub (encl_mul (encl_pt pz) (encl_pt _)) (hG i k)

lemma fine_prod {a b : Box} {x y : ℝ} (hx : Encl a x) (hy : Encl b y) :
    ((lo4 (a.lo * b.lo) (a.lo * b.hi) (a.hi * b.lo) (a.hi * b.hi) : ℤ) : ℝ)
        ≤ x * y * ((gS:ℝ) * gS)
      ∧ x * y * ((gS:ℝ) * gS)
        ≤ ((hi4 (a.lo * b.lo) (a.lo * b.hi) (a.hi * b.lo) (a.hi * b.hi) : ℤ) : ℝ) := by
  have g0 : (0:ℝ) < (gS:ℝ) := by exact_mod_cast CRALP.Pilot.gS_pos
  set L := lo4 (a.lo * b.lo) (a.lo * b.hi) (a.hi * b.lo) (a.hi * b.hi) with hL
  set U := hi4 (a.lo * b.lo) (a.lo * b.hi) (a.hi * b.lo) (a.hi * b.hi) with hU
  have gg : (0:ℝ) < (gS:ℝ) * gS := mul_pos g0 g0
  have corner : ∀ m n : ℤ, L ≤ m * n → m * n ≤ U →
      CRALP.DirectedInterval.Contains ((L:ℝ) / ((gS:ℝ) * gS)) ((U:ℝ) / ((gS:ℝ) * gS))
        ((m:ℝ) / gS * ((n:ℝ) / gS)) := by
    intro m n h1 h2
    rw [div_mul_div_comm]
    exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast h1) gg.le,
      div_le_div_of_nonneg_right (by exact_mod_cast h2) gg.le⟩
  have h := CRALP.DirectedInterval.mulCorners hx hy
    (corner _ _ (lo4a _ _ _ _) (hi4a _ _ _ _)) (corner _ _ (lo4b _ _ _ _) (hi4b _ _ _ _))
    (corner _ _ (lo4c _ _ _ _) (hi4c _ _ _ _)) (corner _ _ (lo4d _ _ _ _) (hi4d _ _ _ _))
  exact ⟨(div_le_iff₀ gg).1 h.1, (le_div_iff₀ gg).1 h.2⟩

theorem residual_psd {n : ℕ} (bz : ℤ) (H L : List (List ℤ)) (r : Fin n → ℝ) (rb : List Box)
    (hr : ∀ i : Fin n, Encl (rb.getD i ⟨0, 0⟩) (r i))
    (ok : certB n (residualM n bz H rb) L = true) :
    Psd (((bz:ℝ) / gS) • imat n H - Matrix.of fun i k => r i * r k) := by
  have g0 : (0:ℝ) < (gS:ℝ) := by exact_mod_cast CRALP.Pilot.gS_pos
  refine psd_of_boxes ((gS:ℝ) * gS) (mul_pos g0 g0) _ _ L (fun i k => ?_) ok
  have p := fine_prod (hr i) (hr k)
  unfold residualM
  rw [bent_tab]
  have e : (((bz:ℝ) / gS) • imat n H - Matrix.of fun i k => r i * r k : Matrix _ _ ℝ) i k
        * ((gS:ℝ) * gS)
      = (bz:ℝ) * (iget H i k : ℝ) - r i * r k * ((gS:ℝ) * gS) := by
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    unfold imat
    rw [Matrix.of_apply]
    have gn := g0.ne'
    field_simp
    try ring
  rw [e]
  dsimp only
  push_cast at p ⊢
  constructor <;> linarith [p.1, p.2]

/-! ## The final inequalities -/

lemma encl_idc : Encl idcB (1 / dc) :=
  encl_q _ _ (by norm_num) _ (by unfold dc; norm_num)

lemma le_of_hi_lo {a b : Box} {x y : ℝ} (hx : Encl a x) (hy : Encl b y) (h : a.hi ≤ b.lo) :
    x ≤ y := by
  have g0 : (0:ℝ) < (gS:ℝ) := by exact_mod_cast CRALP.Pilot.gS_pos
  have hR : (a.hi:ℝ) ≤ (b.lo:ℝ) := by exact_mod_cast h
  exact le_of_mul_le_mul_right ((((encl_iff _ _).1 hx).2.trans hR).trans
    ((encl_iff _ _).1 hy).1) g0

lemma cross_le {pz rn : ℤ} {taub : Box} {t : ℝ} (ht : Encl taub t)
    (ok : crossOk pz taub rn = true) : (pz:ℝ) / gS + t / dc ≤ (rn:ℝ) / 100 := by
  rw [div_eq_mul_one_div t]
  exact le_of_hi_lo (encl_add (encl_pt pz) (encl_mul ht encl_idc))
    (encl_q rn 100 (by norm_num) _ (by norm_num)) (of_decide_eq_true ok)

lemma pos_of {e0b : Box} {x : ℝ} (h : Encl e0b x) (ok : posOk e0b = true) : 0 < x := by
  have g0 : (0:ℝ) < (gS:ℝ) := by exact_mod_cast CRALP.Pilot.gS_pos
  have l : (0:ℝ) < (e0b.lo:ℝ) := by exact_mod_cast (of_decide_eq_true ok : 0 < e0b.lo)
  exact pos_of_mul_pos_left (l.trans_le ((encl_iff _ _).1 h).1) g0.le

lemma u_le {um : ℤ} {ub ttb e0b : Box} {u t e : ℝ} (hu : Encl ub u) (ht : Encl ttb t)
    (he : Encl e0b e) (ok : uOk ub ttb e0b um = true) : u + t / dc ≤ (um:ℝ) / 100 * e := by
  rw [div_eq_mul_one_div t]
  exact le_of_hi_lo (encl_add hu (encl_mul ht encl_idc))
    (encl_mul (encl_q um 100 (by norm_num) _ (by norm_num)) he) (of_decide_eq_true ok)

lemma beta_le_of {bz rn : ℤ} {e0b : Box} {e : ℝ} (he : Encl e0b e)
    (ok : betaOk bz e0b rn = true) :
    (bz:ℝ) / gS ≤ (1 - (rn:ℝ) / 100) * (1 / 10 ^ 20) * e := by
  have c : Encl (ofQ (100 - rn) (100 * 100000000000000000000))
      ((1 - (rn:ℝ) / 100) * (1 / 10 ^ 20)) :=
    encl_q _ _ (by norm_num) _ (by push_cast; ring)
  exact le_of_hi_lo (encl_pt bz) (encl_mul c he) (of_decide_eq_true ok)

/-! ## The sector -/

/-- The integer data of one sector, on the grid 10^-80. -/
structure Data (F : Frame) where
  Q : Fin F.N → Fin F.n → ℤ
  q : Fin F.N → ℤ
  d : Fin F.n → ℤ
  lam : Fin F.n → ℤ
  mu : ℤ
  H : List (List ℤ)
  W : List (List ℤ)
  kappa : ℤ
  p : ℤ
  beta : ℤ
  L1 : List (List ℤ)
  L2 : List (List ℤ)
  L3 : List (List ℤ)
  L4 : List (List ℤ)

variable {F : Frame} (D : Data F)

noncomputable def Data.rQ : Matrix (Fin F.N) (Fin F.n) ℝ := Matrix.of fun b i => (D.Q b i : ℝ) / gS
noncomputable def Data.rq : Fin F.N → ℝ := fun b => (D.q b : ℝ) / gS
noncomputable def Data.rd : Fin F.n → ℝ := fun i => (D.d i : ℝ) / gS
noncomputable def Data.rlam : Fin F.n → ℝ := fun i => (D.lam i : ℝ) / gS
noncomputable def Data.rmu : ℝ := (D.mu : ℝ) / gS
noncomputable def Data.rW : Matrix (Fin F.n) (Fin F.n) ℝ := imat F.n D.W
noncomputable def Data.rkappa : ℝ := (D.kappa : ℝ) / gS

/-- Boxes of the sector quantities, as the row and sum code produces them. -/
structure Boxed (F : Frame) where
  E : List (List Box)
  G : List (List Box)
  r : List Box
  E0 : Box
  U : Box
  tau : Box
  tt : Box

structure Enclosed (B : Boxed F) : Prop where
  E : ∀ i k : Fin F.n, Encl (bent B.E i k) (Emat F D.rQ i k)
  G : ∀ i k : Fin F.n, Encl (bent B.G i k) (Gp F D.rQ D.rlam i k)
  r : ∀ i : Fin F.n, Encl (B.r.getD i ⟨0, 0⟩) (CRALP.Checks.resid F D.rQ D.rq D.rd i)
  E0 : Encl B.E0 (CRALP.Checks.E0 F D.rq D.rd)
  U : Encl B.U (∑ j ∈ range 2049, eent F D.rq D.rd D.rmu j ^ 2 / wt j)
  tau : Encl B.tau (CRALP.FarMatrix.tauT F D.rQ D.rlam D.rW 32 D.rkappa)
  tt : Encl B.tt (CRALP.FarMatrix.tT F 32 D.rq D.rd D.rmu)

/-- Every check of one sector. `rn` and `um` are the ceilings in hundredths. -/
def sectorOk (n : ℕ) (kappa p beta : ℤ) (H W L1 L2 L3 L4 : List (List ℤ))
    (E G : List (List Box)) (r : List Box) (e0 u tau tt : Box) (rn um : ℤ) : Bool :=
  decide (0 < kappa) && decide (0 ≤ beta)
    && certB n (correctedB n E H) L1 && certB n (basisB n kappa H W) L2
    && certB n (prefixM n p H G) L3 && certB n (residualM n beta H r) L4
    && crossOk p tau rn && posOk e0 && uOk u tt e0 um && betaOk beta e0 rn

noncomputable def checks_of_boxes (B : Boxed F) (h : Enclosed D B) (rn um : ℤ)
    (ok : sectorOk F.n D.kappa D.p D.beta D.H D.W D.L1 D.L2 D.L3 D.L4 B.E B.G B.r B.E0 B.U
      B.tau B.tt rn um = true) :
    CRALP.Checks.Checks F ((rn:ℝ) / 100) ((um:ℝ) / 100) (1 / 10 ^ 20) := by
  unfold sectorOk at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  have g0 : (0:ℝ) < (gS:ℝ) := by exact_mod_cast CRALP.Pilot.gS_pos
  have basis := basis_psd (n := F.n) D.kappa D.H D.W D.L2 ok.1.1.1.1.1.1.2
  exact
    { Q := D.rQ
      q := D.rq
      d := D.rd
      lam := D.rlam
      mu := D.rmu
      H := imat F.n D.H
      W := D.rW
      Wi := D.rW⁻¹
      ord := 32
      κ := D.rkappa
      p := (D.p : ℝ) / gS
      β := (D.beta : ℝ) / gS
      inv := inv_of_basis D.rW (imat F.n D.H) D.rkappa basis
      kappa_pos := div_pos (by exact_mod_cast ok.1.1.1.1.1.1.1.1.1) g0
      beta_nonneg := div_nonneg (by exact_mod_cast ok.1.1.1.1.1.1.1.1.2) g0.le
      psd_corrected := corrected_psd _ B.E D.H D.L1 h.E ok.1.1.1.1.1.1.1.2
      psd_basis := basis
      psd_prefix := prefix_psd D.p D.H D.L3 _ B.G h.G ok.1.1.1.1.1.2
      psd_residual := residual_psd D.beta D.H D.L4 _ B.r h.r ok.1.1.1.1.2
      cross_ratio := cross_le h.tau ok.1.1.1.2
      value_pos := pos_of h.E0 ok.1.1.2
      U_le := u_le h.U h.tt h.E0 ok.1.2
      beta_le := beta_le_of h.E0 ok.2 }

end CRALP.Join

#print axioms CRALP.Join.psd_of_boxes
#print axioms CRALP.Join.corrected_psd
#print axioms CRALP.Join.basis_psd
#print axioms CRALP.Join.prefix_psd
#print axioms CRALP.Join.residual_psd
#print axioms CRALP.Join.cross_le
#print axioms CRALP.Join.u_le
#print axioms CRALP.Join.beta_le_of
#print axioms CRALP.Join.checks_of_boxes
