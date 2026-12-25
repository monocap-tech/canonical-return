import GridTrace
import GammaEntries

/-!
# Enclosures of the exponentially weighted resolvent sums `Es`, `E2s`

These two series enter the literal entries through `AI` (off-diagonal
sine-sine entries) and the diagonal `bD`. The CHECKLIST records that only the
tail bound `Coefficients.resolvent_tail` existed; this file closes the series.

* `qBox`: a 10^340-grid box for `q = exp(-11/10)`, from the 400-term exponential
  series with outward rounding computed here (`RationalTrace.expTrace`).
* `es_split`, `e2s_split`: `Es u` and `E2s u` are the first 256 rows
  `∑ q^(4m+1)/(bm m² + u²)` (resp. squared denominator) plus a remainder of
  size at most 10^-340.
* `es_encl`, `e2s_encl`: for any grid box `U` with nonnegative lower end that
  encloses `u`, the computable boxes `esBox U`, `e2sBox U` enclose `Es u`, `E2s u`.

The grid operations `fl`, `ce`, `gmul`, `gdiv`, `gsum` are those of
`BulkPsiReceiver.lean`, restated here so that this file needs no generated module.
No frequency is evaluated here; boxes are terms to be evaluated later.
-/

namespace CRALP.ResolventEnclosure

open Finset CRALP.GridTrace CRALP.DirectedEvaluation CRALP.DirectedInterval
  CRALP.RationalTrace CRALP.Coefficients
open scoped BigOperators

/-! ## Grid operations (as in BulkPsiReceiver) -/

def fl (n d : ℤ) : ℤ := n / d
def ce (n d : ℤ) : ℤ := -((-n) / d)

theorem flLe (n : ℤ) {d : ℤ} (hd : 0 < d) : fl n d * d ≤ n :=
  Int.ediv_mul_le n hd.ne'

theorem leCe (n : ℤ) {d : ℤ} (hd : 0 < d) : n ≤ ce n d * d := by
  have h : (-n) / d * d ≤ -n := Int.ediv_mul_le (-n) hd.ne'
  unfold ce
  rw [neg_mul]
  linarith

def lo4 (a b c d : ℤ) : ℤ := min (min a b) (min c d)
def hi4 (a b c d : ℤ) : ℤ := max (max a b) (max c d)

theorem lo4a (a b c d : ℤ) : lo4 a b c d ≤ a := le_trans (min_le_left _ _) (min_le_left _ _)
theorem lo4b (a b c d : ℤ) : lo4 a b c d ≤ b := le_trans (min_le_left _ _) (min_le_right _ _)
theorem lo4c (a b c d : ℤ) : lo4 a b c d ≤ c := le_trans (min_le_right _ _) (min_le_left _ _)
theorem lo4d (a b c d : ℤ) : lo4 a b c d ≤ d := le_trans (min_le_right _ _) (min_le_right _ _)
theorem hi4a (a b c d : ℤ) : a ≤ hi4 a b c d := le_trans (le_max_left _ _) (le_max_left _ _)
theorem hi4b (a b c d : ℤ) : b ≤ hi4 a b c d := le_trans (le_max_right _ _) (le_max_left _ _)
theorem hi4c (a b c d : ℤ) : c ≤ hi4 a b c d := le_trans (le_max_left _ _) (le_max_right _ _)
theorem hi4d (a b c d : ℤ) : d ≤ hi4 a b c d := le_trans (le_max_right _ _) (le_max_right _ _)

def gmul (a b : Grid) : Grid :=
  ⟨fl (lo4 (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi)) logScale,
   ce (hi4 (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi)) logScale⟩

theorem gmulOK (a b : Grid) : mulOK a b (gmul a b) := by
  have l := flLe (lo4 (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi)) scalePos
  have u := leCe (hi4 (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi)) scalePos
  unfold mulOK mulCornerOK
  exact ⟨⟨l.trans (lo4a _ _ _ _), (hi4a _ _ _ _).trans u⟩,
    ⟨l.trans (lo4b _ _ _ _), (hi4b _ _ _ _).trans u⟩,
    ⟨l.trans (lo4c _ _ _ _), (hi4c _ _ _ _).trans u⟩,
    ⟨l.trans (lo4d _ _ _ _), (hi4d _ _ _ _).trans u⟩⟩

theorem gmulSound {a b : Grid} {x y : ℝ} (ha : Encl a x) (hb : Encl b y) :
    Encl (gmul a b) (x*y) := mulSound ha hb (gmulOK a b)

def gdiv (a b : Grid) : Grid :=
  ⟨lo4 (fl (a.lo*logScale) b.lo) (fl (a.lo*logScale) b.hi)
      (fl (a.hi*logScale) b.lo) (fl (a.hi*logScale) b.hi),
   hi4 (ce (a.lo*logScale) b.lo) (ce (a.lo*logScale) b.hi)
      (ce (a.hi*logScale) b.lo) (ce (a.hi*logScale) b.hi)⟩

theorem cornerOK (lo hi a b : ℤ) (hb : 0 < b) (hl : lo ≤ fl (a*logScale) b)
    (hu : ce (a*logScale) b ≤ hi) : divCornerOK a b ⟨lo,hi⟩ :=
  ⟨hb, (mul_le_mul_of_nonneg_right hl hb.le).trans (flLe _ hb),
    (leCe _ hb).trans (mul_le_mul_of_nonneg_right hu hb.le)⟩

theorem gdivOK (a b : Grid) (h : 0 < b.lo ∧ 0 < b.hi) : divOK a b (gdiv a b) := by
  unfold divOK gdiv
  exact ⟨cornerOK _ _ _ _ h.1 (lo4a _ _ _ _) (hi4a _ _ _ _),
    cornerOK _ _ _ _ h.2 (lo4b _ _ _ _) (hi4b _ _ _ _),
    cornerOK _ _ _ _ h.1 (lo4c _ _ _ _) (hi4c _ _ _ _),
    cornerOK _ _ _ _ h.2 (lo4d _ _ _ _) (hi4d _ _ _ _)⟩

theorem gdivSound {a b : Grid} {x y : ℝ} (ha : Encl a x) (hb : Encl b y)
    (h : 0 < b.lo ∧ 0 < b.hi) : Encl (gdiv a b) (x/y) := divSound ha hb (gdivOK a b h)

def gsum (f : ℕ → Grid) : ℕ → Grid
  | 0 => point 0
  | n+1 => plus (gsum f n) (f n)

theorem gsumSound (f : ℕ → Grid) (x : ℕ → ℝ) (n : ℕ) :
    (∀ i < n, Encl (f i) (x i)) → Encl (gsum f n) (∑ i ∈ range n, x i) := by
  induction n with
  | zero =>
    intro _
    rw [Finset.sum_range_zero]
    show Encl (point 0) 0
    simpa only [Int.cast_zero] using pointSound 0
  | succ n ih =>
    intro h
    rw [Finset.sum_range_succ]
    exact plusSound (ih (fun i hi => h i (by omega))) (h n (by omega))

/-- An enclosing box is ordered. -/
theorem encl_le {a : Grid} {x : ℝ} (h : Encl a x) : a.lo ≤ a.hi := by
  have h' : (a.lo : ℝ) / logScale ≤ (a.hi : ℝ) / logScale := h.1.trans h.2
  rw [div_le_div_iff_of_pos_right scalePosReal] at h'
  exact_mod_cast h'

theorem hi_pos {a : Grid} {x : ℝ} (h : Encl a x) (hl : 0 < a.lo) : 0 < a.hi :=
  lt_of_lt_of_le hl (encl_le h)

/-! ## The box for q = exp(-11/10) -/

def elo (i : ℕ) : ℤ := fl (expNum 11 i * logScale) (expDen 10 i)
def ehi (i : ℕ) : ℤ := ce (expNum 11 i * logScale) (expDen 10 i)

theorem expDen_pos (i : ℕ) : 0 < expDen 10 i := by
  unfold expDen
  exact_mod_cast (by positivity : 0 < 10 ^ i * Nat.factorial i)

def eBox : Grid := ⟨(∑ i ∈ range 400, elo i) - 1, (∑ i ∈ range 400, ehi i) + 1⟩

theorem eBox_encl : Encl eBox (Real.exp (11/10)) := by
  have hrow : ∀ i : Fin 400, row (expNum 11) (expDen 10) elo ehi i := by
    intro i
    exact ⟨expDen_pos i.val, flLe _ (expDen_pos i.val), leCe _ (expDen_pos i.val)⟩
  have h := expTrace 11 10 elo ehi eBox.lo eBox.hi (by norm_num) hrow rfl rfl
  have e : ((11 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) = 11/10 := by norm_num
  rw [e] at h
  exact h

theorem elo_nonneg (i : ℕ) : 0 ≤ elo i := by
  unfold elo fl
  apply Int.ediv_nonneg
  · apply mul_nonneg
    · unfold expNum
      exact_mod_cast Nat.zero_le _
    · exact scalePos.le
  · exact (expDen_pos i).le

theorem eBox_lo_pos : 0 < eBox.lo := by
  have h0 : elo 0 = logScale := by
    simp [elo, fl, expNum, expDen]
  have hs : elo 0 ≤ ∑ i ∈ range 400, elo i :=
    Finset.single_le_sum (fun i _ => elo_nonneg i) (Finset.mem_range.mpr (by norm_num))
  have h1 : (1 : ℤ) < logScale := by unfold logScale; decide
  show 0 < (∑ i ∈ range 400, elo i) - 1
  linarith

def qBox : Grid := gdiv (point 1) eBox

theorem qBox_encl : Encl qBox q := by
  have h := gdivSound (pointSound 1) eBox_encl ⟨eBox_lo_pos, hi_pos eBox_encl eBox_lo_pos⟩
  have e : ((1 : ℤ) : ℝ) / Real.exp (11/10) = q := by
    unfold q
    rw [Real.exp_neg]
    simp
  rw [e] at h
  exact h

/-! ## Rows of the two series -/

/-- `q^(4m+1)` as a grid box. -/
def qp : ℕ → Grid
  | 0 => qBox
  | m+1 => gmul (qp m) (gmul (gmul qBox qBox) (gmul qBox qBox))

theorem qp_encl (m : ℕ) : Encl (qp m) (q ^ (4*m+1)) := by
  induction m with
  | zero =>
    show Encl qBox (q ^ (4*0+1))
    rw [show 4*0+1 = 1 from rfl, pow_one]
    exact qBox_encl
  | succ m ih =>
    have h := gmulSound ih (gmulSound (gmulSound qBox_encl qBox_encl)
      (gmulSound qBox_encl qBox_encl))
    have e : q ^ (4*m+1) * (q*q*(q*q)) = q ^ (4*(m+1)+1) := by ring
    rw [e] at h
    exact h

theorem scale16 : logScale / 16 * 16 = logScale := by unfold logScale; decide

theorem scale16_pos : 0 < logScale / 16 := by unfold logScale; decide

/-- `bm m ^ 2 = (4m+1)^2/16`, exactly on the grid. -/
def bmsq (m : ℕ) : Grid :=
  ⟨((4*(m:ℤ)+1)^2) * (logScale/16), ((4*(m:ℤ)+1)^2) * (logScale/16)⟩

theorem bmsq_encl (m : ℕ) : Encl (bmsq m) (bm m ^ 2) := by
  have hT : ((logScale / 16 : ℤ) : ℝ) * 16 = (logScale : ℝ) := by exact_mod_cast scale16
  have hT0 : ((logScale / 16 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast scale16_pos.ne'
  have hv : GridTrace.val (((4*(m:ℤ)+1)^2) * (logScale/16)) = bm m ^ 2 := by
    unfold GridTrace.val bm
    rw [← hT]
    push_cast
    field_simp
    ring
  show GridTrace.val (((4*(m:ℤ)+1)^2) * (logScale/16)) ≤ bm m ^ 2
    ∧ bm m ^ 2 ≤ GridTrace.val (((4*(m:ℤ)+1)^2) * (logScale/16))
  rw [hv]
  exact ⟨le_rfl, le_rfl⟩

def den (U : Grid) (m : ℕ) : Grid := plus (bmsq m) (gmul U U)

theorem den_encl {U : Grid} {u : ℝ} (hU : Encl U u) (m : ℕ) :
    Encl (den U m) (bm m ^ 2 + u ^ 2) := by
  have h := plusSound (bmsq_encl m) (gmulSound hU hU)
  rw [← sq] at h
  exact h

theorem den_lo_pos {U : Grid} (h0 : 0 ≤ U.lo) (hle : U.lo ≤ U.hi) (m : ℕ) :
    0 < (den U m).lo := by
  have h1 : 0 < ((4*(m:ℤ)+1)^2) * (logScale/16) := by
    have : (0:ℤ) < (4*(m:ℤ)+1)^2 := by positivity
    exact mul_pos this scale16_pos
  have hh : 0 ≤ U.hi := h0.trans hle
  have h2 : 0 ≤ (gmul U U).lo := by
    show 0 ≤ fl (lo4 (U.lo*U.lo) (U.lo*U.hi) (U.hi*U.lo) (U.hi*U.hi)) logScale
    unfold fl lo4
    apply Int.ediv_nonneg _ scalePos.le
    exact le_min (le_min (mul_nonneg h0 h0) (mul_nonneg h0 hh))
      (le_min (mul_nonneg hh h0) (mul_nonneg hh hh))
  show 0 < ((4*(m:ℤ)+1)^2) * (logScale/16) + (gmul U U).lo
  linarith

theorem den_pos {U : Grid} {u : ℝ} (hU : Encl U u) (h0 : 0 ≤ U.lo) (m : ℕ) :
    0 < (den U m).lo ∧ 0 < (den U m).hi := by
  have hl := den_lo_pos h0 (encl_le hU) m
  exact ⟨hl, hi_pos (den_encl hU m) hl⟩

/-! ## The split of the two series after 256 rows -/

theorem bm_sq_ge (m : ℕ) : (1:ℝ)/4 ≤ bm m ^ 2 := by
  unfold bm
  have : (0:ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

theorem row_eq (m : ℕ) : Real.exp (-(bm m) * (2 * CRALP.Assembly.a)) = q ^ (4*m+1) := by
  rw [← exp_row m]
  congr 1
  unfold CRALP.Assembly.a
  ring

/-- General split: rows `q^(4m+1) * c m` with `|c m| ≤ 100`. -/
theorem split (c : ℕ → ℝ) (hc : ∀ m, |c m| ≤ 100) :
    ∃ t : ℝ, |t| ≤ 1/10^340 ∧
      ∑' m, q ^ (4*m+1) * c m = (∑ m ∈ range 256, q ^ (4*m+1) * c m) + t := by
  obtain ⟨hs, ht⟩ := resolvent_tail (fun m => c (m + 256)) (fun m => hc (m + 256))
  have hs' : Summable (fun m => q ^ (4*m+1) * c m) :=
    (summable_nat_add_iff (f := fun m => q ^ (4*m+1) * c m) 256).mp hs
  refine ⟨∑' m, q ^ (4*(m+256)+1) * c (m+256), ht, ?_⟩
  exact (hs'.sum_add_tsum_nat_add 256).symm

theorem es_split (u : ℝ) :
    ∃ t : ℝ, |t| ≤ 1/10^340 ∧
      CRALP.GammaEntries.Es u
        = (∑ m ∈ range 256, q ^ (4*m+1) / (bm m ^ 2 + u ^ 2)) + t := by
  have hpos : ∀ m, 0 < bm m ^ 2 + u ^ 2 := fun m =>
    lt_of_lt_of_le (by norm_num) ((bm_sq_ge m).trans (le_add_of_nonneg_right (sq_nonneg u)))
  have hc : ∀ m, |1 / (bm m ^ 2 + u ^ 2)| ≤ 100 := by
    intro m
    rw [abs_of_pos (one_div_pos.mpr (hpos m)), div_le_iff₀ (hpos m)]
    nlinarith [bm_sq_ge m, sq_nonneg u]
  obtain ⟨t, ht, he⟩ := split (fun m => 1 / (bm m ^ 2 + u ^ 2)) hc
  refine ⟨t, ht, ?_⟩
  unfold CRALP.GammaEntries.Es
  simp only [row_eq, mul_one_div] at he ⊢
  exact he

theorem e2s_split (u : ℝ) :
    ∃ t : ℝ, |t| ≤ 1/10^340 ∧
      CRALP.GammaEntries.E2s u
        = (∑ m ∈ range 256, q ^ (4*m+1) / (bm m ^ 2 + u ^ 2) ^ 2) + t := by
  have hpos : ∀ m, 1/4 ≤ bm m ^ 2 + u ^ 2 := fun m =>
    (bm_sq_ge m).trans (le_add_of_nonneg_right (sq_nonneg u))
  have hc : ∀ m, |1 / (bm m ^ 2 + u ^ 2) ^ 2| ≤ 100 := by
    intro m
    have hp : 0 < (bm m ^ 2 + u ^ 2) ^ 2 := by
      have := hpos m
      positivity
    have h16 : (1/4:ℝ) * (1/4) ≤ (bm m ^ 2 + u ^ 2) * (bm m ^ 2 + u ^ 2) :=
      mul_le_mul (hpos m) (hpos m) (by norm_num) (by linarith [hpos m])
    rw [abs_of_pos (one_div_pos.mpr hp), div_le_iff₀ hp]
    nlinarith [h16]
  obtain ⟨t, ht, he⟩ := split (fun m => 1 / (bm m ^ 2 + u ^ 2) ^ 2) hc
  refine ⟨t, ht, ?_⟩
  unfold CRALP.GammaEntries.E2s
  simp only [row_eq, mul_one_div] at he ⊢
  exact he

/-! ## The boxes -/

/-- The remainder box `[-10^-340, 10^-340]`. -/
def tailBox : Grid := ⟨-1, 1⟩

theorem tailBox_encl {t : ℝ} (ht : |t| ≤ 1/10^340) : Encl tailBox t := by
  have e : ∀ z : ℤ, GridTrace.val z = (z : ℝ) / 10^340 := by
    intro z
    simp [GridTrace.val, logScale]
  have h := abs_le.mp ht
  show GridTrace.val (-1) ≤ t ∧ t ≤ GridTrace.val 1
  rw [e, e]
  push_cast
  constructor
  · linarith [h.1, show (-1 : ℝ) / 10^340 = -(1/10^340) by ring]
  · linarith [h.2]

def esBox (U : Grid) : Grid :=
  plus (gsum (fun m => gdiv (qp m) (den U m)) 256) tailBox

def e2sBox (U : Grid) : Grid :=
  plus (gsum (fun m => gdiv (gdiv (qp m) (den U m)) (den U m)) 256) tailBox

theorem es_encl {U : Grid} {u : ℝ} (hU : Encl U u) (h0 : 0 ≤ U.lo) :
    Encl (esBox U) (CRALP.GammaEntries.Es u) := by
  obtain ⟨t, ht, he⟩ := es_split u
  rw [he]
  apply plusSound _ (tailBox_encl ht)
  apply gsumSound
  intro m _
  exact gdivSound (qp_encl m) (den_encl hU m) (den_pos hU h0 m)

theorem e2s_encl {U : Grid} {u : ℝ} (hU : Encl U u) (h0 : 0 ≤ U.lo) :
    Encl (e2sBox U) (CRALP.GammaEntries.E2s u) := by
  obtain ⟨t, ht, he⟩ := e2s_split u
  rw [he]
  apply plusSound _ (tailBox_encl ht)
  apply gsumSound
  intro m _
  have h := gdivSound (gdivSound (qp_encl m) (den_encl hU m) (den_pos hU h0 m))
    (den_encl hU m) (den_pos hU h0 m)
  rw [div_div, ← sq] at h
  exact h

#print axioms CRALP.ResolventEnclosure.eBox_encl
#print axioms CRALP.ResolventEnclosure.qBox_encl
#print axioms CRALP.ResolventEnclosure.qp_encl
#print axioms CRALP.ResolventEnclosure.split
#print axioms CRALP.ResolventEnclosure.es_split
#print axioms CRALP.ResolventEnclosure.e2s_split
#print axioms CRALP.ResolventEnclosure.es_encl
#print axioms CRALP.ResolventEnclosure.e2s_encl

end CRALP.ResolventEnclosure
