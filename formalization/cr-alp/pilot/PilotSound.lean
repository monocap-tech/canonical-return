import Assemble
import DirectedInterval
import PilotCore
import PilotData0

/-! A passing integer check encloses the real entries. The enclosures of the per-frequency
quantities `v_j`, `AI_j`, `th_j` are hypotheses here. -/

namespace CRALP.Pilot

open Finset CRALP.Assembly CRALP.Attachment CRALP.Tail CRALP.Comparator CRALP.Short CRALP.Reduce
  CRALP.Entries CRALP.GammaSine CRALP.GammaEntries CRALP.PoleGamma CRALP.Assemble
open scoped Real BigOperators

/-- The seven-prime sum of an off-diagonal entry factors through the per-frequency sums. -/
theorem pN_agg (i j : ℕ) :
    pN i j = 2 / a * (v j * th i - v i * th j) / (v j ^ 2 - v i ^ 2) := by
  unfold pN th
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun n _ => by ring

def Encl (b : Box) (x : ℝ) : Prop := CRALP.DirectedInterval.Contains ((b.lo:ℝ)/gS) ((b.hi:ℝ)/gS) x

lemma gS_pos : (0:ℤ) < gS := by decide

lemma gS_posR : (0:ℝ) < (gS:ℝ) := by exact_mod_cast gS_pos

lemma encl_neg {b : Box} {x : ℝ} (h : Encl b x) : Encl (gneg b) (-x) := by
  unfold Encl gneg
  dsimp only
  rw [Int.cast_neg, Int.cast_neg, neg_div, neg_div]
  exact CRALP.DirectedInterval.neg h

lemma encl_sub {b c : Box} {x y : ℝ} (hx : Encl b x) (hy : Encl c y) :
    Encl (gsub b c) (x - y) := by
  unfold Encl gsub
  dsimp only
  rw [Int.cast_sub, Int.cast_sub, sub_div, sub_div]
  exact CRALP.DirectedInterval.sub hx hy

lemma flLe (n : ℤ) {d : ℤ} (hd : 0 < d) : fl n d * d ≤ n := Int.ediv_mul_le n hd.ne'

lemma leCe (n : ℤ) {d : ℤ} (hd : 0 < d) : n ≤ ce n d * d := by
  have h : (-n) / d * d ≤ -n := Int.ediv_mul_le (-n) hd.ne'
  unfold ce
  rw [neg_mul]
  linarith

lemma lo4a (a b c d : ℤ) : lo4 a b c d ≤ a := le_trans (min_le_left _ _) (min_le_left _ _)
lemma lo4b (a b c d : ℤ) : lo4 a b c d ≤ b := le_trans (min_le_left _ _) (min_le_right _ _)
lemma lo4c (a b c d : ℤ) : lo4 a b c d ≤ c := le_trans (min_le_right _ _) (min_le_left _ _)
lemma lo4d (a b c d : ℤ) : lo4 a b c d ≤ d := le_trans (min_le_right _ _) (min_le_right _ _)
lemma hi4a (a b c d : ℤ) : a ≤ hi4 a b c d := le_trans (le_max_left _ _) (le_max_left _ _)
lemma hi4b (a b c d : ℤ) : b ≤ hi4 a b c d := le_trans (le_max_right _ _) (le_max_left _ _)
lemma hi4c (a b c d : ℤ) : c ≤ hi4 a b c d := le_trans (le_max_left _ _) (le_max_right _ _)
lemma hi4d (a b c d : ℤ) : d ≤ hi4 a b c d := le_trans (le_max_right _ _) (le_max_right _ _)

lemma corner (l u p : ℤ) (hl : l ≤ p) (hu : p ≤ u) :
    CRALP.DirectedInterval.Contains ((fl l gS : ℝ)/gS) ((ce u gS : ℝ)/gS)
      ((p:ℝ)/((gS*gS : ℤ):ℝ)) :=
  CRALP.DirectedInterval.scaledRatio (fl l gS) (ce u gS) p (gS*gS) gS
    (mul_pos gS_pos gS_pos) gS_pos
    (by
      have h := mul_le_mul_of_nonneg_right ((flLe l gS_pos).trans hl) gS_pos.le
      simpa only [mul_assoc] using h)
    (by
      have h := mul_le_mul_of_nonneg_right (hu.trans (leCe u gS_pos)) gS_pos.le
      simpa only [mul_assoc] using h)

lemma pforce_eq {α : Type} (a : ℤ) (k : ℤ → α) : pforce a k = k a := by
  unfold pforce
  split <;> rfl

lemma gmul_eq (a b : Box) : gmul a b
    = ⟨fl (lo4 (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi)) gS,
       ce (hi4 (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi)) gS⟩ := by
  simp only [gmul, pforce_eq]

lemma gdiv_eq (a b : Box) : gdiv a b
    = ⟨lo4 (fl (a.lo*gS) b.lo) (fl (a.lo*gS) b.hi) (fl (a.hi*gS) b.lo) (fl (a.hi*gS) b.hi),
       hi4 (ce (a.lo*gS) b.lo) (ce (a.lo*gS) b.hi) (ce (a.hi*gS) b.lo) (ce (a.hi*gS) b.hi)⟩ := by
  simp only [gdiv, pforce_eq]

lemma encl_mul {b c : Box} {x y : ℝ} (hx : Encl b x) (hy : Encl c y) :
    Encl (gmul b c) (x * y) := by
  have key : ∀ m n : ℤ, (m:ℝ)/gS * ((n:ℝ)/gS) = ((m*n : ℤ):ℝ)/((gS*gS : ℤ):ℝ) := by
    intro m n
    rw [Int.cast_mul, Int.cast_mul, div_mul_div_comm]
  rw [gmul_eq]
  unfold Encl
  dsimp only
  refine CRALP.DirectedInterval.mulCorners hx hy ?_ ?_ ?_ ?_
  · rw [key]; exact corner _ _ _ (lo4a _ _ _ _) (hi4a _ _ _ _)
  · rw [key]; exact corner _ _ _ (lo4b _ _ _ _) (hi4b _ _ _ _)
  · rw [key]; exact corner _ _ _ (lo4c _ _ _ _) (hi4c _ _ _ _)
  · rw [key]; exact corner _ _ _ (lo4d _ _ _ _) (hi4d _ _ _ _)

lemma scale_cancel (n d : ℤ) (hd : 0 < d) : (n:ℝ)/gS/((d:ℝ)/gS) = (n:ℝ)/d := by
  have h1 : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h2 : (gS:ℝ) ≠ 0 := gS_posR.ne'
  field_simp

lemma low_corner (L n d : ℤ) (hd : 0 < d) (h : L ≤ fl (n*gS) d) :
    (L:ℝ)/gS ≤ (n:ℝ)/d := by
  have dR : (0:ℝ) < d := by exact_mod_cast hd
  have k : L * d ≤ n * gS := (mul_le_mul_of_nonneg_right h hd.le).trans (flLe _ hd)
  rw [div_le_div_iff₀ gS_posR dR]
  exact_mod_cast k

lemma high_corner (U n d : ℤ) (hd : 0 < d) (h : ce (n*gS) d ≤ U) :
    (n:ℝ)/d ≤ (U:ℝ)/gS := by
  have dR : (0:ℝ) < d := by exact_mod_cast hd
  have k : n * gS ≤ U * d := (leCe _ hd).trans (mul_le_mul_of_nonneg_right h hd.le)
  rw [div_le_div_iff₀ dR gS_posR]
  exact_mod_cast k

lemma encl_div {b c : Box} {x y : ℝ} (hx : Encl b x) (hy : Encl c y)
    (h0 : 0 < c.lo) (h1 : 0 < c.hi) : Encl (gdiv b c) (x / y) := by
  rw [gdiv_eq]
  have cl : (0:ℝ) < (c.lo:ℝ)/gS := div_pos (by exact_mod_cast h0) gS_posR
  have ch : (0:ℝ) < (c.hi:ℝ)/gS := div_pos (by exact_mod_cast h1) gS_posR
  have y0 : 0 < y := lt_of_lt_of_le cl hy.1
  have xl : (b.lo:ℝ)/gS / y ≤ x / y := div_le_div_of_nonneg_right hx.1 y0.le
  have xu : x / y ≤ (b.hi:ℝ)/gS / y := div_le_div_of_nonneg_right hx.2 y0.le
  constructor
  · refine le_trans ?_ xl
    by_cases s : 0 ≤ (b.lo:ℝ)/gS
    · refine le_trans ?_ (div_le_div_of_nonneg_left s y0 hy.2)
      rw [scale_cancel _ _ h1]
      exact low_corner _ _ _ h1 (lo4b _ _ _ _)
    · have s' : 0 ≤ -((b.lo:ℝ)/gS) := by linarith [not_le.mp s]
      have m := div_le_div_of_nonneg_left s' cl hy.1
      rw [neg_div, neg_div] at m
      refine le_trans ?_ (neg_le_neg_iff.mp m)
      rw [scale_cancel _ _ h0]
      exact low_corner _ _ _ h0 (lo4a _ _ _ _)
  · refine le_trans xu ?_
    by_cases s : 0 ≤ (b.hi:ℝ)/gS
    · refine le_trans (div_le_div_of_nonneg_left s cl hy.1) ?_
      rw [scale_cancel _ _ h0]
      exact high_corner _ _ _ h0 (hi4c _ _ _ _)
    · have s' : 0 ≤ -((b.hi:ℝ)/gS) := by linarith [not_le.mp s]
      have m := div_le_div_of_nonneg_left s' y0 hy.2
      rw [neg_div, neg_div] at m
      refine le_trans (neg_le_neg_iff.mp m) ?_
      rw [scale_cancel _ _ h1]
      exact high_corner _ _ _ h1 (hi4d _ _ _ _)

lemma encl_kbox : Encl kbox (2 / a) := by
  have e : (2:ℝ) / a = ((20:ℤ):ℝ) / ((11:ℤ):ℝ) := by
    unfold a
    norm_num
  have h11 : (0:ℤ) < 11 := by decide
  rw [e]
  unfold Encl kbox
  dsimp only
  exact ⟨low_corner _ 20 11 h11 le_rfl, high_corner _ 20 11 h11 le_rfl⟩

lemma encl_dd {vi vj xi xj : Box} {Vi Vj Xi Xj : ℝ} (hvi : Encl vi Vi) (hvj : Encl vj Vj)
    (hxi : Encl xi Xi) (hxj : Encl xj Xj) (h0 : 0 < (den vi vj).lo) (h1 : 0 < (den vi vj).hi) :
    Encl (dd vi vj xi xj) (2 / a * (Vj * Xi - Vi * Xj) / (Vj ^ 2 - Vi ^ 2)) := by
  rw [sq, sq]
  exact encl_div (encl_mul encl_kbox (encl_sub (encl_mul hvj hxi) (encl_mul hvi hxj)))
    (encl_sub (encl_mul hvj hvj) (encl_mul hvi hvi)) h0 h1

/-- The per-frequency boxes enclose the quantities of frequency `j`. -/
def Boxes (e : Bool) (j : ℕ) (f : Freq) : Prop :=
  Encl f.v (v j) ∧ Encl f.a (AI e j) ∧ Encl f.t (th j)

lemma swap_dd (A B C D : ℝ) : 2 / a * (A - B) / (C - D) = 2 / a * (B - A) / (D - C) := by
  calc 2 / a * (A - B) / (C - D) = -(2 / a * (A - B)) / -(C - D) := (neg_div_neg_eq _ _).symm
    _ = 2 / a * (B - A) / (D - C) := by
      rw [neg_sub]
      congr 1
      ring

lemma ordered_sound (e : Bool) (i j : ℕ) (f g : Freq) (hf : Boxes e i f) (hg : Boxes e j g)
    (en : Ent) (h : orderedOk f g en = true) :
    Encl en.r (-(2 / a * (v j * AI e i - v i * AI e j) / (v j ^ 2 - v i ^ 2)))
      ∧ Encl en.c (-(2 / a * (v j * th i - v i * th j) / (v j ^ 2 - v i ^ 2))) := by
  unfold orderedOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, hr⟩, hc⟩ := h
  rw [hr, hc]
  exact ⟨encl_neg (encl_dd hf.1 hg.1 hf.2.1 hg.2.1 h0 h1),
    encl_neg (encl_dd hf.1 hg.1 hf.2.2 hg.2.2 h0 h1)⟩

/-- A passing pair encloses the response entry and the correction entry. -/
theorem pair_sound (e : Bool) (i j : ℕ) (hij : i ≠ j) (f g : Freq) (hf : Boxes e i f)
    (hg : Boxes e j g) (en : Ent) (h : pairOk f g en = true) :
    Encl en.r (bE e (some i) (some j) - 2 * sg e * cm e i * cm e j)
      ∧ Encl en.c (cE e (some i) (some j)) := by
  have er : bE e (some i) (some j) - 2 * sg e * cm e i * cm e j
      = -(2 / a * (v j * AI e i - v i * AI e j) / (v j ^ 2 - v i ^ 2)) := by
    rw [show bE e (some i) (some j) = bN e i j from if_neg hij]
    unfold bN
    ring
  have ec : cE e (some i) (some j)
      = -(2 / a * (v j * th i - v i * th j) / (v j ^ 2 - v i ^ 2)) := by
    rw [show cE e (some i) (some j) = -pN i j from if_neg hij, pN_agg]
  rw [er, ec]
  unfold pairOk at h
  by_cases c1 : f.v.lo < g.v.lo
  · rw [if_pos c1] at h
    exact ordered_sound e i j f g hf hg en h
  · rw [if_neg c1] at h
    by_cases c2 : g.v.lo < f.v.lo
    · rw [if_pos c2] at h
      have k := ordered_sound e j i g f hg hf en h
      rw [swap_dd (v i * AI e j), swap_dd (v i * th j)] at k
      exact k
    · rw [if_neg c2] at h
      exact absurd h Bool.false_ne_true

/-- A passing row passes every off-diagonal pair. -/
theorem row_sound (g : Freq) : ∀ (fs : List Freq) (es : List Ent), rowOk g fs es = true →
    ∀ p ∈ fs.zip es, p.1.v.lo ≠ g.v.lo → pairOk p.1 g p.2 = true
  | f :: fs, e :: es, h, p, hp, hne => by
    simp only [rowOk, Bool.and_eq_true] at h
    rw [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · have h1 := h.1
      have hne' : f.v.lo ≠ g.v.lo := hne
      rw [if_neg hne'] at h1
      exact h1
    · exact row_sound g fs es h.2 p hp hne
  | [], [], _, p, hp, _ => by simp at hp
  | [], _ :: _, h, _, _, _ => by simp [rowOk] at h
  | _ :: _, [], h, _, _, _ => by simp [rowOk] at h

/-- The first data row, through the generic soundness. -/
theorem first_row : ∀ p ∈ PilotData.gens.zip PilotData.row0,
    p.1.v.lo ≠ PilotData.row0freq.v.lo → pairOk p.1 PilotData.row0freq p.2 = true :=
  row_sound _ _ _ PilotData.ok0

end CRALP.Pilot

#print axioms CRALP.Pilot.pN_agg
#print axioms CRALP.Pilot.pair_sound
#print axioms CRALP.Pilot.row_sound
#print axioms CRALP.Pilot.first_row
