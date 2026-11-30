import FreqPoleSound
import FreqAllCore

/-! The one-pass computation returns exactly the boxes of `freqCalc`, `diagCalc` and `poleCalc`, so
their soundness theorems apply to it unchanged. -/

namespace CRALP.Freq

open Finset CRALP.Pilot CRALP.Assembly CRALP.GammaSine CRALP.GammaEntries CRALP.Coefficients
  CRALP.Entries CRALP.Digamma CRALP.PoleGamma
open scoped Real BigOperators

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-! ## Quotients and squares when the signs are known -/

lemma ce_le {n d k : ℤ} (hd : 0 < d) (h : n ≤ k * d) : ce n d ≤ k := by
  have h1 : (-k) * d ≤ -n := by rw [neg_mul]; linarith
  have h2 : -k ≤ (-n) / d := (Int.le_ediv_iff_mul_le hd).2 h1
  unfold ce
  linarith

lemma fl_le_ce (n d : ℤ) (hd : 0 < d) : fl n d ≤ ce n d :=
  le_of_mul_le_mul_right ((CRALP.Pilot.flLe n hd).trans (CRALP.Pilot.leCe n hd)) hd

lemma fl_le_fl {n m d : ℤ} (hd : 0 < d) (h : n ≤ m) : fl n d ≤ fl m d := Int.ediv_le_ediv hd h

lemma ce_le_ce {n m d : ℤ} (hd : 0 < d) (h : n ≤ m) : ce n d ≤ ce m d :=
  ce_le hd (h.trans (CRALP.Pilot.leCe m hd))

lemma fl_anti {n d d' : ℤ} (hn : 0 ≤ n) (hd : 0 < d) (h : d ≤ d') : fl n d' ≤ fl n d := by
  have hd' : 0 < d' := lt_of_lt_of_le hd h
  have q0 : 0 ≤ fl n d' := Int.ediv_nonneg hn hd'.le
  exact (Int.le_ediv_iff_mul_le hd).2
    ((mul_le_mul_of_nonneg_left h q0).trans (CRALP.Pilot.flLe n hd'))

lemma ce_anti {n d d' : ℤ} (hn : 0 ≤ n) (hd : 0 < d) (h : d ≤ d') : ce n d' ≤ ce n d := by
  have hd' : 0 < d' := lt_of_lt_of_le hd h
  have k := CRALP.Pilot.leCe n hd
  have q0 : 0 ≤ ce n d := nonneg_of_mul_nonneg_left (hn.trans k) hd
  exact ce_le hd' (k.trans (mul_le_mul_of_nonneg_left h q0))

lemma gS_pos' : (0:ℤ) < gS := CRALP.Pilot.gS_pos

lemma gdiv_pos {a b : Box} (a0 : 0 ≤ a.lo) (a1 : a.lo ≤ a.hi) (b0 : 0 < b.lo) (b1 : b.lo ≤ b.hi) :
    gdiv a b = ⟨fl (a.lo * gS) b.hi, ce (a.hi * gS) b.lo⟩ := by
  have bh : 0 < b.hi := lt_of_lt_of_le b0 b1
  have al : 0 ≤ a.lo * gS := mul_nonneg a0 gS_pos'.le
  have ah : 0 ≤ a.hi * gS := mul_nonneg (a0.trans a1) gS_pos'.le
  have m : a.lo * gS ≤ a.hi * gS := mul_le_mul_of_nonneg_right a1 gS_pos'.le
  unfold gdiv lo4 hi4
  rw [Box.mk.injEq]
  constructor
  · have x1 : fl (a.lo * gS) b.hi ≤ fl (a.lo * gS) b.lo := fl_anti al b0 b1
    have x2 : fl (a.lo * gS) b.hi ≤ fl (a.hi * gS) b.lo := x1.trans (fl_le_fl b0 m)
    have x3 : fl (a.lo * gS) b.hi ≤ fl (a.hi * gS) b.hi := fl_le_fl bh m
    refine le_antisymm ?_ (le_min (le_min x1 le_rfl) (le_min x2 x3))
    exact (min_le_left _ _).trans (min_le_right _ _)
  · have y1 : ce (a.hi * gS) b.hi ≤ ce (a.hi * gS) b.lo := ce_anti ah b0 b1
    have y2 : ce (a.lo * gS) b.lo ≤ ce (a.hi * gS) b.lo := ce_le_ce b0 m
    have y3 : ce (a.lo * gS) b.hi ≤ ce (a.hi * gS) b.lo := (ce_anti al b0 b1).trans y2
    refine le_antisymm (max_le (max_le y2 y3) (max_le le_rfl y1)) ?_
    exact (le_max_left _ _).trans (le_max_right _ _)

lemma gmul_pos {a : Box} (a0 : 0 ≤ a.lo) (a1 : a.lo ≤ a.hi) :
    gmul a a = ⟨fl (a.lo * a.lo) gS, ce (a.hi * a.hi) gS⟩ := by
  have h0 : 0 ≤ a.hi := a0.trans a1
  have ll : a.lo * a.lo ≤ a.lo * a.hi := mul_le_mul_of_nonneg_left a1 a0
  have lh : a.lo * a.hi ≤ a.hi * a.hi := mul_le_mul_of_nonneg_right a1 h0
  have c : a.hi * a.lo = a.lo * a.hi := mul_comm _ _
  unfold gmul lo4 hi4
  rw [c]
  simp only [min_eq_left ll, max_eq_right ll, min_eq_left lh, max_eq_right lh]

/-! ## The shift sums on natural numbers -/

lemma nforce_eq {α : Type} (a : ℕ) (k : ℕ → α) : nforce a k = k a := by
  unfold nforce
  split <;> rfl

lemma gN_cast : (gN:ℤ) = gS := by
  unfold gN gS
  norm_num

lemma gN_pos : 0 < gN := by
  unfold gN
  positivity

lemma natFl (n d : ℕ) : ((n/d : ℕ) : ℤ) = fl (n:ℤ) (d:ℤ) := by
  unfold fl
  exact Int.natCast_ediv n d

lemma natCe (n d : ℕ) (hd : 0 < d) : (((n + (d-1))/d : ℕ) : ℤ) = ce (n:ℤ) (d:ℤ) := by
  set q := (n + (d-1))/d with hq
  have h1 := Nat.div_add_mod (n + (d-1)) d
  have h2 := Nat.mod_lt (n + (d-1)) hd
  rw [← hq] at h1
  have a1 : n ≤ q * d := by rw [mul_comm]; omega
  have a2 : q * d + 1 ≤ n + d := by rw [mul_comm]; omega
  have dZ : (0:ℤ) < (d:ℤ) := by exact_mod_cast hd
  have b1 : (n:ℤ) ≤ (q:ℤ) * d := by exact_mod_cast a1
  have b2 : (q:ℤ) * d + 1 ≤ (n:ℤ) + d := by exact_mod_cast a2
  have u : ce (n:ℤ) (d:ℤ) ≤ q := ce_le dZ b1
  have l := CRALP.Pilot.leCe (n:ℤ) dZ
  have lt : (q:ℤ) * d < (ce (n:ℤ) (d:ℤ) + 1) * d := by
    rw [add_mul, one_mul]
    omega
  have := lt_of_mul_lt_mul_right lt dZ.le
  omega

/-- The denominator box of shift term `m`. -/
def shD (y2 : Box) (m : ℕ) : Box := gadd (ofQ ((4*(m:ℤ)+1)*(4*(m:ℤ)+1)) 16) y2
def shS (y y2 : Box) (m : ℕ) : Box := gdiv y (shD y2 m)
def shTm (y2 : Box) (m : ℕ) : Box := gdiv (ofQ (4*(m:ℤ)+1) 4) (shD y2 m)
def shPm (y y2 : Box) (m : ℕ) : Box :=
  gsub (gmul (shTm y2 m) (shTm y2 m)) (gmul (shS y y2 m) (shS y y2 m))

structure Pos (y y2 : Box) : Prop where
  y0 : 0 ≤ y.lo
  y1 : y.lo ≤ y.hi
  z0 : 0 ≤ y2.lo
  z1 : y2.lo ≤ y2.hi

/-- One step of the natural-number loop adds the endpoints of the term boxes. -/
lemma shN_step (y y2 : Box) (h : Pos y y2) (n m al ah bl bh pl ph ml mh : ℕ) :
    ∃ sl sh tl th : ℕ,
      shN y.lo.toNat y.hi.toNat y2.lo.toNat y2.hi.toNat (n+1) m al ah bl bh pl ph ml mh
        = shN y.lo.toNat y.hi.toNat y2.lo.toNat y2.hi.toNat n (m+1) (al+sl) (ah+sh) (bl+tl)
            (bh+th) (pl + tl*tl/gN) (ph + (th*th + (gN-1))/gN) (ml + sl*sl/gN)
            (mh + (sh*sh + (gN-1))/gN)
      ∧ shS y y2 m = ⟨(sl:ℤ), (sh:ℤ)⟩ ∧ shTm y2 m = ⟨(tl:ℤ), (th:ℤ)⟩ := by
  have yl : ((y.lo.toNat : ℕ) : ℤ) = y.lo := Int.toNat_of_nonneg h.y0
  have yh : ((y.hi.toNat : ℕ) : ℤ) = y.hi := Int.toNat_of_nonneg (h.y0.trans h.y1)
  have zl : ((y2.lo.toNat : ℕ) : ℤ) = y2.lo := Int.toNat_of_nonneg h.z0
  have zh : ((y2.hi.toNat : ℕ) : ℤ) = y2.hi := Int.toNat_of_nonneg (h.z0.trans h.z1)
  set k := 4*m+1 with hk
  set kk := k*k*gN with hkk
  set dl := kk/16 + y2.lo.toNat with hdl
  set dh := (kk+15)/16 + y2.hi.toNat with hdh
  set cl := k*gN/4 with hcl
  set ch := (k*gN+3)/4 with hch
  have kZ : ((k:ℕ):ℤ) = 4*(m:ℤ)+1 := by rw [hk]; push_cast; ring
  have g0 := gN_pos
  have k1 : 0 < k := by omega
  have big : 16 ≤ kk := by
    have a : 1 ≤ k*k := Nat.mul_pos k1 k1
    have b : 16 ≤ gN := by unfold gN; norm_num
    calc 16 ≤ 1 * gN := by omega
      _ ≤ k*k*gN := Nat.mul_le_mul_right _ a
  have dl0 : 0 < dl := by
    have : 0 < kk/16 := Nat.div_pos big (by norm_num)
    omega
  have le_d : dl ≤ dh := by
    have a : kk/16 ≤ (kk+15)/16 := Nat.div_le_div_right (by omega)
    have b : y2.lo.toNat ≤ y2.hi.toNat := Int.toNat_le_toNat h.z1
    omega
  have dh0 : 0 < dh := lt_of_lt_of_le dl0 le_d
  have kkZ : ((kk:ℕ):ℤ) = (4*(m:ℤ)+1)*(4*(m:ℤ)+1) * gS := by
    rw [hkk]
    push_cast
    rw [kZ, gN_cast]
  have c16 : ((kk+15)/16 : ℕ) = (kk + (16-1))/16 := rfl
  have D : shD y2 m = ⟨(dl:ℤ), (dh:ℤ)⟩ := by
    unfold shD gadd ofQ
    rw [Box.mk.injEq]
    constructor
    · rw [hdl, Nat.cast_add, natFl, kkZ, zl]
      rfl
    · rw [hdh, Nat.cast_add, c16, natCe _ _ (by norm_num), kkZ, zh]
      rfl
  have c4 : ((k*gN+3)/4 : ℕ) = (k*gN + (4-1))/4 := rfl
  have kgZ : (((k*gN : ℕ)) : ℤ) = (4*(m:ℤ)+1) * gS := by
    push_cast
    rw [kZ, gN_cast]
  have C : ofQ (4*(m:ℤ)+1) 4 = ⟨(cl:ℤ), (ch:ℤ)⟩ := by
    unfold ofQ
    rw [Box.mk.injEq]
    constructor
    · rw [hcl, natFl, kgZ]
      rfl
    · rw [hch, c4, natCe _ _ (by norm_num), kgZ]
      rfl
  have cc : cl ≤ ch := by
    rw [hcl, hch]
    exact Nat.div_le_div_right (by omega)
  have dlZ : (0:ℤ) < (dl:ℤ) := by exact_mod_cast dl0
  have leZ : (dl:ℤ) ≤ (dh:ℤ) := by exact_mod_cast le_d
  clear_value k kk dl dh cl ch
  refine ⟨y.lo.toNat * gN / dh, (y.hi.toNat * gN + (dl-1))/dl, cl * gN / dh,
    (ch * gN + (dl-1))/dl, ?_, ?_, ?_⟩
  · conv_lhs => unfold shN
    simp only [nforce_eq]
    rw [← hk, ← hkk, ← hdl, ← hdh, ← hcl, ← hch]
  · unfold shS
    rw [D, gdiv_pos h.y0 h.y1 dlZ leZ, Box.mk.injEq]
    constructor
    · rw [natFl, Nat.cast_mul, yl, gN_cast]
    · rw [natCe _ _ dl0, Nat.cast_mul, yh, gN_cast]
  · unfold shTm
    have c0 : (0:ℤ) ≤ (cl:ℤ) := Int.natCast_nonneg _
    have c1 : (cl:ℤ) ≤ (ch:ℤ) := by exact_mod_cast cc
    rw [D, C, gdiv_pos (a := ⟨(cl:ℤ), (ch:ℤ)⟩) (b := ⟨(dl:ℤ), (dh:ℤ)⟩) c0 c1 dlZ leZ,
      Box.mk.injEq]
    constructor
    · rw [natFl, Nat.cast_mul, gN_cast]
    · rw [natCe _ _ dl0, Nat.cast_mul, gN_cast]

lemma sq_box (x w : ℕ) (hxw : x ≤ w) :
    gmul (⟨(x:ℤ), (w:ℤ)⟩ : Box) ⟨(x:ℤ), (w:ℤ)⟩
      = ⟨((x*x/gN : ℕ) : ℤ), (((w*w + (gN-1))/gN : ℕ) : ℤ)⟩ := by
  have c0 : (0:ℤ) ≤ (x:ℤ) := Int.natCast_nonneg _
  have c1 : (x:ℤ) ≤ (w:ℤ) := by exact_mod_cast hxw
  rw [gmul_pos (a := ⟨(x:ℤ), (w:ℤ)⟩) c0 c1, Box.mk.injEq]
  constructor
  · rw [natFl, Nat.cast_mul, gN_cast]
  · rw [natCe _ _ gN_pos, Nat.cast_mul, gN_cast]

lemma shN_sum (y y2 : Box) (h : Pos y y2) : ∀ n m al ah bl bh pl ph ml mh : ℕ,
    shN y.lo.toNat y.hi.toNat y2.lo.toNat y2.hi.toNat n m al ah bl bh pl ph ml mh
      = (⟨(al:ℤ) + ∑ i ∈ range n, (shS y y2 (m+i)).lo,
          (ah:ℤ) + ∑ i ∈ range n, (shS y y2 (m+i)).hi⟩,
         ⟨(bl:ℤ) + ∑ i ∈ range n, (shTm y2 (m+i)).lo,
          (bh:ℤ) + ∑ i ∈ range n, (shTm y2 (m+i)).hi⟩,
         ⟨(pl:ℤ) - (mh:ℤ) + ∑ i ∈ range n, (shPm y y2 (m+i)).lo,
          (ph:ℤ) - (ml:ℤ) + ∑ i ∈ range n, (shPm y y2 (m+i)).hi⟩)
  | 0, m, al, ah, bl, bh, pl, ph, ml, mh => by simp [shN]
  | n+1, m, al, ah, bl, bh, pl, ph, ml, mh => by
    obtain ⟨sl, sh, tl, th, step, S, T⟩ := shN_step y y2 h n m al ah bl bh pl ph ml mh
    have dpos : 0 < (shD y2 m).lo := by
      have a : 0 < (ofQ ((4*(m:ℤ)+1)*(4*(m:ℤ)+1)) 16).lo := by
        refine ofQ_lo_pos _ _ (by norm_num) ?_
        have k1 : (1:ℤ) ≤ (4*(m:ℤ)+1)*(4*(m:ℤ)+1) := by
          have : (0:ℤ) ≤ (m:ℤ) := Int.natCast_nonneg m
          nlinarith
        have g : (16:ℤ) ≤ gS := by unfold gS; norm_num
        calc (16:ℤ) ≤ 1 * gS := by omega
          _ ≤ _ := mul_le_mul_of_nonneg_right k1 gS_pos'.le
      show 0 < (ofQ ((4*(m:ℤ)+1)*(4*(m:ℤ)+1)) 16).lo + y2.lo
      exact add_pos_of_pos_of_nonneg a h.z0
    have sle : sl ≤ sh := by
      have dle : (shD y2 m).lo ≤ (shD y2 m).hi := by
        show (ofQ _ 16).lo + y2.lo ≤ (ofQ _ 16).hi + y2.hi
        refine add_le_add ?_ h.z1
        exact (fl_le_ce _ _ (by norm_num))
      have e : shS y y2 m = ⟨fl (y.lo * gS) (shD y2 m).hi, ce (y.hi * gS) (shD y2 m).lo⟩ :=
        gdiv_pos h.y0 h.y1 dpos dle
      have : (shS y y2 m).lo ≤ (shS y y2 m).hi := by
        rw [e]
        show fl (y.lo * gS) (shD y2 m).hi ≤ ce (y.hi * gS) (shD y2 m).lo
        have y0 : 0 ≤ y.lo * gS := mul_nonneg h.y0 gS_pos'.le
        exact (fl_anti y0 dpos dle).trans ((fl_le_ce _ _ dpos).trans
          (ce_le_ce dpos (mul_le_mul_of_nonneg_right h.y1 gS_pos'.le)))
      rw [S] at this
      have le' : (sl:ℤ) ≤ (sh:ℤ) := this
      exact_mod_cast le'
    have tle : tl ≤ th := by
      have dle : (shD y2 m).lo ≤ (shD y2 m).hi := by
        show (ofQ _ 16).lo + y2.lo ≤ (ofQ _ 16).hi + y2.hi
        exact add_le_add (fl_le_ce _ _ (by norm_num)) h.z1
      set c := ofQ (4*(m:ℤ)+1) 4 with hc
      have kg : 0 ≤ (4*(m:ℤ)+1) * gS := mul_nonneg (by omega) gS_pos'.le
      have c0 : 0 ≤ c.lo := Int.ediv_nonneg kg (by norm_num)
      have c1 : c.lo ≤ c.hi := fl_le_ce _ _ (by norm_num)
      have e : shTm y2 m = ⟨fl (c.lo * gS) (shD y2 m).hi, ce (c.hi * gS) (shD y2 m).lo⟩ :=
        gdiv_pos c0 c1 dpos dle
      have : (shTm y2 m).lo ≤ (shTm y2 m).hi := by
        rw [e]
        show fl (c.lo * gS) (shD y2 m).hi ≤ ce (c.hi * gS) (shD y2 m).lo
        have y0 : 0 ≤ c.lo * gS := mul_nonneg c0 gS_pos'.le
        exact (fl_anti y0 dpos dle).trans ((fl_le_ce _ _ dpos).trans
          (ce_le_ce dpos (mul_le_mul_of_nonneg_right c1 gS_pos'.le)))
      rw [T] at this
      have le' : (tl:ℤ) ≤ (th:ℤ) := this
      exact_mod_cast le'
    have P : shPm y y2 m = ⟨((tl*tl/gN : ℕ):ℤ) - (((sh*sh + (gN-1))/gN : ℕ):ℤ),
        (((th*th + (gN-1))/gN : ℕ):ℤ) - ((sl*sl/gN : ℕ):ℤ)⟩ := by
      unfold shPm
      rw [S, T, sq_box tl th tle, sq_box sl sh sle]
      rfl
    have shift : ∀ f : ℕ → ℤ, ∑ i ∈ range (n+1), f (m+i) = f m + ∑ i ∈ range n, f (m+1+i) := by
      intro f
      rw [sum_range_succ', add_comm (∑ i ∈ range n, f (m+(i+1))), add_zero]
      congr 1
      exact sum_congr rfl fun i _ => by rw [add_assoc, add_comm 1 i]
    rw [step, shN_sum y y2 h n (m+1), shift (fun i => (shS y y2 i).lo),
      shift (fun i => (shS y y2 i).hi), shift (fun i => (shTm y2 i).lo),
      shift (fun i => (shTm y2 i).hi), shift (fun i => (shPm y y2 i).lo),
      shift (fun i => (shPm y y2 i).hi), S, T, P]
    simp only [Prod.mk.injEq, Box.mk.injEq, Nat.cast_add]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

lemma shiftS_sum (y y2 : Box) : ∀ M : ℕ, shiftS y y2 M
    = ⟨∑ i ∈ range M, (shS y y2 i).lo, ∑ i ∈ range M, (shS y y2 i).hi⟩
  | 0 => by simp [shiftS]
  | M+1 => by
    unfold shiftS
    simp only [forceB_eq]
    rw [shiftS_sum y y2 M, sum_range_succ, sum_range_succ]
    rfl

lemma sh1_sum (y2 : Box) : ∀ M : ℕ, sh1 y2 M
    = ⟨∑ i ∈ range M, (shTm y2 i).lo, ∑ i ∈ range M, (shTm y2 i).hi⟩
  | 0 => by simp [sh1]
  | M+1 => by
    unfold sh1
    simp only [forceB_eq]
    rw [sh1_sum y2 M, sum_range_succ, sum_range_succ]
    rfl

lemma sh2_sum (y y2 : Box) : ∀ M : ℕ, sh2 y y2 M
    = ⟨∑ i ∈ range M, (shPm y y2 i).lo, ∑ i ∈ range M, (shPm y y2 i).hi⟩
  | 0 => by simp [sh2]
  | M+1 => by
    unfold sh2
    simp only [forceB_eq]
    rw [sh2_sum y y2 M, sum_range_succ, sum_range_succ]
    rfl

theorem shNat_eq (y y2 : Box) (h : Pos y y2) :
    shNat y y2 = (shiftS y y2 128, sh1 y2 128, sh2 y y2 128) := by
  unfold shNat
  rw [shN_sum y y2 h, shiftS_sum, sh1_sum, sh2_sum]
  simp only [zero_add, Nat.cast_zero, sub_zero]

/-! ## The one pass against the three separate computations -/

lemma esAll_eq (v2 : Box) : ∀ (n m : ℕ) (num a b : Box),
    esAll v2 n m num a b = (esL v2 n m num a, e2sL v2 n m num b)
  | 0, _, _, _, _ => by simp [esAll, esL, e2sL]
  | n+1, m, num, a, b => by
    unfold esAll esL e2sL
    simp only [forceB_eq]
    exact esAll_eq v2 n (m+1) _ _ _

lemma psiAll_eq {α : Type} (y : Box) (h : Pos y (gmul y y))
    (k : Box → Box → Box → Bool → Bool → α) :
    psiAll y k = k (imPsi y).1 (psiRe y).1 (psiRe y).2.1 (imPsi y).2 (psiRe y).2.2 := by
  unfold psiAll imPsi psiRe
  simp only [forceB_eq]
  rw [shNat_eq _ _ h]
  try (rcases argB y with ⟨arg, oa⟩
       simp only [forceB_eq]
       rfl)

/-! ### The prime sums -/

def otB (v : Box) : Bool :=
  (trigB 2 v).2.2 && (trigB 3 v).2.2 && (trigB 4 v).2.2 && (trigB 5 v).2.2
    && (trigB 7 v).2.2 && (trigB 8 v).2.2 && (trigB 9 v).2.2

lemma th_term (n : ℕ) (v : Box) : (thetaOne n v).1 = gmul (wL n) (trigB n v).1 := by
  unfold thetaOne trigB
  simp only [forceB_eq, force_eq]

lemma th_ok (n : ℕ) (v : Box) : (thetaOne n v).2 = (trigB n v).2.2 := by
  unfold thetaOne trigB
  simp only [forceB_eq, force_eq]

lemma pd_one (n : ℕ) (v : Box) : (pOne n v).1 = pdTrm n v (trigB n v).1 (trigB n v).2.1
    ∧ (pOne n v).2 = (trigB n v).2.2 := by
  unfold pOne pdTrm
  rcases trigB n v with ⟨s, c, o⟩
  exact ⟨rfl, rfl⟩

lemma pp_one (e : Bool) (n : ℕ) (v : Box) :
    (ppOne e n v).1 = ppTrm e n v (trigB n v).1 (trigB n v).2.1
      ∧ (ppOne e n v).2 = (trigB n v).2.2 := by
  unfold ppOne ppTrm
  rcases trigB n v with ⟨s, c, o⟩
  exact ⟨rfl, rfl⟩

lemma thB_fst (v : Box) : (thB v).1 = sum7 (gmul (wL 2) (trigB 2 v).1)
    (gmul (wL 3) (trigB 3 v).1) (gmul (wL 4) (trigB 4 v).1) (gmul (wL 5) (trigB 5 v).1)
    (gmul (wL 7) (trigB 7 v).1) (gmul (wL 8) (trigB 8 v).1) (gmul (wL 9) (trigB 9 v).1) := by
  have h : (thB v).1 = sum7 (thetaOne 2 v).1 (thetaOne 3 v).1 (thetaOne 4 v).1
    (thetaOne 5 v).1 (thetaOne 7 v).1 (thetaOne 8 v).1 (thetaOne 9 v).1 := rfl
  rw [h]
  simp only [th_term]

lemma thB_snd (v : Box) : (thB v).2 = otB v := by
  have h : (thB v).2 = ((thetaOne 2 v).2 && (thetaOne 3 v).2 && (thetaOne 4 v).2
    && (thetaOne 5 v).2 && (thetaOne 7 v).2 && (thetaOne 8 v).2 && (thetaOne 9 v).2) := rfl
  rw [h]
  simp only [th_ok, otB]

lemma pdB_fst (v : Box) : (pdB v).1 = gmul (ofQ 10 11)
    (sum7 (pdTrm 2 v (trigB 2 v).1 (trigB 2 v).2.1) (pdTrm 3 v (trigB 3 v).1 (trigB 3 v).2.1)
      (pdTrm 4 v (trigB 4 v).1 (trigB 4 v).2.1) (pdTrm 5 v (trigB 5 v).1 (trigB 5 v).2.1)
      (pdTrm 7 v (trigB 7 v).1 (trigB 7 v).2.1) (pdTrm 8 v (trigB 8 v).1 (trigB 8 v).2.1)
      (pdTrm 9 v (trigB 9 v).1 (trigB 9 v).2.1)) := by
  have h : (pdB v).1 = gmul (ofQ 10 11) (sum7 (pOne 2 v).1 (pOne 3 v).1 (pOne 4 v).1
    (pOne 5 v).1 (pOne 7 v).1 (pOne 8 v).1 (pOne 9 v).1) := rfl
  rw [h]
  simp only [(pd_one _ _).1]

lemma pdB_snd (v : Box) : (pdB v).2 = otB v := by
  have h : (pdB v).2 = ((pOne 2 v).2 && (pOne 3 v).2 && (pOne 4 v).2 && (pOne 5 v).2
    && (pOne 7 v).2 && (pOne 8 v).2 && (pOne 9 v).2) := rfl
  rw [h]
  simp only [(pd_one _ _).2, otB]

lemma ppB_fst (e : Bool) (v : Box) : (ppB e v).1 = sum7
    (ppTrm e 2 v (trigB 2 v).1 (trigB 2 v).2.1) (ppTrm e 3 v (trigB 3 v).1 (trigB 3 v).2.1)
    (ppTrm e 4 v (trigB 4 v).1 (trigB 4 v).2.1) (ppTrm e 5 v (trigB 5 v).1 (trigB 5 v).2.1)
    (ppTrm e 7 v (trigB 7 v).1 (trigB 7 v).2.1) (ppTrm e 8 v (trigB 8 v).1 (trigB 8 v).2.1)
    (ppTrm e 9 v (trigB 9 v).1 (trigB 9 v).2.1) := by
  have h : (ppB e v).1 = sum7 (ppOne e 2 v).1 (ppOne e 3 v).1 (ppOne e 4 v).1
    (ppOne e 5 v).1 (ppOne e 7 v).1 (ppOne e 8 v).1 (ppOne e 9 v).1 := rfl
  rw [h]
  simp only [(pp_one _ _ _).1]

lemma ppB_snd (e : Bool) (v : Box) : (ppB e v).2 = otB v := by
  have h : (ppB e v).2 = ((ppOne e 2 v).2 && (ppOne e 3 v).2 && (ppOne e 4 v).2
    && (ppOne e 5 v).2 && (ppOne e 7 v).2 && (ppOne e 8 v).2 && (ppOne e 9 v).2) := rfl
  rw [h]
  simp only [(pp_one _ _ _).2, otB]

lemma forceT_eq {α : Type} (t : Box × Box × Bool) (k : Box → Box → Bool → α) :
    forceT t k = k t.1 t.2.1 t.2.2 := by
  unfold forceT
  rcases t with ⟨s, c, o⟩
  simp only [forceB_eq]

lemma primeAll_eq {α : Type} (e : Bool) (v : Box) (k : Box → Box → Box → Bool → α) :
    primeAll e v k = k (thB v).1 (pdB v).1 (ppB e v).1 (otB v) := by
  rw [thB_fst, pdB_fst, ppB_fst]
  unfold primeAll otB
  simp only [forceT_eq, forceB_eq]

lemma pos_y (j : ℕ) : Pos (divN (vB j) 2) (gmul (divN (vB j) 2) (divN (vB j) 2)) := by
  have v0 : 0 ≤ (vB j).lo := vB_lo j
  have vle : (vB j).lo ≤ (vB j).hi := lo_le_hi (encl_v j)
  have y0 : 0 ≤ (divN (vB j) 2).lo := Int.ediv_nonneg v0 (by norm_num)
  have y1 : (divN (vB j) 2).lo ≤ (divN (vB j) 2).hi :=
    (fl_le_fl (by norm_num) vle).trans (fl_le_ce _ _ (by norm_num))
  have sq := gmul_pos (a := divN (vB j) 2) y0 y1
  refine ⟨y0, y1, sq_lo_nonneg y0 y1, ?_⟩
  rw [sq]
  exact (fl_le_fl gS_pos' (mul_le_mul y1 y1 y0 (y0.trans y1))).trans (fl_le_ce _ _ gS_pos')

/-! ### The three separate computations, written out -/

lemma freqCalc_eq (e : Bool) (j : ℕ) :
    (freqCalc e j).1.v = vB j
    ∧ (freqCalc e j).1.a = gadd (gadd (divN (imPsi (divN (vB j) 2)).1 2)
        (if e then gmul (vB j) (widen (esL (gmul (vB j) (vB j)) 44 0 e1L ⟨0, 0⟩) 1)
          else gneg (gmul (vB j) (widen (esL (gmul (vB j) (vB j)) 44 0 e1L ⟨0, 0⟩) 1))))
        (thB (vB j)).1
    ∧ (freqCalc e j).1.t = (thB (vB j)).1
    ∧ (freqCalc e j).2 = ((thB (vB j)).2 && (imPsi (divN (vB j) 2)).2) := by
  unfold freqCalc
  simp only [forceB_eq]
  generalize vB j = v
  generalize thB v = t
  generalize imPsi (divN v 2) = p
  obtain ⟨th, o1⟩ := t
  obtain ⟨psi, o2⟩ := p
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (try simp only [forceB_eq, aiB, esB]) <;> (try rfl)

lemma bdE_eq (e : Bool) (v im re0 re1 pd : Box) :
    bdE e v (gmul v v) im re0 re1 pd (widen (e2sL (gmul v v) 44 0 e1L ⟨0, 0⟩) 1)
      = bdB e v (gmul v v) im re0 re1 pd := by
  unfold bdE bdB e2sB
  simp only [forceB_eq]

lemma diagCalc_eq (e : Bool) (j : ℕ) :
    (diagCalc e j).1 = bdB e (vB j) (gmul (vB j) (vB j)) (imPsi (divN (vB j) 2)).1
        (psiRe (divN (vB j) 2)).1 (psiRe (divN (vB j) 2)).2.1 (pdB (vB j)).1
    ∧ (diagCalc e j).2.1 = gsub (ofQ (dcapQ j).1 (dcapQ j).2) (pdB (vB j)).1
    ∧ (diagCalc e j).2.2 = ((imPsi (divN (vB j) 2)).2 && (psiRe (divN (vB j) 2)).2.2
        && (pdB (vB j)).2) := by
  unfold diagCalc
  simp only [forceB_eq]
  generalize vB j = v
  generalize imPsi (divN v 2) = im
  generalize psiRe (divN v 2) = re
  generalize pdB v = pd
  refine ⟨?_, ?_, ?_⟩ <;> (try simp only [forceB_eq]) <;> (try rfl)

lemma poleCalc_eq (e : Bool) (j : ℕ) :
    (poleCalc e j).1 = bmpB e (vB j)
        (gdiv (scale 2 (gmul (vB j) (b0B e)))
          (gmul rootAL (gadd (gmul (vB j) (vB j)) (ofQ 1 4))))
        (gdiv (scale 2 (ppB e (vB j)).1) (gmul rootAL (gadd (gmul (vB j) (vB j)) (ofQ 1 4))))
        (gsub (psiRe (divN (vB j) 2)).1 psiQL)
        (espB e (vB j) (gmul (vB j) (vB j)) (gadd (gmul (vB j) (vB j)) (ofQ 1 4))
          (imPsi (divN (vB j) 2)).1 (gsub (psiRe (divN (vB j) 2)).1 psiQL))
    ∧ (poleCalc e j).2.1 = gsub (gmul (ofQ (dcapQ j).1 (dcapQ j).2)
        (gdiv (scale 2 (gmul (vB j) (b0B e)))
          (gmul rootAL (gadd (gmul (vB j) (vB j)) (ofQ 1 4)))))
        (gdiv (scale 2 (ppB e (vB j)).1) (gmul rootAL (gadd (gmul (vB j) (vB j)) (ofQ 1 4))))
    ∧ (poleCalc e j).2.2 = ((imPsi (divN (vB j) 2)).2 && (psiRe (divN (vB j) 2)).2.2
        && (ppB e (vB j)).2
        && divOk (vB j) (gmul (vB j) (vB j)) (gadd (gmul (vB j) (vB j)) (ofQ 1 4))) := by
  unfold poleCalc
  simp only [forceB_eq]
  generalize vB j = w
  generalize imPsi (divN w 2) = im
  generalize psiRe (divN w 2) = re
  generalize ppB e w = pp
  refine ⟨?_, ?_, ?_⟩ <;> (try simp only [forceB_eq]) <;> (try rfl)

/-- The one pass hands `k` the boxes of the three separate computations, and its flag implies
theirs. -/
theorem allK_eq {α : Type} (e : Bool) (j : ℕ)
    (k : Box → Box → Box → Box → Box → Box → Box → Bool → α) :
    ∃ o : Bool, allK e j k = k (freqCalc e j).1.v (freqCalc e j).1.a (freqCalc e j).1.t
        (diagCalc e j).1 (diagCalc e j).2.1 (poleCalc e j).1 (poleCalc e j).2.1 o
      ∧ (o = true → (freqCalc e j).2 = true ∧ (diagCalc e j).2.2 = true
          ∧ (poleCalc e j).2.2 = true) := by
  have p := pos_y j
  obtain ⟨F1, F2, F3, F4⟩ := freqCalc_eq e j
  obtain ⟨D1, D2, D3⟩ := diagCalc_eq e j
  obtain ⟨P1, P2, P3⟩ := poleCalc_eq e j
  refine ⟨(imPsi (divN (vB j) 2)).2 && (psiRe (divN (vB j) 2)).2.2 && otB (vB j)
    && divOk (vB j) (gmul (vB j) (vB j)) (gadd (gmul (vB j) (vB j)) (ofQ 1 4)), ?_, ?_⟩
  · rw [F1, F2, F3, D1, D2, P1, P2, ← bdE_eq]
    unfold allK
    simp only [forceB_eq]
    rw [psiAll_eq _ p, primeAll_eq, esAll_eq]
    try simp only [forceB_eq]
    try rfl
  · intro o
    simp only [Bool.and_eq_true] at o
    obtain ⟨⟨⟨oa, ol⟩, op⟩, od⟩ := o
    refine ⟨?_, ?_, ?_⟩
    · rw [F4, thB_snd, Bool.and_eq_true]
      exact ⟨op, oa⟩
    · rw [D3, pdB_snd]
      simp only [Bool.and_eq_true]
      exact ⟨⟨oa, ol⟩, op⟩
    · rw [P3, ppB_snd]
      simp only [Bool.and_eq_true]
      exact ⟨⟨⟨oa, ol⟩, op⟩, od⟩

lemma eq_sameB {a b : Box} (h : sameB a b = true) : a = b := by
  unfold sameB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  cases a
  cases b
  simp_all

lemma allCheck_def (e : Bool) (j : ℕ) (v' a' t' bd cd bp cp : Box) :
    allCheck e j v' a' t' bd cd bp cp = allK e j (fun x1 x2 x3 x4 x5 x6 x7 ok =>
      ok && sameB x1 v' && sameB x2 a' && sameB x3 t' && sameB x4 bd && sameB x5 cd
        && sameB x6 bp && sameB x7 cp) := rfl

/-- The comparison step with the three computations abstract. The kernel must never evaluate them
at a variable `j`, so everything here is a variable. -/
lemma glue (e : Bool) (j : ℕ) (fc : Freq × Bool) (dc pc : Box × Box × Bool) (o : Bool)
    (v' a' t' bd cd bp cp : Box) (BD CD BP CP : ℝ)
    (F : fc.2 = true → Boxes e j fc.1)
    (D : dc.2.2 = true → Encl dc.1 BD ∧ Encl dc.2.1 CD)
    (P : pc.2.2 = true → Encl pc.1 BP ∧ Encl pc.2.1 CP)
    (flags : o = true → fc.2 = true ∧ dc.2.2 = true ∧ pc.2.2 = true)
    (h : (o && sameB fc.1.v v' && sameB fc.1.a a' && sameB fc.1.t t' && sameB dc.1 bd
      && sameB dc.2.1 cd && sameB pc.1 bp && sameB pc.2.1 cp) = true) :
    Boxes e j ⟨v', a', t'⟩ ∧ Encl bd BD ∧ Encl cd CD ∧ Encl bp BP ∧ Encl cp CP := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ok, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  obtain ⟨f1, f2, f3⟩ := flags ok
  rw [← eq_sameB h1, ← eq_sameB h2, ← eq_sameB h3, ← eq_sameB h4, ← eq_sameB h5,
    ← eq_sameB h6, ← eq_sameB h7]
  have B := F f1
  unfold Boxes at B ⊢
  exact ⟨⟨B.1, B.2.1, B.2.2⟩, (D f2).1, (D f2).2, (P f3).1, (P f3).2⟩

/-- A passing one-pass check proves every per-frequency range of `j`. -/
theorem all_sound (e : Bool) (j : ℕ) (hj : 1 ≤ j) (v' a' t' bd cd bp cp : Box)
    (h : allCheck e j v' a' t' bd cd bp cp = true) :
    Boxes e j ⟨v', a', t'⟩
      ∧ Encl bd (CRALP.Assemble.bE e (some j) (some j))
      ∧ Encl cd (CRALP.Assemble.cE e (some j) (some j))
      ∧ Encl bp (CRALP.Assemble.bE e (some j) none)
      ∧ Encl cp (CRALP.Assemble.cE e (some j) none) := by
  obtain ⟨o, eq, flags⟩ := allK_eq e j (fun x1 x2 x3 x4 x5 x6 x7 ok =>
    ok && sameB x1 v' && sameB x2 a' && sameB x3 t' && sameB x4 bd && sameB x5 cd
      && sameB x6 bp && sameB x7 cp)
  exact glue e j (freqCalc e j) (diagCalc e j) (poleCalc e j) o v' a' t' bd cd bp cp _ _ _ _
    (freq_sound e j hj) (diag_sound e j hj) (pole_sound e j hj) flags
    (eq.symm.trans ((allCheck_def e j v' a' t' bd cd bp cp).symm.trans h))

end CRALP.Freq

#print axioms CRALP.Freq.shNat_eq
#print axioms CRALP.Freq.allK_eq
#print axioms CRALP.Freq.all_sound
