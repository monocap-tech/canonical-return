import SumSound
import FarCore
import FreqFarSound
import FarMatrix

/-! Soundness of the far-tail box code: enclosed coefficients give enclosed charges, pole entries,
`tauT` and `tT`. -/

namespace CRALP.Rows

set_option autoImplicit false

open Finset Matrix CRALP.Pilot CRALP.Freq CRALP.Assembly CRALP.Short CRALP.Reduce
  CRALP.Assemble CRALP.GammaSine CRALP.GammaEntries CRALP.PoleGamma CRALP.Represent
  CRALP.Entries CRALP.Checks CRALP.FarCoeff CRALP.FarSeries CRALP.FarPole CRALP.FarMatrix
open scoped Real BigOperators

variable (F : Frame)

/-! ## Square roots supplied as data -/

lemma sqOk_sound {s q : Box} {x : ℝ} (h : Encl q x) (ok : sqOk s q = true) :
    Encl s (Real.sqrt x) := by
  unfold sqOk at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨l0, u0⟩, l2⟩, u2⟩ := ok
  have g0 : (0:ℝ) < (gS:ℝ) := by exact_mod_cast CRALP.Pilot.gS_pos
  have hq := (encl_iff _ _).1 h
  have l0R : (0:ℝ) ≤ (s.lo:ℝ) := by exact_mod_cast l0
  have u0R : (0:ℝ) ≤ (s.hi:ℝ) := by exact_mod_cast u0
  have l2R : (s.lo:ℝ) * s.lo ≤ max (q.lo:ℝ) 0 * gS := by exact_mod_cast l2
  have u2R : (q.hi:ℝ) * gS ≤ (s.hi:ℝ) * s.hi := by exact_mod_cast u2
  have e : Real.sqrt x * (gS:ℝ) = Real.sqrt (x * (gS:ℝ)^2) := by
    rw [Real.sqrt_mul' x (sq_nonneg _), Real.sqrt_sq g0.le]
  rw [encl_iff, e]
  constructor
  · by_cases x0 : 0 ≤ x
    · refine Real.le_sqrt_of_sq_le ?_
      have m : max (q.lo:ℝ) 0 ≤ x * gS := max_le hq.1 (mul_nonneg x0 g0.le)
      calc (s.lo:ℝ)^2 = (s.lo:ℝ) * s.lo := sq _
        _ ≤ max (q.lo:ℝ) 0 * gS := l2R
        _ ≤ x * gS * gS := mul_le_mul_of_nonneg_right m g0.le
        _ = x * (gS:ℝ)^2 := by ring
    · have neg : x * (gS:ℝ) < 0 := mul_neg_of_neg_of_pos (not_le.1 x0) g0
      have m : max (q.lo:ℝ) 0 = 0 := max_eq_right (hq.1.trans neg.le)
      rw [m, zero_mul] at l2R
      have z : (s.lo:ℝ) = 0 := mul_self_eq_zero.1 (le_antisymm l2R (mul_self_nonneg _))
      rw [z]
      exact Real.sqrt_nonneg _
  · rw [Real.sqrt_le_left u0R]
    calc x * (gS:ℝ)^2 = x * gS * gS := by ring
      _ ≤ (q.hi:ℝ) * gS := mul_le_mul_of_nonneg_right hq.2 g0.le
      _ ≤ (s.hi:ℝ) * s.hi := u2R
      _ = (s.hi:ℝ)^2 := (sq _).symm

lemma sqAll_spec : ∀ (ss qs : List Box), sqAll ss qs = true →
    ss.length = qs.length ∧ ∀ k, k < qs.length →
      sqOk (ss.getD k ⟨0, 0⟩) (qs.getD k ⟨0, 0⟩) = true
  | [], [], _ => ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | s :: ss, q :: qs, h => by
    simp only [sqAll, Bool.and_eq_true] at h
    have r := sqAll_spec ss qs h.2
    refine ⟨by simp [r.1], fun k hk => ?_⟩
    cases k with
    | zero => exact h.1
    | succ k => exact r.2 k (by simpa using hk)
  | [], _ :: _, h => by simp [sqAll] at h
  | _ :: _, [], h => by simp [sqAll] at h

lemma sqAll_sound {K : ℕ} {roots acc : List Box} {f : ℕ → ℝ} (h : VEncl K acc f)
    (ok : sqAll roots acc = true) : VEncl K roots (fun k => Real.sqrt (f k)) := by
  have r := sqAll_spec roots acc ok
  refine ⟨r.1.trans h.1, fun k hk => ?_⟩
  exact sqOk_sound (h.2 k hk) (r.2 k (h.1.symm ▸ hk))

/-! ## Small list facts -/

lemma eq_map_finRange {n : ℕ} (l : List Box) (h : l.length = n) :
    l = (List.finRange n).map fun i => l.getD i.val ⟨0, 0⟩ := by
  refine List.ext_getElem (by simp [h]) fun k h1 h2 => ?_
  rw [List.getElem_map, ← getD_lt l k ⟨0, 0⟩ h1]
  simp

lemma sumF_sound {ι : Type*} (a : ι → Box) (A : ι → ℝ) :
    ∀ (l : List ι), (∀ i ∈ l, Encl (a i) (A i)) → ∀ (acc : Box) (S : ℝ), Encl acc S →
      Encl (sumF (l.map a) acc) (S + (l.map A).sum)
  | [], _, acc, S, h => by simpa [sumF] using h
  | i :: l, ha, acc, S, h => by
    have r := sumF_sound a A l (fun j hj => ha j (List.mem_cons_of_mem _ hj)) (gadd acc (a i))
      (S + A i) (encl_add h (ha i List.mem_cons_self))
    simp only [List.map_cons, sumF, forceB_eq, List.sum_cons, ← add_assoc]
    exact r

/-! ## The modes -/

/-- The modes in the order used by the lists. -/
def lk : List (Fin F.n ⊕ Fin F.N) :=
  (List.finRange F.n).map Sum.inl ++ (List.finRange F.N).map Sum.inr

lemma sum_lk (f : Fin F.n ⊕ Fin F.N → ℝ) : ((lk F).map f).sum = ∑ k, f k := by
  unfold lk
  rw [List.map_append, List.sum_append, List.map_map, List.map_map, Fintype.sum_sum_type,
    Fin.sum_univ_def, Fin.sum_univ_def]
  rfl

structure ModeOk (m : ModeD) (k : Fin F.n ⊕ Fin F.N) : Prop where
  ag : Encl m.ag (AG F.even (freq F k))
  th : Encl m.th (CRALP.GammaEntries.th (freq F k))
  v : Encl m.v (nu F k)
  cwf : Encl m.cwf (nu F k ^ 2 + 1/4)
  pw : VEncl 33 m.pw (fun l => (nu F k ^ 2 / 1214 ^ 2) ^ l)

lemma powL_sound {s : Box} {S : ℝ} (hs : Encl s S) : ∀ (n : ℕ) (p : Box) (P : ℝ), Encl p P →
    VEncl n (powL s n p) (fun l => P * S ^ l)
  | 0, _, _, _ => ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | n+1, p, P, hp => by
    have r := powL_sound hs n (gmul p s) (P * S) (encl_mul hp hs)
    simp only [powL, forceB_eq]
    refine ⟨by simp [r.1], fun k hk => ?_⟩
    cases k with
    | zero => simpa using hp
    | succ k =>
      have h := r.2 k (by omega)
      rw [List.getD_cons_succ]
      show Encl _ (P * S ^ (k+1))
      have e : P * S ^ (k+1) = P * S * S ^ k := by ring
      rw [e]
      exact h

lemma modeD_sound (k : Fin F.n ⊕ Fin F.N) (f : Freq) (hv : Encl f.v (nu F k))
    (ha : Encl f.a (AI F.even (freq F k))) (ht : Encl f.t (CRALP.GammaEntries.th (freq F k))) :
    ModeOk F (modeD f) k := by
  have v2 : Encl (gmul f.v f.v) (nu F k ^ 2) := by
    rw [sq]
    exact encl_mul hv hv
  have q : Encl (ofQ 1 4) (1/4) := encl_q 1 4 (by norm_num) _ (by norm_num)
  have c : Encl (ofQ 1 (1214 * 1214)) (1 / 1214 ^ 2) :=
    encl_q _ _ (by norm_num) _ (by norm_num)
  have one : Encl (ofQ 1 1) 1 := encl_q 1 1 (by norm_num) _ (by norm_num)
  have st : Encl (gmul (gmul f.v f.v) (ofQ 1 (1214 * 1214))) (nu F k ^ 2 / 1214 ^ 2) := by
    rw [div_eq_mul_one_div]
    exact encl_mul v2 c
  refine ⟨?_, ht, hv, encl_add v2 q, ?_⟩
  · have d := encl_sub ha ht
    rw [AI_split, add_sub_cancel_right] at d
    exact d
  · exact venc_congr (powL_sound st 33 _ _ one) fun l _ => one_mul _

/-! ## The charges of a column -/

lemma prep_eq {α : Type} : ∀ (L : List (ModeD × Box × Box)) (k : List FItem → α),
    prep L k = k (L.map fun t => fitem t.1 t.2.1 t.2.2)
  | [], k => rfl
  | (m, x, y) :: L, k => by
    simp only [prep, forceB_eq]
    rw [prep_eq L]
    rfl

lemma encl_ir : Encl irB (1 / (1 - rr)) :=
  encl_q _ _ (by norm_num) _ (by unfold rr; norm_num)

lemma qcB_sound {ι : Type*} (wb : ι → Box) (pwb : ι → List Box) (W St : ι → ℝ) (l : List ι)
    (hw : ∀ k ∈ l, Encl (wb k) (W k)) (hp : ∀ k ∈ l, VEncl 33 (pwb k) (fun t => St k ^ t))
    {f : Box} {Fc : ℝ} (hf : Encl f Fc) :
    VEncl 33 (qcB f (l.map wb) (l.map pwb)) (fun t => Fc *
      (if t < 32 then |(l.map fun k => W k * St k ^ t).sum|
       else (l.map fun k => |W k| * St k ^ 32).sum * (1 / (1 - rr)))) := by
  have S := sumScaled_sound (m := 33) wb pwb W (fun k t => St k ^ t) l hw hp _ _ (venc_zeros 33)
  have z : (l.map wb).zip (l.map pwb) = l.map fun k => (wb k, pwb k) := List.zip_map'
  have a1 : (l.map wb).map absB = l.map fun k => absB (wb k) := by
    rw [List.map_map]
    rfl
  have a2 : (l.map pwb).map (fun p => p.getD 32 ⟨0, 0⟩)
      = l.map fun k => (pwb k).getD 32 ⟨0, 0⟩ := by
    rw [List.map_map]
    rfl
  have A := dotBB_sound (fun k => absB (wb k)) (fun k => (pwb k).getD 32 ⟨0, 0⟩)
    (fun k => |W k|) (fun k => St k ^ 32) l (fun k hk => encl_absB (hw k hk))
    (fun k hk => (hp k hk).2 32 (by norm_num)) ⟨0, 0⟩ 0 encl_zero
  rw [zero_add] at A
  unfold qcB
  rw [z, a1, a2]
  set M := sumScaled (l.map fun k => (wb k, pwb k)) (zeros 33) with hM
  have lenM : M.length = 33 := S.1
  have len1 : ((M.take 32).map fun b => gmul f (absB b)).length = 32 := by
    rw [List.length_map, List.length_take, lenM]
    rfl
  refine ⟨by rw [List.length_append, len1]; rfl, fun t ht => ?_⟩
  by_cases c : t < 32
  · have tM : t < M.length := by omega
    have e : (((M.take 32).map fun b => gmul f (absB b))
          ++ [gmul f (gmul (dotBB (l.map fun k => absB (wb k))
            (l.map fun k => (pwb k).getD 32 ⟨0, 0⟩) ⟨0, 0⟩) irB)]).getD t ⟨0, 0⟩
        = gmul f (absB (M.getD t ⟨0, 0⟩)) := by
      rw [List.getD_append _ _ _ _ (len1.symm ▸ c), getD_lt _ _ _ (len1.symm ▸ c),
        List.getElem_map, List.getElem_take, getD_lt M t ⟨0, 0⟩ tM]
    rw [e]
    try dsimp only
    rw [if_pos c]
    have h := S.2 t ht
    try dsimp only at h
    rw [zero_add] at h
    exact encl_mul hf (encl_absB h)
  · have t32 : t = 32 := by omega
    have e : (((M.take 32).map fun b => gmul f (absB b))
          ++ [gmul f (gmul (dotBB (l.map fun k => absB (wb k))
            (l.map fun k => (pwb k).getD 32 ⟨0, 0⟩) ⟨0, 0⟩) irB)]).getD t ⟨0, 0⟩
        = gmul f (gmul (dotBB (l.map fun k => absB (wb k))
            (l.map fun k => (pwb k).getD 32 ⟨0, 0⟩) ⟨0, 0⟩) irB) := by
      rw [List.getD_append_right _ _ _ _ (by omega), len1, t32]
      rfl
    rw [e]
    try dsimp only
    rw [if_neg c]
    exact encl_mul hf (encl_mul A encl_ir)

lemma encl_fac (i : Fin 3) : Encl (facB i.val) (2 / a * fac i) := by
  fin_cases i
  · exact encl_q 20 11 (by norm_num) _ (by unfold fac a; norm_num)
  · exact encl_q 16 11 (by norm_num) _ (by unfold fac a; norm_num)
  · exact encl_q 80 11 (by norm_num) _ (by unfold fac a; norm_num)

/-- The scaled charge of the real bound, in the form that `qcB` computes. -/
lemma qc_scaled (x y : Gen F → ℝ) (i : Fin 3) (t : Fin 33) :
    qc F x y ((i, t) : Ix 32) / (1214:ℝ) ^ (2 * t.val) = 2 / a * fac i *
      (if t.val < 32 then
        |((lk F).map fun k => wv F x y i k * (nu F k ^ 2 / 1214 ^ 2) ^ t.val).sum|
       else ((lk F).map fun k => |wv F x y i k| * (nu F k ^ 2 / 1214 ^ 2) ^ 32).sum
          * (1 / (1 - rr))) := by
  have T : (0:ℝ) < (1214:ℝ) ^ (2 * t.val) := by positivity
  have pw : ∀ (k : Fin F.n ⊕ Fin F.N) (m : ℕ),
      (nu F k ^ 2 / 1214 ^ 2) ^ m = (nu F k ^ 2) ^ m / (1214:ℝ) ^ (2 * m) := by
    intro k m
    rw [div_pow, ← pow_mul (1214:ℝ) 2 m]
  rw [sum_lk, sum_lk]
  unfold qc
  try dsimp only
  rw [mul_div_assoc]
  congr 1
  split_ifs with c
  · have e : ∑ k, wv F x y i k * (nu F k ^ 2 / 1214 ^ 2) ^ t.val
        = CRALP.FarSeries.mom F (wv F x y i) t.val / (1214:ℝ) ^ (2 * t.val) := by
      unfold CRALP.FarSeries.mom
      rw [sum_div]
      exact sum_congr rfl fun k _ => by rw [pw, mul_div_assoc]
    rw [e, abs_div, abs_of_pos T]
  · have t32 : t.val = 32 := by omega
    have e : ∑ k, |wv F x y i k| * (nu F k ^ 2 / 1214 ^ 2) ^ 32
        = CRALP.FarSeries.amom F (wv F x y i) 32 / (1214:ℝ) ^ (2 * 32) := by
      unfold CRALP.FarSeries.amom
      rw [sum_div]
      exact sum_congr rfl fun k _ => by rw [pw, mul_div_assoc]
    rw [e, t32]
    ring

variable (x y : Gen F → ℝ) (mu : ℝ)

/-- The vector of the three scaled charges. -/
def QEncl (q : List Box × List Box × List Box) (f : Fin 3 → ℕ → ℝ) : Prop :=
  VEncl 33 q.1 (f 0) ∧ VEncl 33 q.2.1 (f 1) ∧ VEncl 33 q.2.2 (f 2)

noncomputable def scq (i : Fin 3) (t : ℕ) : ℝ :=
  if h : t < 33 then qc F x y ((i, ⟨t, h⟩) : Ix 32) / (1214:ℝ) ^ (2 * t) else 0

theorem farCol_sound (md : Fin F.n ⊕ Fin F.N → ModeD) (xb yb : Fin F.n ⊕ Fin F.N → Box)
    (hm : ∀ k, ModeOk F (md k) k) (hx : ∀ k, Encl (xb k) (x (Sum.inl k)))
    (hy : ∀ k, Encl (yb k) (y (Sum.inl k))) {ypb mb : Box} (hyp : Encl ypb (y (Sum.inr ())))
    (hmu : Encl mb mu) :
    QEncl (farCol F.even ((lk F).map fun k => (md k, xb k, yb k)) ypb mb).1 (scq F x y)
      ∧ Encl (farCol F.even ((lk F).map fun k => (md k, xb k, yb k)) ypb mb).2
        (H0 F x y mu) := by
  set it : Fin F.n ⊕ Fin F.N → FItem := fun k => fitem (md k) (xb k) (yb k) with hit
  have items : ((lk F).map fun k => (md k, xb k, yb k)).map (fun t => fitem t.1 t.2.1 t.2.2)
      = (lk F).map it := by
    rw [List.map_map]
    rfl
  have lw : ∀ k, Encl (it k).lw (Lw F x y k) := fun k =>
    encl_add (encl_mul (hx k) (hm k).ag) (encl_mul (encl_add (hx k) (hy k)) (hm k).th)
  have w0 : ∀ k, Encl (it k).w0 (wv F x y 0 k) := fun k => by
    show Encl _ (cw F x y k)
    exact encl_mul (lw k) (hm k).cwf
  have w1 : ∀ k, Encl (it k).w1 (wv F x y 1 k) := fun k => by
    show Encl _ (dw F x k)
    exact encl_mul (hx k) (hm k).v
  have w2 : ∀ k, Encl (it k).w2 (wv F x y 2 k) := fun k => by
    show Encl _ (tw F x y k)
    exact encl_mul (encl_add (hx k) (hy k)) (hm k).v
  have pws : ((lk F).map it).map FItem.pw = (lk F).map fun k => (md k).pw := by
    rw [List.map_map]
    rfl
  have one : ∀ (i : Fin 3) (g : FItem → Box), (∀ k, Encl (g (it k)) (wv F x y i k)) →
      VEncl 33 (qcB (facB i.val) (((lk F).map it).map g) (((lk F).map it).map FItem.pw))
        (scq F x y i) := by
    intro i g hg
    have e : ((lk F).map it).map g = (lk F).map fun k => g (it k) := by
      rw [List.map_map]
      rfl
    rw [e, pws]
    have r := qcB_sound (fun k => g (it k)) (fun k => (md k).pw) (wv F x y i)
      (fun k => nu F k ^ 2 / 1214 ^ 2) (lk F) (fun k _ => hg k) (fun k _ => (hm k).pw)
      (encl_fac i)
    refine venc_congr r fun t ht => ?_
    try dsimp only
    unfold scq
    rw [dif_pos ht]
    exact (qc_scaled F x y i ⟨t, ht⟩).symm
  unfold farCol
  rw [prep_eq, items]
  refine ⟨⟨one 0 FItem.w0 w0, one 1 FItem.w1 w1, one 2 FItem.w2 w2⟩, ?_⟩
  have lws : ((lk F).map it).map FItem.lw = (lk F).map fun k => (it k).lw := by
    rw [List.map_map]
    rfl
  have S := sumF_sound (fun k => (it k).lw) (Lw F x y) (lk F) (fun k _ => lw k) ⟨0, 0⟩ 0
    encl_zero
  rw [zero_add, sum_lk] at S
  show Encl (h0B F.even (((lk F).map it).map FItem.lw) ypb mb) (H0 F x y mu)
  rw [lws]
  unfold h0B H0
  have c : Encl (ofQ 20 11) (2 / a) := encl_q 20 11 (by norm_num) _ (by unfold a; norm_num)
  have kb : Encl kbB (21/8 + dc) := encl_q _ _ (by norm_num) _ (by unfold dc; norm_num)
  have g : Encl (gdiv (scale 2 (b0B F.even)) rootAL) (2 * b0 F.even / Real.sqrt a) :=
    encl_divP (encl_two (encl_b0 F.even)) encl_rootA.1 encl_rootA.2
  have first := encl_neg (encl_mul c S)
  rw [← neg_mul] at first
  exact encl_add first (encl_mul (encl_sub (encl_mul hyp kb) hmu) g)

/-! ## The pole entry -/

lemma encl_pSumS {g : ℕ → Box} {f : ↥CRALP.PrimeNorm.S → ℝ}
    (h : ∀ i : ↥CRALP.PrimeNorm.S, Encl (g i) (f i)) : Encl (pSum g) (∑ i, f i) := by
  set t : ℕ → ℝ := fun n => if hn : n ∈ CRALP.PrimeNorm.S then f ⟨n, hn⟩ else 0 with ht
  have e : ∑ i, f i = ∑ n ∈ CRALP.PrimeNorm.S, t n := by
    rw [← sum_coe_sort CRALP.PrimeNorm.S t]
    refine sum_congr rfl fun i _ => ?_
    simp only [ht, dif_pos i.2]
  rw [e]
  refine encl_pSum fun n hn => ?_
  simp only [ht, dif_pos hn]
  exact h ⟨n, hn⟩

theorem qp_sound {xpb ypb h0b : Box} (hx : Encl xpb (x (Sum.inr ())))
    (hy : Encl ypb (y (Sum.inr ()))) (h0 : Encl h0b (H0 F x y mu)) :
    Encl (qpB F.even xpb ypb h0b)
      (CRALP.FarOsc.Qlead (J0 F) thS (Aco F x y mu) (Bco F x) (Cco F x y)) := by
  have rA := encl_rootA
  have tp : Encl (gadd xpb ypb) (Tp F x y) := encl_add hx hy
  have bb : Encl (bB F.even xpb) (Bco F x) :=
    encl_divP (encl_mul hx (encl_b0 F.even)) rA.1 rA.2
  have lj : Encl (logJB F.even) (Real.log (J0 F / (4 * a))) := by
    rw [J0_eq]
    exact encl_logJ F.even
  have tr : Encl (gdiv (scale 2 (gadd xpb ypb)) rootAL) (2 * Tp F x y / Real.sqrt a) :=
    encl_divP (encl_two tp) rA.1 rA.2
  have aa : Encl (aB F.even xpb ypb h0b) (Aco F x y mu) := by
    unfold aB Aco
    have t2 : Encl (gdiv (gmul (scale 2 xpb) (dcB F.even)) rootAL)
        (2 * xp F x * Dc F.even / Real.sqrt a) :=
      encl_divP (encl_mul (encl_two hx) (encl_dc F.even)) rA.1 rA.2
    exact encl_sub (encl_sub (encl_add h0 (encl_mul bb (encl_add encl_g0 lj))) t2)
      (encl_mul tr (encl_wbt F.even))
  have cc : ∀ n : ↥CRALP.PrimeNorm.S, Encl (cB F.even xpb ypb n) (Cco F x y n) := fun n =>
    encl_neg (encl_mul (encl_mul tr (encl_b0 F.even)) (primeData n n.2).2.1)
  have hJ : (0:ℤ) < jQ F.even := by cases F.even <;> decide
  have J : ((jQ F.even : ℤ):ℝ) = J0 F := by
    rw [J0_eq]
    cases F.even <;> norm_num [jQ]
  have i1 : Encl (ofQ 1 (2 * jQ F.even)) (1 / (2 * J0 F)) :=
    encl_q _ _ (by omega) _ (by rw [← J]; push_cast; ring)
  have i2 : Encl (ofQ 1 (jQ F.even * jQ F.even)) (1 / J0 F ^ 2) :=
    encl_q _ _ (mul_pos hJ hJ) _ (by rw [← J]; push_cast; ring)
  have ss := encl_add (encl_absB aa) (encl_absB bb)
  have t1 := encl_mul (encl_add (encl_add (encl_mul aa aa) (encl_two (encl_mul aa bb)))
    (encl_two (encl_mul bb bb))) i1
  have t2 := encl_mul (encl_mul ss ss) i2
  have t3 := encl_pSumS (g := fun n => gmul (gdiv (scale 2 (gmul (absB (cB F.even xpb ypb n))
      (gadd (absB (aB F.even xpb ypb h0b)) (absB (bB F.even xpb))))) (absB (sinB n)))
      (ofQ 1 (jQ F.even * jQ F.even)))
    (f := fun i => 2 * (|Cco F x y i| * (|Aco F x y mu| + |Bco F x|)) / |Real.sin (thS i)|
      * (1 / J0 F ^ 2))
    (fun i => encl_mul (encl_divP (encl_two (encl_mul (encl_absB (cc i)) ss)) (encl_sin1 i).1
      (encl_sin1 i).2) i2)
  have kk : ∀ i k : ↥CRALP.PrimeNorm.S,
      Encl (kernB F.even i k) (CRALP.FarOsc.kern (J0 F) thS i k) := by
    intro i k
    rw [J0_eq]
    exact encl_kern F.even i k
  have t4 := encl_pSumS (g := fun n => pSum fun m => gmul (gmul (absB (cB F.even xpb ypb n))
      (absB (cB F.even xpb ypb m))) (kernB F.even n m))
    (f := fun i => ∑ k, |Cco F x y i| * |Cco F x y k| * CRALP.FarOsc.kern (J0 F) thS i k)
    (fun i => encl_pSumS (fun k => encl_mul (encl_mul (encl_absB (cc i)) (encl_absB (cc k)))
      (kk i k)))
  have all := encl_add (encl_add (encl_add t1 t2) t3) t4
  have e : CRALP.FarOsc.Qlead (J0 F) thS (Aco F x y mu) (Bco F x) (Cco F x y)
      = (Aco F x y mu * Aco F x y mu + 2 * (Aco F x y mu * Bco F x)
            + 2 * (Bco F x * Bco F x)) * (1 / (2 * J0 F))
        + (|Aco F x y mu| + |Bco F x|) * (|Aco F x y mu| + |Bco F x|) * (1 / J0 F ^ 2)
        + (∑ i, 2 * (|Cco F x y i| * (|Aco F x y mu| + |Bco F x|)) / |Real.sin (thS i)|
            * (1 / J0 F ^ 2))
        + ∑ i, ∑ k, |Cco F x y i| * |Cco F x y k| * CRALP.FarOsc.kern (J0 F) thS i k := by
    unfold CRALP.FarOsc.Qlead
    congr 1
    congr 1
    · ring
    · refine sum_congr rfl fun i _ => ?_
      ring
  rw [e]
  exact all

theorem pn_sound {xpb ypb h0b root : Box} (hx : Encl xpb (x (Sum.inr ())))
    (hy : Encl ypb (y (Sum.inr ()))) (h0 : Encl h0b (H0 F x y mu))
    (ok : sqOk root (qpB F.even xpb ypb h0b) = true) :
    Encl (pnB' F.even xpb ypb h0b root) (CRALP.FarPole.Pn F x y mu) := by
  have r := sqOk_sound (qp_sound F x y mu hx hy h0) ok
  have tp : Encl (gadd xpb ypb) (Tp F x y) := encl_add hx hy
  have v1 : Encl (vB 1) (π / (2 * a)) := by
    have e : v 1 = π / (2 * a) := by
      unfold v
      rw [Nat.cast_one, mul_one]
    exact e ▸ encl_v 1
  have v10 : 0 < (vB 1).lo := by decide +kernel
  have n2 : Encl (nfAt (nfL 2) 0) (Nf 2) := by
    simpa using encl_nf 0 2 (by norm_num) (Or.inl rfl)
  have n3 : Encl (nfAt (nfL 3) 0) (Nf 3) := by
    simpa using encl_nf 0 3 (by norm_num) (Or.inr rfl)
  have p2 : Encl (gadd (gmul (absB xpb) (gam2B F.even))
      (gmul (absB (gadd xpb ypb)) (pr2B F.even))) (CRALP.FarPole.p2 F x y) :=
    encl_add (encl_mul (encl_absB hx) (encl_gam2 F.even))
      (encl_mul (encl_absB tp) (encl_pr2 F.even))
  have q4 : Encl (ofQ 1 4) (1/4) := encl_q 1 4 (by norm_num) _ (by norm_num)
  have h4 : Encl (gmul (absB h0b) (ofQ 1 4)) (|H0 F x y mu| / 4) := by
    rw [div_eq_mul_one_div]
    exact encl_mul (encl_absB h0) q4
  have p3 : Encl (gadd (gadd (gmul (absB xpb) (gam3B F.even))
      (gmul (absB (gadd xpb ypb)) (pr3B F.even))) (gmul (absB h0b) (ofQ 1 4)))
      (CRALP.FarPole.p3 F x y mu) :=
    encl_add (encl_add (encl_mul (encl_absB hx) (encl_gam3 F.even))
      (encl_mul (encl_absB tp) (encl_pr3 F.even))) h4
  unfold pnB' CRALP.FarPole.Pn
  exact encl_add (encl_add (encl_divP r v1 v10) (encl_mul p2 n2)) (encl_mul p3 n3)

/-! ## The coefficients of a basis column and of the trial -/

lemma xV_val (z : Fin F.n → ℝ) :
    xV F z = cvec F z (fun _ => 0) (∑ i, z i * pv F i) := by
  unfold xV
  congr 1
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [c_low, Bp_eq]
  unfold pv
  ring

lemma xf_cvec (d : Fin F.n → ℝ) : xf F d = cvec F d (fun _ => 0) (xfp F d) := by
  unfold xf xfp
  rw [Bp_eq]
  simp only [c_low]

lemma yq_cvec (q : Fin F.N → ℝ) :
    CRALP.FarSeries.yq F q = cvec F (fun i => kap F q * cl F i) q (-(kap F q)) := by
  unfold CRALP.FarSeries.yq
  simp only [c_low]

lemma neg_yq (q : Fin F.N → ℝ) :
    -(CRALP.FarSeries.yq F q)
      = cvec F (fun i => -(kap F q) * cl F i) (fun b => -(q b)) (kap F q) := by
  rw [yq_cvec]
  funext g
  rcases g with (i | j) | w
  · simp only [Pi.neg_apply, cvec, Sum.elim_inl, neg_mul]
  · simp only [Pi.neg_apply, cvec, Sum.elim_inl, Sum.elim_inr]
  · simp only [Pi.neg_apply, cvec, Sum.elim_inr, neg_neg]

/-! ## The two sums over the basis -/

lemma sqAcc_sound {ι : Type*} {K : ℕ} (q : ι → List Box) (Q : ι → ℕ → ℝ) :
    ∀ (l : List ι), (∀ c ∈ l, VEncl K (q c) (Q c)) → ∀ (acc : List Box) (f : ℕ → ℝ),
      VEncl K acc f → VEncl K (sqAcc (l.map q) acc) (fun t => f t + (l.map fun c => Q c t ^ 2).sum)
  | [], _, acc, f, h => by simpa [sqAcc] using h
  | c :: l, hq, acc, f, h => by
    have h' : VEncl K (List.zipWith (fun s b => gadd s (gmul b b)) acc (q c))
        (fun t => f t + Q c t ^ 2) :=
      venc_zip _ h (hq c List.mem_cons_self) fun _ _ _ _ a b => by
        rw [sq]
        exact encl_add a (encl_mul b b)
    have r := sqAcc_sound q Q l (fun j hj => hq j (List.mem_cons_of_mem _ hj)) _ _ h'
    simp only [List.map_cons, sqAcc, zipF_eq, List.sum_cons, ← add_assoc]
    exact r

lemma nf_len (k : ℕ) : (nfL k).length = 33 := by
  unfold nfL
  split <;> rfl

lemma sbarPart_sound {k : ℕ} (hk : k = 2 ∨ k = 3) {roots : List Box} {f : ℕ → ℝ}
    (h : VEncl 33 roots f) :
    Encl (sbarPart k roots)
      (∑ t : Fin 33, f t.val * (Nf (2 * t.val + k) * (1214:ℝ) ^ (2 * t.val))) := by
  have e1 := eq_map_finRange roots h.1
  have e2 := eq_map_finRange (nfL k) (nf_len k)
  unfold sbarPart
  rw [e1, e2]
  exact dot_fin (fun t : Fin 33 => roots.getD t.val ⟨0, 0⟩)
    (fun t : Fin 33 => (nfL k).getD t.val ⟨0, 0⟩) (fun t => f t.val)
    (fun t => Nf (2 * t.val + k) * (1214:ℝ) ^ (2 * t.val)) (fun t => h.2 _ t.isLt)
    (fun t => encl_nf t.val k t.isLt hk)

variable (Q : Matrix (Fin F.N) (Fin F.n) ℝ) (lam : Fin F.n → ℝ)
  (W : Matrix (Fin F.n) (Fin F.n) ℝ)

lemma sbar_one (qv : Fin F.n → List Box) (i : Fin 3) (k : ℕ) (hk : k = 2 ∨ k = 3)
    (pwk : ∀ t : Fin 33, pw ((i, t) : Ix 32) = 2 * t.val + k)
    (hq : ∀ c, VEncl 33 (qv c)
      (scq F (CRALP.FarMatrix.X F (CRALP.FarMatrix.col F W c)) (CRALP.FarMatrix.Y F Q (CRALP.FarMatrix.col F W c)) i))
    (roots : List Box)
    (ok : sqAll roots (sqAcc ((List.finRange F.n).map qv) (zeros 33)) = true) :
    Encl (sbarPart k roots)
      (∑ t : Fin 33, Real.sqrt (∑ c, qcol F Q W 32 c (i, t) ^ 2) * Nf (pw ((i, t) : Ix 32))) := by
  have A := sqAcc_sound (K := 33) qv
    (fun c => scq F (CRALP.FarMatrix.X F (CRALP.FarMatrix.col F W c)) (CRALP.FarMatrix.Y F Q (CRALP.FarMatrix.col F W c)) i)
    (List.finRange F.n) (fun c _ => hq c) _ _ (venc_zeros 33)
  have R := sqAll_sound A ok
  have P := sbarPart_sound hk R
  have e : ∑ t : Fin 33, Real.sqrt (0 + ((List.finRange F.n).map fun c =>
        scq F (CRALP.FarMatrix.X F (CRALP.FarMatrix.col F W c)) (CRALP.FarMatrix.Y F Q (CRALP.FarMatrix.col F W c)) i t.val
          ^ 2).sum) * (Nf (2 * t.val + k) * (1214:ℝ) ^ (2 * t.val))
      = ∑ t : Fin 33, Real.sqrt (∑ c, qcol F Q W 32 c (i, t) ^ 2) * Nf (pw ((i, t) : Ix 32)) := by
    refine sum_congr rfl fun t _ => ?_
    have T : (0:ℝ) < (1214:ℝ) ^ (2 * t.val) := by positivity
    have s : ∑ c, (scq F (CRALP.FarMatrix.X F (CRALP.FarMatrix.col F W c))
          (CRALP.FarMatrix.Y F Q (CRALP.FarMatrix.col F W c)) i t.val) ^ 2
        = (∑ c, qcol F Q W 32 c (i, t) ^ 2) / ((1214:ℝ) ^ (2 * t.val)) ^ 2 := by
      rw [sum_div]
      refine sum_congr rfl fun c _ => ?_
      unfold scq qcol
      rw [dif_pos t.isLt, div_pow]
    rw [zero_add, ← Fin.sum_univ_def, s, pwk,
      Real.sqrt_div (sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_sq T.le,
      div_mul_eq_mul_div, div_eq_iff T.ne']
    ring
  rw [e] at P
  exact P

theorem tau_sound (qv : Fin F.n → List Box × List Box × List Box) (pn : Fin F.n → Box)
    (hq : ∀ c, QEncl (qv c)
      (scq F (CRALP.FarMatrix.X F (CRALP.FarMatrix.col F W c)) (CRALP.FarMatrix.Y F Q (CRALP.FarMatrix.col F W c))))
    (hp : ∀ c, Encl (pn c) (CRALP.FarPole.Pn F (CRALP.FarMatrix.X F (CRALP.FarMatrix.col F W c))
      (CRALP.FarMatrix.Y F Q (CRALP.FarMatrix.col F W c)) (CRALP.FarMatrix.U F lam (CRALP.FarMatrix.col F W c))))
    (r0 r1 r2 : List Box) (rp : Box) {kb : Box} {κ : ℝ} (hk : Encl kb κ)
    (ok0 : sqAll r0 (sqAcc ((List.finRange F.n).map fun c => (qv c).1) (zeros 33)) = true)
    (ok1 : sqAll r1 (sqAcc ((List.finRange F.n).map fun c => (qv c).2.1) (zeros 33)) = true)
    (ok2 : sqAll r2 (sqAcc ((List.finRange F.n).map fun c => (qv c).2.2) (zeros 33)) = true)
    (okp : sqOk rp (sumF ((List.finRange F.n).map fun c => gmul (pn c) (pn c)) ⟨0, 0⟩)
      = true) :
    Encl (tauB kb (sbarPart 3 r0) (sbarPart 2 r1) (sbarPart 2 r2) rp)
      (tauT F Q lam W 32 κ) := by
  have s0 := sbar_one F Q W (fun c => (qv c).1) 0 3 (Or.inr rfl)
    (fun t => by unfold pw; simp) (fun c => (hq c).1) r0 ok0
  have s1 := sbar_one F Q W (fun c => (qv c).2.1) 1 2 (Or.inl rfl)
    (fun t => by unfold pw; simp) (fun c => (hq c).2.1) r1 ok1
  have s2 := sbar_one F Q W (fun c => (qv c).2.2) 2 2 (Or.inl rfl)
    (fun t => by unfold pw; simp) (fun c => (hq c).2.2) r2 ok2
  have P := sumF_sound (fun c => gmul (pn c) (pn c))
    (fun c => CRALP.FarPole.Pn F (CRALP.FarMatrix.X F (CRALP.FarMatrix.col F W c))
      (CRALP.FarMatrix.Y F Q (CRALP.FarMatrix.col F W c)) (CRALP.FarMatrix.U F lam (CRALP.FarMatrix.col F W c)) ^ 2) (List.finRange F.n)
    (fun c _ => by
      rw [sq]
      exact encl_mul (hp c) (hp c)) ⟨0, 0⟩ 0 encl_zero
  rw [zero_add, ← Fin.sum_univ_def] at P
  have pbar : Pbar F Q lam W = Real.sqrt (∑ c, CRALP.FarPole.Pn F
      (CRALP.FarMatrix.X F (CRALP.FarMatrix.col F W c)) (CRALP.FarMatrix.Y F Q (CRALP.FarMatrix.col F W c))
      (CRALP.FarMatrix.U F lam (CRALP.FarMatrix.col F W c)) ^ 2) := rfl
  have pb := sqOk_sound P okp
  rw [← pbar] at pb
  have sb : Sbar F Q W 32
      = (∑ t : Fin 33, Real.sqrt (∑ c, qcol F Q W 32 c (0, t) ^ 2) * Nf (pw ((0, t) : Ix 32)))
        + (∑ t : Fin 33, Real.sqrt (∑ c, qcol F Q W 32 c (1, t) ^ 2) * Nf (pw ((1, t) : Ix 32)))
        + (∑ t : Fin 33,
            Real.sqrt (∑ c, qcol F Q W 32 c (2, t) ^ 2) * Nf (pw ((2, t) : Ix 32))) := by
    unfold Sbar
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  have all := encl_add (encl_add (encl_add s0 s1) s2) pb
  rw [← sb] at all
  unfold tauB tauT
  rw [sq]
  exact encl_mul hk (encl_mul all all)

theorem tt_sound (q : Fin F.N → ℝ) (d : Fin F.n → ℝ) (m : ℝ)
    (qv : List Box × List Box × List Box)
    (hq : QEncl qv (scq F (xf F d) (CRALP.FarSeries.yq F q))) {pn : Box}
    (hp : Encl pn (CRALP.FarPole.Pn F (xf F d) (CRALP.FarSeries.yq F q) m)) :
    Encl (ttB qv.1 qv.2.1 qv.2.2 pn) (tT F 32 q d m) := by
  have one : ∀ (v : List Box) (i : Fin 3) (k : ℕ), (k = 2 ∨ k = 3) →
      (∀ t : Fin 33, pw ((i, t) : Ix 32) = 2 * t.val + k) →
      VEncl 33 v (scq F (xf F d) (CRALP.FarSeries.yq F q) i) →
      Encl (sbarPart k v)
        (∑ t : Fin 33, qc F (xf F d) (CRALP.FarSeries.yq F q) ((i, t) : Ix 32)
          * Nf (pw ((i, t) : Ix 32))) := by
    intro v i k hk pwk hv
    have P := sbarPart_sound hk hv
    have e : ∑ t : Fin 33, scq F (xf F d) (CRALP.FarSeries.yq F q) i t.val
          * (Nf (2 * t.val + k) * (1214:ℝ) ^ (2 * t.val))
        = ∑ t : Fin 33, qc F (xf F d) (CRALP.FarSeries.yq F q) ((i, t) : Ix 32)
          * Nf (pw ((i, t) : Ix 32)) := by
      refine sum_congr rfl fun t _ => ?_
      have T : (0:ℝ) < (1214:ℝ) ^ (2 * t.val) := by positivity
      unfold scq
      rw [dif_pos t.isLt, pwk, div_mul_eq_mul_div, div_eq_iff T.ne']
      ring
    rw [e] at P
    exact P
  have s0 := one qv.1 0 3 (Or.inr rfl) (fun t => by unfold pw; simp) hq.1
  have s1 := one qv.2.1 1 2 (Or.inl rfl) (fun t => by unfold pw; simp) hq.2.1
  have s2 := one qv.2.2 2 2 (Or.inl rfl) (fun t => by unfold pw; simp) hq.2.2
  have sn : seriesNorm F (xf F d) (CRALP.FarSeries.yq F q) 32
      = (∑ t : Fin 33, qc F (xf F d) (CRALP.FarSeries.yq F q) ((0, t) : Ix 32)
            * Nf (pw ((0, t) : Ix 32)))
        + (∑ t : Fin 33, qc F (xf F d) (CRALP.FarSeries.yq F q) ((1, t) : Ix 32)
            * Nf (pw ((1, t) : Ix 32)))
        + (∑ t : Fin 33, qc F (xf F d) (CRALP.FarSeries.yq F q) ((2, t) : Ix 32)
            * Nf (pw ((2, t) : Ix 32))) := by
    unfold seriesNorm
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  have all := encl_add (encl_add (encl_add s0 s1) s2) hp
  rw [← sn] at all
  unfold ttB tT
  rw [sq]
  exact encl_mul all all

end CRALP.Rows

#print axioms CRALP.Rows.sqOk_sound
#print axioms CRALP.Rows.modeD_sound
#print axioms CRALP.Rows.farCol_sound
#print axioms CRALP.Rows.qp_sound
#print axioms CRALP.Rows.pn_sound
#print axioms CRALP.Rows.xV_val
#print axioms CRALP.Rows.neg_yq
#print axioms CRALP.Rows.tau_sound
#print axioms CRALP.Rows.tt_sound
