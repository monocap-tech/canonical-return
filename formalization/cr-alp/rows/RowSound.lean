import RowIdentities
import RowCore
import BlockSound

/-! Soundness of the row computation: enclosed inputs give enclosed rows. -/

namespace CRALP.Rows

set_option autoImplicit false

open Finset Matrix CRALP.Pilot CRALP.Freq CRALP.Block CRALP.Assembly CRALP.Short
  CRALP.Assemble CRALP.GammaEntries CRALP.PoleGamma CRALP.Represent CRALP.Checks
  CRALP.Entries CRALP.FarSeries CRALP.GammaSine
open scoped Real BigOperators

/-! ## Vectors of boxes -/

/-- One box per column, each enclosing the value of that column. -/
def VEncl (K : ℕ) (v : List Box) (f : ℕ → ℝ) : Prop :=
  v.length = K ∧ ∀ k, k < K → Encl (v.getD k ⟨0, 0⟩) (f k)

lemma getD_lt {α : Type*} (l : List α) (k : ℕ) (d : α) (h : k < l.length) :
    l.getD k d = l[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

lemma venc_congr {K : ℕ} {v : List Box} {f g : ℕ → ℝ} (h : VEncl K v f)
    (e : ∀ k, k < K → f k = g k) : VEncl K v g :=
  ⟨h.1, fun k hk => e k hk ▸ h.2 k hk⟩

lemma venc_zip {K : ℕ} {u v : List Box} {f g h : ℕ → ℝ} (op : Box → Box → Box)
    (hu : VEncl K u f) (hv : VEncl K v g)
    (ho : ∀ k, k < K → ∀ a b : Box, Encl a (f k) → Encl b (g k) → Encl (op a b) (h k)) :
    VEncl K (List.zipWith op u v) h := by
  have l : (List.zipWith op u v).length = K := by
    rw [List.length_zipWith, hu.1, hv.1, min_self]
  refine ⟨l, fun k hk => ?_⟩
  have ku : k < u.length := hu.1.symm ▸ hk
  have kv : k < v.length := hv.1.symm ▸ hk
  have kz : k < (List.zipWith op u v).length := l.symm ▸ hk
  rw [getD_lt _ _ _ kz, List.getElem_zipWith, ← getD_lt u k ⟨0, 0⟩ ku, ← getD_lt v k ⟨0, 0⟩ kv]
  exact ho k hk _ _ (hu.2 k hk) (hv.2 k hk)

lemma venc_add {K : ℕ} {u v : List Box} {f g : ℕ → ℝ} (hu : VEncl K u f) (hv : VEncl K v g) :
    VEncl K (vadd u v) (fun k => f k + g k) :=
  venc_zip gadd hu hv fun _ _ _ _ a b => encl_add a b

lemma venc_smul {K : ℕ} {v : List Box} {f : ℕ → ℝ} {x : Box} {X : ℝ} (hx : Encl x X)
    (hv : VEncl K v f) : VEncl K (vsmul x v) (fun k => X * f k) := by
  have l : (vsmul x v).length = K := by rw [vsmul, List.length_map, hv.1]
  refine ⟨l, fun k hk => ?_⟩
  have kv : k < v.length := hv.1.symm ▸ hk
  have kz : k < (vsmul x v).length := l.symm ▸ hk
  have e : (vsmul x v).getD k ⟨0, 0⟩ = gmul x (v.getD k ⟨0, 0⟩) := by
    rw [getD_lt _ _ _ kz, getD_lt v k ⟨0, 0⟩ kv]
    exact List.getElem_map _
  rw [e]
  exact encl_mul hx (hv.2 k hk)

lemma venc_rowBox {K : ℕ} {m kp : List Box} {f g : ℕ → ℝ} {h : Box} {H : ℝ}
    (hm : VEncl K m f) (hk : VEncl K kp g) (hh : Encl h H) :
    VEncl K (rowBox m kp h) (fun k => f k + g k * H) :=
  venc_zip _ hm hk fun _ _ _ _ a b => encl_add a (encl_mul b hh)

/-! ## Accumulation on the fine grid -/

/-- A box on the grid 10^-160. -/
def Fine (b : Box) (x : ℝ) : Prop :=
  (b.lo:ℝ) ≤ x * gS * gS ∧ x * gS * gS ≤ (b.hi:ℝ)

lemma round2_sound {b : Box} {x : ℝ} (h : Fine b x) : Encl (round2 b) x := by
  rw [encl_iff]
  have g0 : (0:ℝ) < (gS:ℝ) := by exact_mod_cast CRALP.Pilot.gS_pos
  have a1 : (fl b.lo gS : ℝ) * gS ≤ b.lo := by
    exact_mod_cast CRALP.Pilot.flLe b.lo CRALP.Pilot.gS_pos
  have a2 : (b.hi : ℝ) ≤ (ce b.hi gS : ℝ) * gS := by
    exact_mod_cast CRALP.Pilot.leCe b.hi CRALP.Pilot.gS_pos
  unfold round2
  exact ⟨le_of_mul_le_mul_right (a1.trans h.1) g0, le_of_mul_le_mul_right (h.2.trans a2) g0⟩

lemma step_sound {x a : Box} {X A : ℝ} (hx : Encl x X) (ha : Fine a A) (q : ℤ) :
    Fine (stepB x q a) (A + X * ((q:ℝ) / gS)) := by
  have g0 : (0:ℝ) < (gS:ℝ) := by exact_mod_cast CRALP.Pilot.gS_pos
  have e : (A + X * ((q:ℝ) / gS)) * gS * gS = A * gS * gS + X * gS * q := by
    have h : (q:ℝ) / gS * gS = q := div_mul_cancel₀ _ g0.ne'
    calc (A + X * ((q:ℝ) / gS)) * gS * gS
        = A * gS * gS + X * gS * ((q:ℝ) / gS * gS) := by ring
      _ = A * gS * gS + X * gS * q := by rw [h]
  rw [encl_iff] at hx
  unfold Fine stepB at *
  rw [e]
  split_ifs with hq
  · have qR : (0:ℝ) ≤ q := by exact_mod_cast hq
    have m1 := mul_le_mul_of_nonneg_right hx.1 qR
    have m2 := mul_le_mul_of_nonneg_right hx.2 qR
    push_cast
    exact ⟨add_le_add ha.1 m1, add_le_add ha.2 m2⟩
  · have qR : (q:ℝ) ≤ 0 := by
      have : q ≤ 0 := by omega
      exact_mod_cast this
    have m1 := mul_le_mul_of_nonpos_right hx.1 qR
    have m2 := mul_le_mul_of_nonpos_right hx.2 qR
    push_cast
    exact ⟨add_le_add ha.1 m2, add_le_add ha.2 m1⟩

def VFine (K : ℕ) (v : List Box) (f : ℕ → ℝ) : Prop :=
  v.length = K ∧ ∀ k, k < K → Fine (v.getD k ⟨0, 0⟩) (f k)

lemma axpyB_spec {α : Type} (x : Box) (X : ℝ) (hx : Encl x X) :
    ∀ (qs : List ℤ) (acc : List Box) (f : ℕ → ℝ) (k : List Box → α), qs.length = acc.length →
      (∀ n, n < acc.length → Fine (acc.getD n ⟨0, 0⟩) (f n)) →
      ∃ out : List Box, axpyB x qs acc k = k out ∧ out.length = acc.length
        ∧ ∀ n, n < acc.length →
          Fine (out.getD n ⟨0, 0⟩) (f n + X * ((qs.getD n 0 : ℝ) / gS))
  | [], [], _, k, _, _ => ⟨[], rfl, rfl, fun n hn => by simp at hn⟩
  | q :: qs, a :: acc, f, k, h, hf => by
    have h' : qs.length = acc.length := by simpa using h
    have hf' : ∀ n, n < acc.length → Fine (acc.getD n ⟨0, 0⟩) (f (n+1)) := fun n hn => by
      have := hf (n+1) (by simpa using hn)
      simpa using this
    obtain ⟨out, eq, len, val⟩ := axpyB_spec x X hx qs acc (fun n => f (n+1))
      (fun r => k (stepB x q a :: r)) h' hf'
    refine ⟨stepB x q a :: out, ?_, by simp [len], fun n hn => ?_⟩
    · simp only [axpyB, forceB_eq]
      exact eq
    · cases n with
      | zero =>
        have h0 : Fine a (f 0) := by simpa using hf 0 (by simp)
        simpa using step_sound hx h0 q
      | succ n => simpa using val n (by simpa using hn)
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h

variable {N : ℕ}

/-- Column `k` of the integer data, as reals. -/
noncomputable def yv (Y : Fin N → List ℤ) (k : ℕ) : Fin N → ℝ :=
  fun b => ((Y b).getD k 0 : ℝ) / gS

lemma accum_spec (K : ℕ) (Y : Fin N → List ℤ) (hY : ∀ b, (Y b).length = K) (x : Fin N → Box)
    (X : Fin N → ℝ) : ∀ (is : List (Fin N)), (∀ b ∈ is, Encl (x b) (X b)) →
    ∀ (acc : List Box) (f : ℕ → ℝ), VFine K acc f →
      VFine K (accum (is.map fun b => (x b, Y b)) acc)
        (fun k => f k + (is.map fun b => X b * yv Y k b).sum)
  | [], _, acc, f, h => by simpa [accum] using h
  | b :: is, hx, acc, f, h => by
    have hl : (Y b).length = acc.length := by rw [hY, h.1]
    obtain ⟨out, eq, len, val⟩ := axpyB_spec (x b) (X b) (hx b List.mem_cons_self) (Y b) acc f
      (fun a => accum (is.map fun b => (x b, Y b)) a) hl (fun n hn => h.2 n (h.1 ▸ hn))
    have h' : VFine K out (fun k => f k + X b * yv Y k b) :=
      ⟨len.trans h.1, fun k hk => val k (h.1.symm ▸ hk)⟩
    have r := accum_spec K Y hY x X is (fun c hc => hx c (List.mem_cons_of_mem _ hc)) out _ h'
    have e : accum ((b :: is).map fun b => (x b, Y b)) acc
        = accum (is.map fun b => (x b, Y b)) out := by
      simp only [List.map_cons, accum]
      exact eq
    rw [e]
    refine ⟨r.1, fun k hk => ?_⟩
    have := r.2 k hk
    simpa only [List.map_cons, List.sum_cons, add_assoc] using this

lemma colSum_sound (K : ℕ) (Y : Fin N → List ℤ) (hY : ∀ b, (Y b).length = K) (x : Fin N → Box)
    (X : Fin N → ℝ) (is : List (Fin N)) (hx : ∀ b ∈ is, Encl (x b) (X b)) :
    VEncl K (colSum K (is.map fun b => (x b, Y b)))
      (fun k => (is.map fun b => X b * yv Y k b).sum) := by
  have z : VFine K (zeros K) (fun _ => 0) := by
    refine ⟨List.length_replicate, fun k hk => ?_⟩
    have e : (zeros K).getD k ⟨0, 0⟩ = ⟨0, 0⟩ := by
      rw [getD_lt _ _ _ (by simpa [zeros] using hk)]
      simp [zeros]
    rw [e]
    simp [Fine]
  have r := accum_spec K Y hY x X is hx (zeros K) _ z
  have l : (colSum K (is.map fun b => (x b, Y b))).length = K := by
    rw [colSum, List.length_map, r.1]
  refine ⟨l, fun k hk => ?_⟩
  have ka : k < (accum (is.map fun b => (x b, Y b)) (zeros K)).length := r.1.symm ▸ hk
  have e : (colSum K (is.map fun b => (x b, Y b))).getD k ⟨0, 0⟩
      = round2 ((accum (is.map fun b => (x b, Y b)) (zeros K)).getD k ⟨0, 0⟩) := by
    rw [getD_lt _ _ _ (l.symm ▸ hk), getD_lt _ _ _ ka]
    exact List.getElem_map _
  rw [e]
  refine round2_sound ?_
  have := r.2 k hk
  simpa only [zero_add] using this

/-! ## Dot products of boxes -/

lemma dotBB_sound {ι : Type*} (a b : ι → Box) (A B : ι → ℝ) :
    ∀ (l : List ι), (∀ i ∈ l, Encl (a i) (A i)) → (∀ i ∈ l, Encl (b i) (B i)) →
    ∀ (acc : Box) (S : ℝ), Encl acc S →
      Encl (dotBB (l.map a) (l.map b) acc) (S + (l.map fun i => A i * B i).sum)
  | [], _, _, acc, S, h => by simpa [dotBB] using h
  | i :: l, ha, hb, acc, S, h => by
    have r := dotBB_sound a b A B l (fun j hj => ha j (List.mem_cons_of_mem _ hj))
      (fun j hj => hb j (List.mem_cons_of_mem _ hj)) (gadd acc (gmul (a i) (b i)))
      (S + A i * B i)
      (encl_add h (encl_mul (ha i List.mem_cons_self) (hb i List.mem_cons_self)))
    simp only [List.map_cons, dotBB, forceB_eq, List.sum_cons]
    rw [← add_assoc]
    exact r

lemma dot_fin {n : ℕ} (a b : Fin n → Box) (A B : Fin n → ℝ) (ha : ∀ i, Encl (a i) (A i))
    (hb : ∀ i, Encl (b i) (B i)) :
    Encl (dotBB ((List.finRange n).map a) ((List.finRange n).map b) ⟨0, 0⟩)
      (∑ i, A i * B i) := by
  have r := dotBB_sound a b A B (List.finRange n) (fun i _ => ha i) (fun i _ => hb i)
    ⟨0, 0⟩ 0 encl_zero
  rw [zero_add, ← Fin.sum_univ_def] at r
  exact r

/-! ## The contraction part -/

lemma fsum (f : Fin N → ℝ) (is dl : List (Fin N)) (h : (is ++ dl).Perm (List.finRange N)) :
    ∑ b, f b = (is.map f).sum + (dl.map f).sum := by
  rw [Fin.sum_univ_def, ← List.sum_append, ← List.map_append]
  exact ((h.map f).sum_eq).symm

lemma list_sum_fin {ι β : Type*} (u : ℕ → ℝ) (v : ι → ℕ) (p : ι → β) (g : β → ℝ) :
    ∀ l : List ι, ∑ k : Fin (l.map p).length, u ((l.map v).getD k 0) * g ((l.map p)[k])
      = (l.map fun i => u (v i) * g (p i)).sum
  | [] => rfl
  | i :: l => by
    have ih := list_sum_fin u v p g l
    rw [List.map_cons (f := fun i => u (v i) * g (p i)), List.sum_cons, ← ih]
    exact Fin.sum_univ_succ (n := (l.map p).length) _

lemma contract_len (K : ℕ) (w : ℤ) (g : Freq) : ∀ (L : List (Freq × List ℤ)),
    (∀ p ∈ L, p.2.length = K) → ∀ (rs cs : List ℤ) (ok : Bool), rs.length = K → cs.length = K →
    ∀ (oR oC : List ℤ) (o : Bool), contract w g L rs cs ok = (oR, oC, o) →
      oR.length = K ∧ oC.length = K
  | [], _, rs, cs, ok, hr, hc, oR, oC, o, h => by
    simp only [contract, Prod.mk.injEq] at h
    exact ⟨h.1 ▸ hr, h.2.1 ▸ hc⟩
  | (f, q) :: L, hL, rs, cs, ok, hr, hc, oR, oC, o, h => by
    rcases hent : entry w f g with ⟨r, c, o'⟩
    simp only [contract, hent, force_eq] at h
    have ql : q.length = K := hL _ List.mem_cons_self
    obtain ⟨rs', e1, l1, _⟩ := axpy_spec r q rs
      (fun rs' => axpy c q cs fun cs' => contract w g L rs' cs' (ok && o')) (by omega)
    rw [e1] at h
    obtain ⟨cs', e2, l2, _⟩ := axpy_spec c q cs
      (fun cs' => contract w g L rs' cs' (ok && o')) (by omega)
    rw [e2] at h
    exact contract_len K w g L (fun p hp => hL p (List.mem_cons_of_mem _ hp)) rs' cs' _
      (by omega) (by omega) oR oC o h

lemma mkc_sound {K : ℕ} {w : ℤ} (w0 : 0 ≤ w) {A v : List ℤ} (hA : A.length = K)
    (hv : v.length = K) {S : ℕ → ℝ} {T : ℕ → ℝ}
    (hT : ∀ k, k < K → T k ≤ (A.getD k 0 : ℝ))
    (hS : ∀ k, k < K → |S k * gS * gS - (v.getD k 0 : ℝ)| ≤ (w:ℝ) * T k) :
    VEncl K (mkc w A v) S := by
  have l : (mkc w A v).length = K := by rw [mkc, List.length_zipWith, hA, hv, min_self]
  refine ⟨l, fun k hk => ?_⟩
  have kA : k < A.length := hA.symm ▸ hk
  have kv : k < v.length := hv.symm ▸ hk
  have e : (mkc w A v).getD k ⟨0, 0⟩
      = round2 ⟨v.getD k 0 - w * A.getD k 0, v.getD k 0 + w * A.getD k 0⟩ := by
    rw [getD_lt _ _ _ (l.symm ▸ hk), getD_lt A k 0 kA, getD_lt v k 0 kv]
    exact List.getElem_zipWith
  rw [e]
  refine round2_sound ?_
  have wR : (0:ℝ) ≤ (w:ℝ) := by exact_mod_cast w0
  have b := abs_le.1 ((hS k hk).trans (mul_le_mul_of_nonneg_left (hT k hk) wR))
  unfold Fine
  push_cast
  constructor <;> linarith [b.1, b.2]

/-! ## The bank part of a mode row -/

variable (F : Frame)

/-- The integer data and the boxes of the bank modes, for the off-diagonal list `is`. -/
structure BankIn (K : ℕ) (j : ℕ) (Y : Fin F.N → List ℤ) (fb : Fin F.N → Freq)
    (is : List (Fin F.N)) : Prop where
  len : ∀ b, (Y b).length = K
  box : ∀ b ∈ is, Boxes F.even (F.bank b) (fb b)
  ne : ∀ b ∈ is, F.bank b ≠ j

/-- `A` bounds the absolute column sums over `is`. -/
def AbsB (K : ℕ) (Y : Fin F.N → List ℤ) (is : List (Fin F.N)) (A : List ℤ) : Prop :=
  A.length = K ∧ ∀ k, k < K → (is.map fun b => |((Y b).getD k 0 : ℝ)|).sum ≤ (A.getD k 0 : ℝ)

lemma contr_sound {K j : ℕ} {Y : Fin F.N → List ℤ} {fb : Fin F.N → Freq} {is : List (Fin F.N)}
    (h : BankIn F K j Y fb is) {w : ℤ} (w0 : 0 ≤ w) {g : Freq} (hg : Boxes F.even j g)
    {A : List ℤ} (hA : AbsB F K Y is A) {rs cs : List ℤ}
    (hc : contract w g (is.map fun b => (fb b, Y b)) (List.replicate K 0) (List.replicate K 0)
      true = (rs, cs, true)) :
    VEncl K (mkc w A rs) (fun k => (is.map fun b => rx F.even (F.bank b) j * yv Y k b).sum)
      ∧ VEncl K (mkc w A cs)
        (fun k => (is.map fun b => cx F.even (F.bank b) j * yv Y k b).sum) := by
  have zl : (List.replicate K (0:ℤ)).length = K := List.length_replicate
  have gen : ∀ l : List (Fin F.N), (∀ b ∈ l, b ∈ is) →
      List.Forall₂ (Block.Gen F.even j K) (l.map fun b => (fb b, Y b)) (l.map F.bank) := by
    intro l
    induction l with
    | nil => intro _; exact List.Forall₂.nil
    | cons b l ih =>
      intro hl
      refine List.Forall₂.cons ?_ (ih fun c hc => hl c (List.mem_cons_of_mem _ hc))
      have hb := hl b List.mem_cons_self
      exact ⟨h.ne b hb, h.box b hb, h.len b⟩
  have len := contract_len K w g (is.map fun b => (fb b, Y b)) (fun p hp => by
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hp
    exact h.len b) _ _ _ zl zl rs cs true hc
  have s := (contract_sound F.even j K w g hg _ _ (gen is fun _ hb => hb) _ _ true zl zl
    rs cs hc).2
  have z : ∀ k, (List.replicate K (0:ℤ)).getD k 0 = 0 := by
    intro k
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl
  have g0 : (0:ℝ) < (gS:ℝ) := by exact_mod_cast CRALP.Pilot.gS_pos
  have cnv : ∀ (u : ℕ → ℝ) (k : ℕ),
      (is.map fun b => u (F.bank b) * yv Y k b).sum * gS * gS
        = (∑ t : Fin (is.map fun b => (fb b, Y b)).length,
            u ((is.map F.bank).getD t 0) * (((is.map fun b => (fb b, Y b))[t]).2.getD k 0 : ℝ))
          * gS := by
    intro u k
    rw [list_sum_fin u F.bank (fun b => (fb b, Y b)) (fun p => (p.2.getD k 0 : ℝ)) is]
    congr 1
    rw [← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun b _ => ?_)
    unfold yv
    field_simp
  have absS : ∀ k, ∑ t : Fin (is.map fun b => (fb b, Y b)).length,
        |(((is.map fun b => (fb b, Y b))[t]).2.getD k 0 : ℝ)|
      = (is.map fun b => |((Y b).getD k 0 : ℝ)|).sum := by
    intro k
    have := list_sum_fin (fun _ => 1) F.bank (fun b => (fb b, Y b))
      (fun p => |(p.2.getD k 0 : ℝ)|) is
    simpa only [one_mul] using this
  constructor
  · refine mkc_sound w0 hA.1 len.1 (T := fun k => (is.map fun b => |((Y b).getD k 0 : ℝ)|).sum)
      (fun k hk => hA.2 k hk) fun k _ => ?_
    have t := (s k).1
    rw [z k, Int.cast_zero, sub_zero, absS k] at t
    try dsimp only
    rw [cnv (fun i => rx F.even i j) k]
    exact t
  · refine mkc_sound w0 hA.1 len.2 (T := fun k => (is.map fun b => |((Y b).getD k 0 : ℝ)|).sum)
      (fun k hk => hA.2 k hk) fun k _ => ?_
    have t := (s k).2
    rw [z k, Int.cast_zero, sub_zero, absS k] at t
    try dsimp only
    rw [cnv (fun i => cx F.even i j) k]
    exact t

/-! ## Pole coefficients and low entries -/

lemma cm_sound (e : Bool) (j : ℕ) {w : Box} (hv : Encl w (v j)) (ok : cmOk w = true) :
    Encl (cmBox e w) (cm e j) := by
  unfold cmOk at ok
  have d0 : 0 < (cmDen w).lo := of_decide_eq_true ok
  have quarter : Encl (ofQ 1 4) (1/4) := encl_q 1 4 (by norm_num) _ (by norm_num)
  have encd : Encl (cmDen w) (Real.sqrt a * (v j * v j + 1/4)) :=
    encl_mul encl_rootA.1 (encl_add (encl_mul hv hv) quarter)
  have h := encl_divP (encl_two (encl_mul hv (encl_b0 e))) encd d0
  have em : cm e j = 2 * (v j * b0 e) / (Real.sqrt a * (v j * v j + 1/4)) := by
    unfold cm b0
    rw [sq]
    ring
  rw [em]
  exact h

lemma sg2_sound (e : Bool) {x : Box} {X : ℝ} (h : Encl x X) : Encl (sg2 e x) (2 * sg e * X) := by
  unfold sg2
  cases e
  · have r := encl_neg (encl_two h)
    simpa [sg] using r
  · simpa [sg] using encl_two h

/-- The two boxes returned for a low mode `i` against frequency `j`. -/
lemma lowOne_sound (e : Bool) (i j : ℕ) {w : ℤ} {g f : Freq} (hg : Boxes e j g)
    (hf : Boxes e i f) {diag : Bool} (hd : diag = true ↔ i = j) {bd cd : Box}
    (hbd : Encl bd (bE e (some j) (some j))) (hcd : Encl cd (cE e (some j) (some j)))
    {r c : Box} (h : lowOne w g f diag bd cd = (r, c, true)) :
    Encl c (cE e (some i) (some j))
      ∧ (i = j → Encl r (bE e (some i) (some j)))
      ∧ (i ≠ j → Encl r (rx e i j)) := by
  unfold lowOne at h
  cases diag with
  | true =>
    have ij : i = j := hd.1 rfl
    rw [if_pos rfl, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, _⟩ := h
    subst ij
    exact ⟨hcd, fun _ => hbd, fun ne => absurd rfl ne⟩
  | false =>
    have ij : i ≠ j := fun e' => Bool.false_ne_true (hd.2 e')
    rcases hent : entry w f g with ⟨rr, cc', o⟩
    rw [if_neg Bool.false_ne_true] at h
    simp only [hent, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, ho⟩ := h
    rw [ho] at hent
    obtain ⟨br, bc, bre, bce, wr, wc, er, ec⟩ := ordered_entry e i j ij w f g hf hg rr cc' hent
    have wid : ∀ (b : Box) (lo : ℤ) (x : ℝ), b.lo = lo → b.hi - b.lo ≤ w → Encl b x →
        Encl ⟨lo, lo + w⟩ x := by
      intro b lo x h1 h2 h3
      rw [encl_iff] at h3 ⊢
      have h4 : b.hi ≤ lo + w := by omega
      have h5 : (b.hi:ℝ) ≤ ((lo + w : ℤ) : ℝ) := by exact_mod_cast h4
      exact ⟨h1 ▸ h3.1, h3.2.trans h5⟩
    exact ⟨wid bc _ _ bce wc ec, fun e' => absurd e' ij, fun _ => wid br _ _ bre wr er⟩

/-! ## The rows -/

variable {K : ℕ} (Y : Fin F.N → List ℤ)

/-- The correction multiplier vector encloses `kap`. -/
def KapIn (kp : List Box) : Prop := VEncl K kp (fun k => kap F (yv Y k))

lemma kap_sound (hY : ∀ b, (Y b).length = K) (x : Fin F.N → Box)
    (hx : ∀ b, Encl (x b) (cb F b / (Bm F.even - ∑ i, cl F i ^ 2))) :
    KapIn F (K := K) Y (colSum K ((List.finRange F.N).map fun b => (x b, Y b))) := by
  refine venc_congr (colSum_sound K Y hY x _ (List.finRange F.N) fun b _ => hx b) fun k _ => ?_
  try dsimp only
  rw [kap_val, Fin.sum_univ_def]
  exact congrArg List.sum (List.map_congr_left fun b _ => mul_comm _ _)

lemma cl_dot (mc xl : Fin F.n → Box) (X : Fin F.n → ℝ) (hmc : ∀ i, Encl (mc i) (cl F i))
    (hx : ∀ i, Encl (xl i) (X i)) :
    Encl (dotBB ((List.finRange F.n).map mc) ((List.finRange F.n).map xl) ⟨0, 0⟩)
      (∑ i, cl F i * X i) :=
  dot_fin mc xl _ X hmc hx

/-- Correction row of the mode frequency `j`. `is` lists the bank modes other than `j` and `dl`
the bank mode equal to `j`, if there is one. -/
theorem cmRow_sound {j : ℕ} {fb : Fin F.N → Freq} {is dl : List (Fin F.N)}
    (perm : (is ++ dl).Perm (List.finRange F.N)) (h : BankIn F K j Y fb is)
    (hdl : ∀ b ∈ dl, F.bank b = j) {w : ℤ} (w0 : 0 ≤ w) {g : Freq} (hg : Boxes F.even j g)
    {A : List ℤ} (hA : AbsB F K Y is A) {rs cs : List ℤ}
    (hc : contract w g (is.map fun b => (fb b, Y b)) (List.replicate K 0) (List.replicate K 0)
      true = (rs, cs, true))
    {cd : Box} (hcd : Encl cd (cE F.even (some j) (some j))) {kp : List Box}
    (hk : KapIn F (K := K) Y kp) (mc cL : Fin F.n → Box) (hmc : ∀ i, Encl (mc i) (cl F i))
    (hcL : ∀ i, Encl (cL i) (cE F.even (some (F.idx i)) (some j))) {cpj : Box}
    (hcp : Encl cpj (cE F.even none (some j))) :
    VEncl K (cmRow w A cs (dl.map fun b => (cd, Y b)) kp ((List.finRange F.n).map mc)
        ((List.finRange F.n).map cL) cpj)
      (fun k => rowv F (cE F.even) (yv Y k) (some j)) := by
  have main := (contr_sound F h w0 hg hA hc).2
  have diag := colSum_sound K Y h.len (fun _ => cd) (fun b => cE F.even (some (F.bank b)) (some j))
    dl (fun b hb => by rw [hdl b hb]; exact hcd)
  have AK : A.length = K := hA.1
  have hh := encl_sub (cl_dot F mc cL _ hmc hcL) hcp
  unfold cmRow
  rw [AK]
  refine venc_congr (venc_rowBox (venc_add main diag) hk hh) fun k _ => ?_
  try dsimp only
  unfold rowv
  rw [fsum (fun b => yv Y k b * cE F.even (some (F.bank b)) (some j)) is dl perm]
  have c1 : (is.map fun b => cx F.even (F.bank b) j * yv Y k b)
      = is.map fun b => yv Y k b * cE F.even (some (F.bank b)) (some j) :=
    List.map_congr_left fun b _ => by
      unfold cx
      exact mul_comm _ _
  have c2 : (dl.map fun b => cE F.even (some (F.bank b)) (some j) * yv Y k b)
      = dl.map fun b => yv Y k b * cE F.even (some (F.bank b)) (some j) :=
    List.map_congr_left fun b _ => mul_comm _ _
  rw [c1, c2]

/-- Response row of the low mode `m`. -/
theorem bmRow_sound (m : Fin F.n) {fb : Fin F.N → Freq}
    (h : BankIn F K (F.idx m) Y fb (List.finRange F.N)) {w : ℤ} (w0 : 0 ≤ w) {g : Freq}
    (hg : Boxes F.even (F.idx m) g) {A : List ℤ} (hA : AbsB F K Y (List.finRange F.N) A)
    {rs cs : List ℤ}
    (hc : contract w g ((List.finRange F.N).map fun b => (fb b, Y b)) (List.replicate K 0)
      (List.replicate K 0) true = (rs, cs, true))
    {kp cmY : List Box} (hk : KapIn F (K := K) Y kp)
    (hcm : VEncl K cmY (fun k => ∑ b, cb F b * yv Y k b)) {tsm : Box}
    (ht : Encl tsm (2 * sg F.even * cl F m)) (mc bL : Fin F.n → Box)
    (hmc : ∀ i, Encl (mc i) (cl F i))
    (hbL : ∀ i, Encl (bL i) (bE F.even (some (F.idx i)) (some (F.idx m)))) {bpm : Box}
    (hbp : Encl bpm (bE F.even none (some (F.idx m)))) :
    VEncl K (bmRow w A rs kp cmY tsm ((List.finRange F.n).map mc) ((List.finRange F.n).map bL)
        bpm)
      (fun k => rowv F (bE F.even) (yv Y k) (some (F.idx m))) := by
  have main := (contr_sound F h w0 hg hA hc).1
  have hh := encl_sub (cl_dot F mc bL _ hmc hbL) hbp
  unfold bmRow
  refine venc_congr (venc_rowBox (venc_add main (venc_smul ht hcm)) hk hh) fun k _ => ?_
  try dsimp only
  unfold rowv
  have e : ∑ b, yv Y k b * bE F.even (some (F.bank b)) (some (F.idx m))
      = ((List.finRange F.N).map fun b => rx F.even (F.bank b) (F.idx m) * yv Y k b).sum
        + 2 * sg F.even * cl F m * ∑ b, cb F b * yv Y k b := by
    rw [← Fin.sum_univ_def, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    unfold rx cb cl
    ring
  rw [e]

/-- A row of the pole function, for either entry function. -/
theorem poleRow_sound (E : Option ℕ → Option ℕ → ℝ) (hY : ∀ b, (Y b).length = K)
    (x : Fin F.N → Box) (hx : ∀ b, Encl (x b) (E (some (F.bank b)) none)) {kp : List Box}
    (hk : KapIn F (K := K) Y kp) (mc xl : Fin F.n → Box) (hmc : ∀ i, Encl (mc i) (cl F i))
    (hxl : ∀ i, Encl (xl i) (E (some (F.idx i)) none)) {xPP : Box}
    (hPP : Encl xPP (E none none)) :
    VEncl K (poleRow K ((List.finRange F.N).map fun b => (x b, Y b)) kp
        ((List.finRange F.n).map mc) ((List.finRange F.n).map xl) xPP)
      (fun k => rowv F E (yv Y k) none) := by
  have main := colSum_sound K Y hY x _ (List.finRange F.N) fun b _ => hx b
  have hh := encl_sub (cl_dot F mc xl _ hmc hxl) hPP
  unfold poleRow
  refine venc_congr (venc_rowBox main hk hh) fun k _ => ?_
  try dsimp only
  unfold rowv
  rw [Fin.sum_univ_def (fun b => yv Y k b * E (some (F.bank b)) none)]
  have c : ((List.finRange F.N).map fun b => E (some (F.bank b)) none * yv Y k b)
      = (List.finRange F.N).map fun b => yv Y k b * E (some (F.bank b)) none :=
    List.map_congr_left fun b _ => mul_comm _ _
  rw [c]

/-! ## Tail coefficients -/

lemma prow_sound (j : ℕ) {bm mcj bpj : Box} (hbm : Encl bm (Bm F.even))
    (hmc : Encl mcj (cm F.even j)) (hbp : Encl bpj (bE F.even none (some j))) :
    Encl (prowBox F.even bm mcj bpj) (prow F j) := by
  have h := encl_sub hbp (sg2_sound F.even (encl_mul hbm hmc))
  have e : prow F j = bE F.even none (some j) - 2 * sg F.even * (Bm F.even * cm F.even j) := by
    unfold prow
    ring
  rw [e]
  exact h

lemma zRow_map {ι : Type*} (prow mcj : Box) (r p c l : ι → Box) : ∀ s : List ι,
    zRow prow mcj (s.map r) (s.map p) (s.map c) (s.map l)
      = s.map fun i => gsub (gsub (gadd (r i) (gmul (p i) prow)) (c i)) (gmul mcj (l i))
  | [] => rfl
  | i :: s => by
    simp only [List.map_cons, zRow]
    rw [zRow_map prow mcj r p c l s]

variable (Q : Matrix (Fin F.N) (Fin F.n) ℝ) (q : Fin F.N → ℝ) (d : Fin F.n → ℝ)
  (lam : Fin F.n → ℝ) (mu : ℝ)

theorem zRow_sound (j : ℕ) (hj : Tl F j) (rl pvb cmv lamb : Fin F.n → Box) {pr mcj : Box}
    (hr : ∀ i, Encl (rl i) (rxl F j i)) (hp : ∀ i, Encl (pvb i) (pv F i))
    (hc : ∀ i, Encl (cmv i) (rowv F (cE F.even) (colQ F Q i) (some j)))
    (hl : ∀ i, Encl (lamb i) (lam i)) (hpr : Encl pr (prow F j))
    (hm : Encl mcj (cm F.even j)) (i : Fin F.n) :
    Encl ((zRow pr mcj ((List.finRange F.n).map rl) ((List.finRange F.n).map pvb)
        ((List.finRange F.n).map cmv) ((List.finRange F.n).map lamb)).getD i ⟨0, 0⟩)
      (zent F Q lam j i) := by
  have len : (i:ℕ) < ((List.finRange F.n).map fun i =>
      gsub (gsub (gadd (rl i) (gmul (pvb i) pr)) (cmv i)) (gmul mcj (lamb i))).length := by
    rw [List.length_map, List.length_finRange]
    exact i.2
  rw [zRow_map, getD_lt _ _ _ len, List.getElem_map, List.getElem_finRange, zent_val F Q lam j hj]
  exact encl_sub (encl_sub (encl_add (hr i) (encl_mul (hp i) hpr)) (hc i)) (encl_mul hm (hl i))

theorem eVal_sound (j : ℕ) (hj : Tl F j) (ds rl : Fin F.n → Box) {xfpb pr cmn mub mcj : Box}
    (hd : ∀ i, Encl (ds i) (d i)) (hr : ∀ i, Encl (rl i) (rxl F j i))
    (hx : Encl xfpb (xfp F d)) (hpr : Encl pr (prow F j))
    (hc : Encl cmn (rowv F (cE F.even) q (some j))) (hu : Encl mub mu)
    (hm : Encl mcj (cm F.even j)) :
    Encl (eVal ((List.finRange F.n).map ds) ((List.finRange F.n).map rl) xfpb pr cmn mub mcj)
      (eent F q d mu j) := by
  rw [eent_val F q d mu j hj]
  exact encl_sub (encl_add (encl_add (dot_fin ds rl d _ hd hr) (encl_mul hx hpr)) hc)
    (encl_mul hu hm)

end CRALP.Rows

#print axioms CRALP.Rows.cm_sound
#print axioms CRALP.Rows.kap_sound
#print axioms CRALP.Rows.cmRow_sound
#print axioms CRALP.Rows.bmRow_sound
#print axioms CRALP.Rows.poleRow_sound
#print axioms CRALP.Rows.zRow_sound
#print axioms CRALP.Rows.eVal_sound
