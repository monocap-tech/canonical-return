import RowSound
import SumCore
import FreqDcap

/-! Soundness of the accumulation: enclosed rows give enclosed Gram sums and final entries. -/

namespace CRALP.Rows

set_option autoImplicit false

open Finset Matrix CRALP.Pilot CRALP.Freq CRALP.Assembly CRALP.Short CRALP.Reduce
  CRALP.Assemble CRALP.GammaEntries CRALP.PoleGamma CRALP.Checks CRALP.Entries
  CRALP.FarSeries CRALP.GammaSine CRALP.Represent
open scoped Real BigOperators

/-! ## Matrices of boxes -/

def MEncl (n m : ℕ) (M : List (List Box)) (f : ℕ → ℕ → ℝ) : Prop :=
  M.length = n ∧ ∀ i, i < n → VEncl m (M.getD i []) (f i)

lemma zipF_eq {α : Type} (op : Box → Box → Box) : ∀ (a b : List Box) (k : List Box → α),
    zipF op a b k = k (List.zipWith op a b)
  | a :: as, b :: bs, k => by
    simp only [zipF, forceB_eq]
    rw [zipF_eq op as bs]
    rfl
  | [], _, _ => by simp [zipF]
  | _ :: _, [], _ => by simp [zipF]

lemma addOuter_eq {α : Type} (v : List Box) : ∀ (u : List Box) (M : List (List Box))
    (k : List (List Box) → α),
    addOuter v u M k
      = k (List.zipWith (fun x row => List.zipWith (fun a b => gadd a (gmul x b)) row v) u M)
  | x :: us, row :: M, k => by
    simp only [addOuter, zipF_eq]
    rw [addOuter_eq v us M]
    rfl
  | [], _, _ => by simp [addOuter]
  | _ :: _, [], _ => by simp [addOuter]

lemma venc_addScaled {m : ℕ} {row v : List Box} {f g : ℕ → ℝ} {x : Box} {X : ℝ}
    (hr : VEncl m row f) (hx : Encl x X) (hv : VEncl m v g) :
    VEncl m (List.zipWith (fun a b => gadd a (gmul x b)) row v) (fun k => f k + X * g k) :=
  venc_zip _ hr hv fun _ _ _ _ a b => encl_add a (encl_mul hx b)

lemma venc_zeros (m : ℕ) : VEncl m (zeros m) (fun _ => 0) := by
  refine ⟨List.length_replicate, fun k hk => ?_⟩
  have e : (zeros m).getD k ⟨0, 0⟩ = ⟨0, 0⟩ := by
    rw [getD_lt _ _ _ (by simpa [zeros] using hk)]
    simp [zeros]
  rw [e]
  exact encl_zero

lemma menc_zmat (n m : ℕ) : MEncl n m (zmat n m) (fun _ _ => 0) := by
  refine ⟨List.length_replicate, fun i hi => ?_⟩
  have e : (zmat n m).getD i [] = zeros m := by
    rw [getD_lt _ _ _ (by simpa [zmat] using hi)]
    simp [zmat]
  rw [e]
  exact venc_zeros m

lemma menc_addOuter {n m : ℕ} {M : List (List Box)} {f : ℕ → ℕ → ℝ} {u v : List Box}
    {U V : ℕ → ℝ} (hM : MEncl n m M f) (hu : VEncl n u U) (hv : VEncl m v V) :
    MEncl n m (List.zipWith (fun x row => List.zipWith (fun a b => gadd a (gmul x b)) row v) u M)
      (fun i k => f i k + U i * V k) := by
  have l : (List.zipWith (fun x row => List.zipWith (fun a b => gadd a (gmul x b)) row v)
      u M).length = n := by rw [List.length_zipWith, hu.1, hM.1, min_self]
  refine ⟨l, fun i hi => ?_⟩
  have iu : i < u.length := hu.1.symm ▸ hi
  have iM : i < M.length := hM.1.symm ▸ hi
  rw [getD_lt _ _ _ (l.symm ▸ hi), List.getElem_zipWith]
  rw [← getD_lt u i ⟨0, 0⟩ iu, ← getD_lt M i [] iM]
  exact venc_addScaled (hM.2 i hi) (hu.2 i hi) hv

lemma sumOuter_sound {ι : Type*} {n m : ℕ} (u v : ι → List Box) (U V : ι → ℕ → ℝ) :
    ∀ (l : List ι), (∀ t ∈ l, VEncl n (u t) (U t)) → (∀ t ∈ l, VEncl m (v t) (V t)) →
    ∀ (M : List (List Box)) (f : ℕ → ℕ → ℝ), MEncl n m M f →
      MEncl n m (sumOuter (l.map fun t => (u t, v t)) M)
        (fun i k => f i k + (l.map fun t => U t i * V t k).sum)
  | [], _, _, M, f, h => by simpa [sumOuter] using h
  | t :: l, hu, hv, M, f, h => by
    have h' := menc_addOuter h (hu t List.mem_cons_self) (hv t List.mem_cons_self)
    have r := sumOuter_sound u v U V l (fun s hs => hu s (List.mem_cons_of_mem _ hs))
      (fun s hs => hv s (List.mem_cons_of_mem _ hs)) _ _ h'
    simp only [List.map_cons, sumOuter, addOuter_eq, List.sum_cons, ← add_assoc]
    exact r

lemma sumScaled_sound {ι : Type*} {m : ℕ} (x : ι → Box) (v : ι → List Box) (X : ι → ℝ)
    (V : ι → ℕ → ℝ) : ∀ (l : List ι), (∀ t ∈ l, Encl (x t) (X t)) →
    (∀ t ∈ l, VEncl m (v t) (V t)) → ∀ (a : List Box) (f : ℕ → ℝ), VEncl m a f →
      VEncl m (sumScaled (l.map fun t => (x t, v t)) a)
        (fun k => f k + (l.map fun t => X t * V t k).sum)
  | [], _, _, a, f, h => by simpa [sumScaled] using h
  | t :: l, hx, hv, a, f, h => by
    have h' := venc_addScaled h (hx t List.mem_cons_self) (hv t List.mem_cons_self)
    have r := sumScaled_sound x v X V l (fun s hs => hx s (List.mem_cons_of_mem _ hs))
      (fun s hs => hv s (List.mem_cons_of_mem _ hs)) _ _ h'
    simp only [List.map_cons, sumScaled, zipF_eq, List.sum_cons, ← add_assoc]
    exact r

/-! ## The correction form between the columns -/

variable (F : Frame)

lemma points_sound {K : ℕ} (y : List ℤ) (h : y.length = K) :
    VEncl K (points y) (fun k => (y.getD k 0 : ℝ) / gS) := by
  have l : (points y).length = K := by rw [points, List.length_map, h]
  refine ⟨l, fun k hk => ?_⟩
  have ky : k < y.length := h.symm ▸ hk
  have e : (points y).getD k ⟨0, 0⟩ = ⟨y.getD k 0, y.getD k 0⟩ := by
    rw [getD_lt _ _ _ (l.symm ▸ hk), getD_lt y k 0 ky]
    exact List.getElem_map _
  rw [e, encl_iff]
  have g0 : (0:ℝ) < (gS:ℝ) := by exact_mod_cast CRALP.Pilot.gS_pos
  rw [div_mul_cancel₀ _ g0.ne']
  exact ⟨le_rfl, le_rfl⟩

theorem cmat_sound {K : ℕ} (Y : Fin F.N → List ℤ) (hY : ∀ b, (Y b).length = K)
    (cmB : Fin F.N → List Box)
    (hB : ∀ b, VEncl K (cmB b) (fun k => rowv F (cE F.even) (yv Y k) (some (F.bank b))))
    (mc : Fin F.n → Box) (hmc : ∀ i, Encl (mc i) (cl F i)) (cmL : Fin F.n → List Box)
    (hL : ∀ i, VEncl K (cmL i) (fun k => rowv F (cE F.even) (yv Y k) (some (F.idx i))))
    {cmp kp : List Box} (hP : VEncl K cmp (fun k => rowv F (cE F.even) (yv Y k) none))
    (hk : KapIn F (K := K) Y kp) :
    MEncl K K (cmatBox K ((List.finRange F.N).map fun b => (Y b, cmB b))
        ((List.finRange F.n).map fun i => (mc i, cmL i)) cmp kp)
      (fun i k => CC F (yv Y i) (yv Y k)) := by
  have A := sumOuter_sound (n := K) (m := K) (fun b => points (Y b)) cmB
    (fun b k => ((Y b).getD k 0 : ℝ) / gS)
    (fun b k => rowv F (cE F.even) (yv Y k) (some (F.bank b))) (List.finRange F.N)
    (fun b _ => points_sound (Y b) (hY b)) (fun b _ => hB b) _ _ (menc_zmat K K)
  have S := sumScaled_sound (m := K) mc cmL (cl F)
    (fun i k => rowv F (cE F.even) (yv Y k) (some (F.idx i))) (List.finRange F.n)
    (fun i _ => hmc i) (fun i _ => hL i) _ _ (venc_zeros K)
  have hh : VEncl K (List.zipWith gsub (sumScaled ((List.finRange F.n).map fun i =>
        (mc i, cmL i)) (zeros K)) cmp)
      (fun k => (0 + ((List.finRange F.n).map fun i =>
          cl F i * rowv F (cE F.even) (yv Y k) (some (F.idx i))).sum)
        - rowv F (cE F.even) (yv Y k) none) :=
    venc_zip gsub S hP fun _ _ _ _ a b => encl_sub a b
  have R := menc_addOuter A hk hh
  have e : ((List.finRange F.N).map fun b => (Y b, cmB b)).map (fun p => (points p.1, p.2))
      = (List.finRange F.N).map fun b => (points (Y b), cmB b) := by
    rw [List.map_map]
    rfl
  unfold cmatBox
  rw [addOuter_eq, e]
  refine ⟨R.1, fun i hi => venc_congr (R.2 i hi) fun k _ => ?_⟩
  try dsimp only
  rw [zero_add, zero_add, ← Fin.sum_univ_def, ← Fin.sum_univ_def]
  have s2 : ∑ l, kap F (yv Y i) * cl F l * rowv F (cE F.even) (yv Y k) (some (F.idx l))
      = kap F (yv Y i) * ∑ l, cl F l * rowv F (cE F.even) (yv Y k) (some (F.idx l)) := by
    rw [mul_sum]
    exact sum_congr rfl fun l _ => mul_assoc _ _ _
  unfold CC
  rw [s2]
  unfold yv
  ring

/-! ## Gram sum and weighted residual over the tail -/

lemma wt_enc (j : ℕ) (ok : iwOk (dcapQ j) = true) : Encl (iwBox (dcapQ j)) (wt j)⁻¹ := by
  have d := dcap_eq j
  have q2 : (0:ℤ) < (dcapQ j).2 := d.2
  have q1 : (0:ℤ) < 8 * (dcapQ j).1 - 21 * (dcapQ j).2 := of_decide_eq_true ok
  have q2R : (0:ℝ) < ((dcapQ j).2 : ℝ) := by exact_mod_cast q2
  have h := encl_ofQ (8 * (dcapQ j).2) q1
  have e : (wt j)⁻¹
      = ((8 * (dcapQ j).2 : ℤ) : ℝ) / ((8 * (dcapQ j).1 - 21 * (dcapQ j).2 : ℤ) : ℝ) := by
    have q1R : (0:ℝ) < 8 * ((dcapQ j).1 : ℝ) - 21 * ((dcapQ j).2 : ℝ) := by exact_mod_cast q1
    have w : wt j = (8 * ((dcapQ j).1 : ℝ) - 21 * ((dcapQ j).2 : ℝ))
        / (8 * ((dcapQ j).2 : ℝ)) := by
      unfold wt
      rw [d.1]
      unfold qr
      field_simp
    rw [w, inv_div]
    push_cast
    ring
  rw [e]
  exact h

lemma sum_range_list (f : ℕ → ℝ) (M : ℕ) (l : List ℕ) (hl : l.Nodup) (hsub : ∀ j ∈ l, j < M)
    (hz : ∀ j, j < M → j ∉ l → f j = 0) : ∑ j ∈ range M, f j = (l.map f).sum := by
  rw [← List.sum_toFinset f hl]
  symm
  refine sum_subset (fun j hj => mem_range.2 (hsub j (List.mem_toFinset.1 hj))) fun j hj hn => ?_
  exact hz j (mem_range.1 hj) (fun h => hn (List.mem_toFinset.2 h))

/-- `l` lists the tail frequencies below 2049, each once. -/
structure TailList (l : List ℕ) : Prop where
  nodup : l.Nodup
  lt : ∀ j ∈ l, j < 2049
  mem : ∀ j, j < 2049 → (j ∈ l ↔ Tl F j)

variable (Q : Matrix (Fin F.N) (Fin F.n) ℝ) (q : Fin F.N → ℝ) (d : Fin F.n → ℝ)
  (lam : Fin F.n → ℝ) (mu : ℝ)

theorem gram_sound (l : List ℕ) (hl : TailList F l) (iw : ℕ → Box) (z : ℕ → List Box)
    (hiw : ∀ j ∈ l, Encl (iw j) (wt j)⁻¹)
    (hz : ∀ j ∈ l, (z j).length = F.n ∧ ∀ i : Fin F.n,
      Encl ((z j).getD i ⟨0, 0⟩) (zent F Q lam j i)) :
    MEncl F.n F.n (gramBox F.n (l.map fun j => (iw j, z j)))
      (fun i k => if h : i < F.n ∧ k < F.n then Gp F Q lam ⟨i, h.1⟩ ⟨k, h.2⟩ else 0) := by
  set Z : ℕ → ℕ → ℝ := fun j i => if h : i < F.n then zent F Q lam j ⟨i, h⟩ else 0 with hZ
  have vz : ∀ j ∈ l, VEncl F.n (z j) (Z j) := by
    intro j hj
    refine ⟨(hz j hj).1, fun i hi => ?_⟩
    simp only [hZ, dif_pos hi]
    exact (hz j hj).2 ⟨i, hi⟩
  have e : (l.map fun j => (iw j, z j)).map (fun p => (vsmul p.1 p.2, p.2))
      = l.map fun j => (vsmul (iw j) (z j), z j) := by
    rw [List.map_map]
    rfl
  have R := sumOuter_sound (n := F.n) (m := F.n) (fun j => vsmul (iw j) (z j)) z
    (fun j i => (wt j)⁻¹ * Z j i) Z l (fun j hj => venc_smul (hiw j hj) (vz j hj)) vz _ _
    (menc_zmat F.n F.n)
  unfold gramBox
  rw [e]
  refine ⟨R.1, fun i hi => venc_congr (R.2 i hi) fun k hk => ?_⟩
  try dsimp only
  rw [zero_add, dif_pos ⟨hi, hk⟩]
  show _ = ∑ j ∈ range 2049, zent F Q lam j ⟨i, hi⟩ * zent F Q lam j ⟨k, hk⟩ / wt j
  rw [sum_range_list (fun j => zent F Q lam j ⟨i, hi⟩ * zent F Q lam j ⟨k, hk⟩ / wt j) 2049 l
    hl.nodup hl.lt (fun j hj hn => by
      have t : ¬ Tl F j := fun t => hn ((hl.mem j hj).2 t)
      have z0 : zent F Q lam j ⟨i, hi⟩ = 0 := by
        unfold zent
        rw [if_neg t]
      rw [z0, zero_mul, zero_div])]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  simp only [hZ, dif_pos hi, dif_pos hk]
  rw [div_eq_inv_mul, mul_assoc]

theorem prefix_sound (l : List ℕ) (hl : TailList F l) (iw ee : ℕ → Box)
    (hiw : ∀ j ∈ l, Encl (iw j) (wt j)⁻¹)
    (he : ∀ j ∈ l, Encl (ee j) (eent F q d mu j)) :
    Encl (prefixBox (l.map fun j => (iw j, ee j)))
      (∑ j ∈ range 2049, eent F q d mu j ^ 2 / wt j) := by
  have e1 : (l.map fun j => (iw j, ee j)).map (fun p => gmul p.1 p.2)
      = l.map fun j => gmul (iw j) (ee j) := by
    rw [List.map_map]
    rfl
  have e2 : (l.map fun j => (iw j, ee j)).map (fun p => p.2) = l.map ee := by
    rw [List.map_map]
    rfl
  have R := dotBB_sound (fun j => gmul (iw j) (ee j)) ee
    (fun j => (wt j)⁻¹ * eent F q d mu j) (eent F q d mu) l
    (fun j hj => encl_mul (hiw j hj) (he j hj)) he ⟨0, 0⟩ 0 encl_zero
  unfold prefixBox
  rw [e1, e2]
  rw [sum_range_list (fun j => eent F q d mu j ^ 2 / wt j) 2049 l hl.nodup hl.lt
    (fun j hj hn => by
      have t : ¬ Tl F j := fun t => hn ((hl.mem j hj).2 t)
      have z0 : eent F q d mu j = 0 := by
        unfold eent
        rw [if_neg t]
      rw [z0]
      simp)]
  have c : (l.map fun j => eent F q d mu j ^ 2 / wt j)
      = l.map fun j => (wt j)⁻¹ * eent F q d mu j * eent F q d mu j :=
    List.map_congr_left fun j _ => by
      rw [div_eq_inv_mul, sq, mul_assoc]
  rw [zero_add] at R
  rw [c]
  exact R

/-! ## The final entries -/

theorem emat_sound (i k : Fin F.n) {be bpi bpk pvi pvk bPP bm bmp cc : Box}
    (hbe : Encl be (bE F.even (some (F.idx i)) (some (F.idx k))))
    (hbi : Encl bpi (bE F.even (some (F.idx i)) none))
    (hbk : Encl bpk (bE F.even (some (F.idx k)) none))
    (hpi : Encl pvi (pv F i)) (hpk : Encl pvk (pv F k))
    (hPP : Encl bPP (bE F.even none none))
    (hbm : Encl bm (rowv F (bE F.even) (colQ F Q k) (some (F.idx i))))
    (hbmp : Encl bmp (rowv F (bE F.even) (colQ F Q k) none))
    (hcc : Encl cc (CC F (colQ F Q i) (colQ F Q k))) :
    Encl (ematBox (vvBox be bpi bpk pvi pvk bPP) (vmBox bm pvi bmp) cc) (Emat F Q i k) := by
  have vv : Encl (vvBox be bpi bpk pvi pvk bPP) (VV F i k) :=
    encl_add (encl_add (encl_add hbe (encl_mul hpk hbi)) (encl_mul hpi hbk))
      (encl_mul (encl_mul hpi hpk) hPP)
  have vm : Encl (vmBox bm pvi bmp) (VM F (colQ F Q k) i) :=
    encl_add hbm (encl_mul hpi hbmp)
  rw [Emat_val]
  exact encl_add (encl_sub vv (encl_two vm)) hcc

lemma xBox_sound (ds colb : Fin F.n → Box) (X : Fin F.n → ℝ) (hd : ∀ i, Encl (ds i) (d i))
    (hc : ∀ i, Encl (colb i) (X i)) {xfpb last : Box} {L : ℝ} (hx : Encl xfpb (xfp F d))
    (hl : Encl last L) :
    Encl (xBox ((List.finRange F.n).map ds) ((List.finRange F.n).map colb) xfpb last)
      ((∑ i, d i * X i) + xfp F d * L) :=
  encl_add (dot_fin ds colb d X hd hc) (encl_mul hx hl)

theorem resid_sound (i : Fin F.n) {xb pvi xbp bxmb vm cc : Box}
    (hxb : Encl xb (xB F d i)) (hpi : Encl pvi (pv F i)) (hxbp : Encl xbp (xBP F d))
    (hbxm : Encl bxmb (bxm F d (colQ F Q i))) (hvm : Encl vm (VM F q i))
    (hcc : Encl cc (CC F q (colQ F Q i))) :
    Encl (residBox xb pvi xbp bxmb vm cc) (resid F Q q d i) := by
  rw [resid_val]
  exact encl_sub (encl_add (encl_sub (encl_add hxb (encl_mul hpi hxbp)) hbxm) hvm) hcc

theorem e0_sound {bxx bxmb cc : Box}
    (hxx : Encl bxx ((∑ i, d i * xB F d i) + xfp F d * xBP F d))
    (hbxm : Encl bxmb (bxm F d q)) (hcc : Encl cc (CC F q q)) :
    Encl (e0Box bxx bxmb cc) (E0 F q d) := by
  rw [E0_val]
  exact encl_add (encl_add hxx (encl_two hbxm)) hcc

end CRALP.Rows

#print axioms CRALP.Rows.cmat_sound
#print axioms CRALP.Rows.wt_enc
#print axioms CRALP.Rows.gram_sound
#print axioms CRALP.Rows.prefix_sound
#print axioms CRALP.Rows.emat_sound
#print axioms CRALP.Rows.resid_sound
#print axioms CRALP.Rows.e0_sound
