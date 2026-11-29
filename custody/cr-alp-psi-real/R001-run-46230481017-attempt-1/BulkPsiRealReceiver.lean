import BulkPsiReceiver

/-! The original 046 `psi_pair(x)[0]` at a real argument x = a/4, finite expression only. -/
namespace CRALP.BulkPsiReal
open Finset
open scoped BigOperators
open CRALP.GridTrace CRALP.DirectedEvaluation CRALP.DirectedInterval CRALP.BulkPsi
set_option maxRecDepth 200000

def sxA (a : ℤ) (m : ℕ) : Grid := gdiv (point (a+4*(m:ℤ))) (point 4)
def denA (a : ℤ) (m : ℕ) : Grid := gmul (sxA a m) (sxA a m)
def hA (a : ℤ) (m : ℕ) : Grid := gdiv (sxA a m) (denA a m)
noncomputable def eA (a : ℤ) (m : ℕ) : ℝ := (a:ℝ)/4+(m:ℝ)

theorem eAPos {a : ℤ} (ha : 0 < a) (m : ℕ) : 0 < eA a m := by
  have h : (0:ℝ) < (a:ℝ) := by exact_mod_cast ha
  exact add_pos_of_pos_of_nonneg (div_pos h (by norm_num)) (Nat.cast_nonneg m)

theorem sxASound (a : ℤ) (m : ℕ) : Encl (sxA a m) (eA a m) := by
  have h := gdivSound (pointSound (a+4*(m:ℤ))) (pointSound 4) fourPos
  have e : ((a+4*(m:ℤ) : ℤ):ℝ)/((4:ℤ):ℝ) = eA a m := by
    unfold eA
    push_cast
    ring
  rw [e] at h
  exact h

theorem hASound {a : ℤ} (ha : 0 < a) (m : ℕ)
    (hp : 0 < (denA a m).lo ∧ 0 < (denA a m).hi) : Encl (hA a m) (1/eA a m) := by
  have hd : Encl (denA a m) (eA a m*eA a m) := gmulSound (sxASound a m) (sxASound a m)
  have h : Encl (hA a m) (eA a m/(eA a m*eA a m)) := gdivSound (sxASound a m) hd hp
  have e : eA a m/(eA a m*eA a m) = 1/eA a m := by
    have h0 := (eAPos ha m).ne'
    field_simp [h0] <;> ring
  rw [e] at h
  exact h

def reAG (num dn : ℕ → ℤ) (a : ℤ) (z0 lr : Grid) (p : ℕ → Grid) : Grid :=
  minus (minus (minus lr (gdiv z0 (point 2)))
    (gsum (fun i => gmul (bgG num dn i) (p i)) 90)) (gsum (hA a) 512)

theorem realSound (num dn : ℕ → ℤ) (a : ℤ) (ha : 0 < a) (z0 u0 lr re : Grid) (p : ℕ → Grid)
    {Lr : ℝ} (hLr : Encl lr Lr)
    (hber : ∀ i : Fin 90, berOK num dn i.val)
    (hpos : ∀ m : Fin 513, 0 < (denA a m.val).lo ∧ 0 < (denA a m.val).hi)
    (ez : z0 = hA a 512) (eu : u0 = gmul z0 z0) (ep : p 0 = u0)
    (hstep : ∀ i : Fin 89, p (i.val+1) = gmul (p i.val) u0)
    (ere : re = reAG num dn a z0 lr p) :
    Encl re (Lr-(1/eA a 512)/2
      -(∑ i ∈ range 90, bgR num dn i*((1/eA a 512)*(1/eA a 512))^(i+1))
      -(∑ m ∈ range 512, 1/eA a m)) := by
  have hh : ∀ m, m < 513 → Encl (hA a m) (1/eA a m) := fun m hm => hASound ha m (hpos ⟨m,hm⟩)
  have hz : Encl z0 (1/eA a 512) := by rw [ez]; exact hh 512 (by omega)
  have hu : Encl u0 ((1/eA a 512)*(1/eA a 512)) := by rw [eu]; exact gmulSound hz hz
  have hp : ∀ i, i < 90 → Encl (p i) (((1/eA a 512)*(1/eA a 512))^(i+1)) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [ep, zero_add, pow_one]
      exact hu
    | succ n ih =>
      intro hn
      have s := hstep ⟨n, by omega⟩
      rw [s, pow_succ _ (n+1)]
      exact gmulSound (ih (by omega)) hu
  have hbg : ∀ i, i < 90 → Encl (bgG num dn i) (bgR num dn i) := fun i hi =>
    gdivSound (pointSound _) (pointSound _) (hber ⟨i,hi⟩).1
  have half : Encl (gdiv z0 (point 2)) ((1/eA a 512)/2) := by
    have h := gdivSound hz (pointSound 2) twoPos
    simpa only [Int.cast_ofNat] using h
  rw [ere]
  exact minusSound (minusSound (minusSound hLr half)
    (gsumSound (fun i => gmul (bgG num dn i) (p i))
      (fun i => bgR num dn i*((1/eA a 512)*(1/eA a 512))^(i+1)) 90
      (fun i hi => gmulSound (hbg i hi) (hp i hi))))
    (gsumSound (hA a) (fun m => 1/eA a m) 512 (fun m hm => hh m (by omega)))

end CRALP.BulkPsiReal
#print axioms CRALP.BulkPsiReal.sxASound
#print axioms CRALP.BulkPsiReal.hASound
#print axioms CRALP.BulkPsiReal.realSound
