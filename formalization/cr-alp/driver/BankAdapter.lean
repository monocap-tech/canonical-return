import RowSound

/-! Data-facing adapters for the original row receiver. These are generic
    identities; no real-data frequency enclosure is asserted here. -/

namespace CRALP.Driver

open CRALP.Pilot CRALP.Short CRALP.Rows CRALP.Block
set_option autoImplicit false

variable (F : Frame)

/-- Exact integer absolute column sums; no real arithmetic is evaluated. -/
def absColumns (K : ℕ) (Y : Fin F.N → List ℤ) (is : List (Fin F.N)) : List ℤ :=
  (List.range K).map fun k => (is.map fun b => |(Y b).getD k 0|).sum

lemma absColumns_sound (K : ℕ) (Y : Fin F.N → List ℤ) (is : List (Fin F.N)) :
    AbsB F K Y is (absColumns F K Y is) := by
  constructor
  · simp [absColumns]
  · intro k hk
    have hlen : k < (absColumns F K Y is).length := by simpa [absColumns] using hk
    rw [getD_lt _ _ _ hlen]
    simp only [absColumns, List.getElem_map, List.getElem_range]
    have castSum : ∀ l : List (Fin F.N),
        (((l.map fun b => |(Y b).getD k 0|).sum : ℤ) : ℝ) =
          (l.map fun b => |((Y b).getD k 0 : ℝ)|).sum := by
      intro l
      induction l with
      | nil => simp
      | cons b l ih =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add]
        rw [show ((|(Y b).getD k 0| : ℤ) : ℝ) = |((Y b).getD k 0 : ℝ)| by push_cast; rfl]
        rw [ih]
    exact le_of_eq (castSum is).symm

/-- Assemble the receiver's typed bank hypothesis without altering the bank. -/
theorem bankIn_of_boxes (K j : ℕ) (Y : Fin F.N → List ℤ) (fb : Fin F.N → Freq)
    (is : List (Fin F.N)) (len : ∀ b, (Y b).length = K)
    (boxes : ∀ b, Boxes F.even (F.bank b) (fb b))
    (ne : ∀ b ∈ is, F.bank b ≠ j) :
    BankIn F K j Y fb is :=
  ⟨len, fun b _ => boxes b, ne⟩

/-- Recover exact tuple equality from the kernel-checked Boolean comparison. -/
theorem contract_of_sameRow (w : ℤ) (g : Freq) (L : List (Freq × List ℤ))
    (rs cs outR outC : List ℤ)
    (h : sameRow (contract w g L rs cs true) outR outC = true) :
    contract w g L rs cs true = (outR, outC, true) := by
  unfold sameRow at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨c1, c2⟩, c3⟩ := h
  exact Prod.ext c2 (Prod.ext c3 c1)

end CRALP.Driver

#print axioms CRALP.Driver.absColumns_sound
#print axioms CRALP.Driver.bankIn_of_boxes
#print axioms CRALP.Driver.contract_of_sameRow
