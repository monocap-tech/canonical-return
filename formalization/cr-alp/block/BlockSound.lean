import BlockCore
import FreqAllSound

/-! Soundness of the in-place contraction: if the frequency boxes are proven and the contraction
check passes, each computed number is within `w * Σ|q|` grid units of the exact sum of response
entries (or correction entries) against that column. -/

namespace CRALP.Block

open Finset CRALP.Pilot CRALP.Freq CRALP.Assembly CRALP.GammaSine CRALP.GammaEntries
  CRALP.Entries
open scoped Real BigOperators

/-- The exact response entry (without the boundary part) and correction entry. -/
noncomputable def rx (e : Bool) (i j : ℕ) : ℝ :=
  CRALP.Assemble.bE e (some i) (some j) - 2 * CRALP.Entries.sg e * cm e i * cm e j
noncomputable def cx (e : Bool) (i j : ℕ) : ℝ := CRALP.Assemble.cE e (some i) (some j)

lemma ordered_entry (e : Bool) (i j : ℕ) (hij : i ≠ j) (w : ℤ) (f g : Freq) (hf : Boxes e i f)
    (hg : Boxes e j g) (r c : ℤ) (h : entry w f g = (r, c, true)) :
    ∃ br bc : Box, br.lo = r ∧ bc.lo = c ∧ br.hi - br.lo ≤ w ∧ bc.hi - bc.lo ≤ w
      ∧ Encl br (rx e i j) ∧ Encl bc (cx e i j) := by
  have key : ∀ a b : Freq, ordered w a b = (r, c, true) →
      ∃ en : Ent, orderedOk a b en = true ∧ en.r.lo = r ∧ en.c.lo = c
        ∧ en.r.hi - en.r.lo ≤ w ∧ en.c.hi - en.c.lo ≤ w := by
    intro a b hab
    unfold ordered at hab
    simp only [forceB_eq, Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq] at hab
    obtain ⟨hr, hc, ⟨⟨h0, h1⟩, w1⟩, w2⟩ := hab
    refine ⟨⟨gneg (dd a.v b.v a.a b.a), gneg (dd a.v b.v a.t b.t)⟩, ?_, hr, hc, w1, w2⟩
    unfold orderedOk
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨h0, h1⟩, trivial⟩, trivial⟩
  have pair : ∃ en : Ent, pairOk f g en = true ∧ en.r.lo = r ∧ en.c.lo = c
      ∧ en.r.hi - en.r.lo ≤ w ∧ en.c.hi - en.c.lo ≤ w := by
    unfold entry at h
    unfold pairOk
    by_cases c1 : f.v.lo < g.v.lo
    · rw [if_pos c1] at h
      simp only [if_pos c1]
      exact key f g h
    · rw [if_neg c1] at h
      simp only [if_neg c1]
      by_cases c2 : g.v.lo < f.v.lo
      · rw [if_pos c2] at h
        simp only [if_pos c2]
        exact key g f h
      · rw [if_neg c2] at h
        simp at h
  obtain ⟨en, ok, hr, hc, w1, w2⟩ := pair
  have s := pair_sound e i j hij f g hf hg en ok
  exact ⟨en.r, en.c, hr, hc, w1, w2, s.1, s.2⟩

/-- A number within the range of width at most `w` is within `w` grid units of its lower end. -/
lemma near {b : Box} {x : ℝ} {w : ℤ} (h : Encl b x) (hw : b.hi - b.lo ≤ w) :
    |x * gS - b.lo| ≤ (w:ℝ) := by
  have h' := (encl_iff _ _).1 h
  have wR : (b.hi:ℝ) - b.lo ≤ w := by exact_mod_cast hw
  rw [abs_le]
  constructor <;> linarith [h'.1, h'.2]

lemma axpy_spec {α : Type} (x : ℤ) : ∀ (qs as : List ℤ) (k : List ℤ → α), qs.length = as.length →
    ∃ out : List ℤ, axpy x qs as k = k out ∧ out.length = as.length
      ∧ ∀ n, out.getD n 0 = as.getD n 0 + x * qs.getD n 0
  | [], [], k, _ => ⟨[], rfl, rfl, fun n => by simp⟩
  | q :: qs, a :: as, k, h => by
    have h' : qs.length = as.length := by simpa using h
    obtain ⟨out, eq, len, val⟩ := axpy_spec x qs as (fun r => k ((a + x*q) :: r)) h'
    refine ⟨(a + x*q) :: out, ?_, by simp [len], fun n => ?_⟩
    · unfold axpy
      rw [force_eq]
      exact eq
    · cases n with
      | zero => simp
      | succ n => simpa using val n
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

/-- A generator of the row: its frequency, its proven box and its column values. -/
structure Gen (e : Bool) (j width : ℕ) (p : Freq × List ℤ) (i : ℕ) : Prop where
  ne : i ≠ j
  box : Boxes e i p.1
  len : p.2.length = width

theorem contract_sound (e : Bool) (j width : ℕ) (w : ℤ) (g : Freq) (hg : Boxes e j g) :
    ∀ (L : List (Freq × List ℤ)) (idx : List ℕ), List.Forall₂ (Gen e j width) L idx →
    ∀ (rs cs : List ℤ) (ok : Bool), rs.length = width → cs.length = width →
    ∀ outR outC : List ℤ, contract w g L rs cs ok = (outR, outC, true) →
      ok = true ∧ ∀ n,
        |(∑ k : Fin L.length, rx e (idx.getD k 0) j * ((L[k]).2.getD n 0 : ℝ)) * gS
            - ((outR.getD n 0 : ℝ) - rs.getD n 0)|
          ≤ (w:ℝ) * ∑ k : Fin L.length, |((L[k]).2.getD n 0 : ℝ)|
        ∧ |(∑ k : Fin L.length, cx e (idx.getD k 0) j * ((L[k]).2.getD n 0 : ℝ)) * gS
            - ((outC.getD n 0 : ℝ) - cs.getD n 0)|
          ≤ (w:ℝ) * ∑ k : Fin L.length, |((L[k]).2.getD n 0 : ℝ)| := by
  intro L idx h
  induction h with
  | nil =>
    intro rs cs ok _ _ outR outC hc
    simp only [contract, Prod.mk.injEq] at hc
    obtain ⟨h1, h2, h3⟩ := hc
    refine ⟨h3, fun n => ?_⟩
    subst h1 h2
    simp
  | @cons p i L idx hp _ ih =>
    intro rs cs ok lr lc outR outC hc
    obtain ⟨f, q⟩ := p
    rcases hent : entry w f g with ⟨r, c, o⟩
    unfold contract at hc
    rw [hent] at hc
    simp only [force_eq] at hc
    have ql : q.length = width := hp.len
    obtain ⟨rs', e1, l1, v1⟩ := axpy_spec r q rs
      (fun rs' => axpy c q cs fun cs' => contract w g L rs' cs' (ok && o)) (by omega)
    rw [e1] at hc
    obtain ⟨cs', e2, l2, v2⟩ := axpy_spec c q cs
      (fun cs' => contract w g L rs' cs' (ok && o)) (by omega)
    rw [e2] at hc
    obtain ⟨okk, rest⟩ := ih rs' cs' (ok && o) (by omega) (by omega) outR outC hc
    rw [Bool.and_eq_true] at okk
    obtain ⟨ok1, o1⟩ := okk
    refine ⟨ok1, fun n => ?_⟩
    rw [o1] at hent
    obtain ⟨br, bc, bre, bce, wr, wc, er, ec⟩ :=
      ordered_entry e i j hp.ne w f g hp.box hg r c hent
    have step : ∀ (x : ℝ) (lo : ℤ) (T A out as new qn : ℝ) (S : ℝ), |x * gS - lo| ≤ (w:ℝ) →
        new = as + lo * qn → |T * gS - (out - new)| ≤ (w:ℝ) * S → A = x * qn + T →
        |A * gS - (out - as)| ≤ (w:ℝ) * (|qn| + S) := by
      intro x lo T A out as new qn S h1 h2 h3 h4
      have e : A * gS - (out - as) = (x * gS - lo) * qn + (T * gS - (out - new)) := by
        rw [h4, h2]
        ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) h3
    have nr : (rs'.getD n 0 : ℝ) = rs.getD n 0 + (br.lo:ℝ) * q.getD n 0 := by
      rw [v1 n, bre]
      push_cast
      ring
    have nc : (cs'.getD n 0 : ℝ) = cs.getD n 0 + (bc.lo:ℝ) * q.getD n 0 := by
      rw [v2 n, bce]
      push_cast
      ring
    have sumS : ∑ k : Fin ((f, q) :: L).length, |((((f, q) :: L)[k]).2.getD n 0 : ℝ)|
        = |(q.getD n 0 : ℝ)| + ∑ k : Fin L.length, |((L[k]).2.getD n 0 : ℝ)| := by
      exact Fin.sum_univ_succ (n := L.length) _
    have sumX : ∀ y : ℕ → ℝ,
        ∑ k : Fin ((f, q) :: L).length,
            y ((i :: idx).getD k 0) * ((((f, q) :: L)[k]).2.getD n 0 : ℝ)
          = y i * (q.getD n 0 : ℝ)
            + ∑ k : Fin L.length, y (idx.getD k 0) * ((L[k]).2.getD n 0 : ℝ) := by
      intro y
      exact Fin.sum_univ_succ (n := L.length) _
    rw [sumS]
    constructor
    · exact step _ br.lo _ _ _ _ _ _ _ (near er wr) nr (rest n).1 (sumX (fun t => rx e t j))
    · exact step _ bc.lo _ _ _ _ _ _ _ (near ec wc) nc (rest n).2 (sumX (fun t => cx e t j))

end CRALP.Block

#print axioms CRALP.Block.ordered_entry
#print axioms CRALP.Block.contract_sound
