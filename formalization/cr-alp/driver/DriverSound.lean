import JoinSound
import SumSound

/-! Stage interface for the real-data driver. The row and sum computations prove the three
enclosure types below; the far computation proves the remaining four scalar enclosures. This
module only connects those outputs to `checks_of_boxes`. It does not assume a Boolean test
passes and does not supply any sector's data. -/

namespace CRALP.Driver

set_option autoImplicit false

open CRALP.Pilot CRALP.Rows CRALP.Join CRALP.Checks
open scoped BigOperators

variable {F : CRALP.Short.Frame} (D : CRALP.Join.Data F) (B : CRALP.Join.Boxed F)

/-- The exact types of the bounded stage outputs, with no statement about how they were made. -/
structure StageEnclosures : Prop where
  emat : MEncl F.n F.n B.E
    (fun i k => if h : i < F.n ∧ k < F.n then
      CRALP.Checks.Emat F D.rQ ⟨i, h.1⟩ ⟨k, h.2⟩ else 0)
  gram : MEncl F.n F.n B.G
    (fun i k => if h : i < F.n ∧ k < F.n then
      CRALP.Checks.Gp F D.rQ D.rlam ⟨i, h.1⟩ ⟨k, h.2⟩ else 0)
  residual : VEncl F.n B.r (fun i => if h : i < F.n then
    CRALP.Checks.resid F D.rQ D.rq D.rd ⟨i, h⟩ else 0)
  energy : Encl B.E0 (CRALP.Checks.E0 F D.rq D.rd)
  prefix : Encl B.U (∑ j ∈ Finset.range 2049,
    CRALP.Checks.eent F D.rq D.rd D.rmu j ^ 2 / CRALP.Reduce.wt j)
  tau : Encl B.tau (CRALP.FarMatrix.tauT F D.rQ D.rlam D.rW 32 D.rkappa)
  trial : Encl B.tt (CRALP.FarMatrix.tT F 32 D.rq D.rd D.rmu)

theorem enclosed_of_stages (h : StageEnclosures D B) : CRALP.Join.Enclosed D B := by
  refine ⟨?_, ?_, ?_, h.energy, h.prefix, h.tau, h.trial⟩
  · intro i k
    have hi := (h.emat.2 i.val i.isLt).2 k.val k.isLt
    simpa [CRALP.Join.bent, i.isLt, k.isLt] using hi
  · intro i k
    have hi := (h.gram.2 i.val i.isLt).2 k.val k.isLt
    simpa [CRALP.Join.bent, i.isLt, k.isLt] using hi
  · intro i
    have hi := h.residual.2 i.val i.isLt
    simpa [i.isLt] using hi

/-- Passing all final Boolean tests turns the proved stage enclosures into `Checks`. -/
noncomputable def checks_of_stages (h : StageEnclosures D B) (rn um : ℤ)
    (ok : sectorOk F.n D.kappa D.p D.beta D.H D.W D.L1 D.L2 D.L3 D.L4
      B.E B.G B.r B.E0 B.U B.tau B.tt rn um = true) :
    CRALP.Checks.Checks F ((rn : ℝ) / 100) ((um : ℝ) / 100) (1 / 10 ^ 20) :=
  checks_of_boxes D B (enclosed_of_stages D B h) rn um ok

end CRALP.Driver

#print axioms CRALP.Driver.enclosed_of_stages
#print axioms CRALP.Driver.checks_of_stages
