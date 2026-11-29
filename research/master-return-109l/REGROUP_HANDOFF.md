# MASTER-RETURN — WAITING FOR REGROUP / RIGIDITY

The stopping condition of `../master-return-continuation/REGROUP_WAITING_STATE.md` is met by the 109-L admission. No further RETURN research or certification banks until explicit regroup or owner release.

## Terminal theorem (namespace WeilDefect.MasterReturn.LogCarrierTerminalImplication)

```lean
def NeutralExclusion : Prop :=
  ∀ c : ℝ, 0 < c → ∀ N : ℕ, Real.exp (2 * c) < (N : ℝ) →
    ∀ x : V08I.logCarrier c,
      (1 + compactPart c N : V08I.logCarrier c →L[ℂ] V08I.logCarrier c) x = 0 → x = 0

theorem terminal_of_neutral_exclusion (hex : NeutralExclusion) :
    (∀ (a : ℝ) (g : NeutralLogHilbertCarrier a), 0 ≤ arithmeticForm a g) ∧
      RiemannHypothesis

theorem neutral_exclusion_iff_rh : NeutralExclusion ↔ RiemannHypothesis
theorem global_nonneg_iff_rh : (∀ a : ℝ, ArithmeticNonneg a) ↔ RiemannHypothesis
```

`arithmeticForm a g` is the real part of Zeta23 `literatureRHS` of the window autocorrelation of g. `RiemannHypothesis` is Mathlib's; no other definition of that name exists in the two pinned trees.

## Residual hypothesis

`NeutralExclusion`, and nothing else. It is equivalent to the Riemann hypothesis. The program has reduced RH to this statement without making it weaker. Any plan that treats neutral exclusion as a smaller intermediate target needs revising: exclusion at all apertures is RH itself. Partial results for bounded apertures remain meaningful partial results.

## Accepted head and evidence

- Native source and workflow: monocap-tech/weil-lab, branch `research/return108s-kernel-core`, commit 5a9e4d5752d7a16b60380d68a5901e7b3c01f719; `research/return109l/` (sources, `audit_l.py`), `research/return109f/` (transport bundle), `.github/workflows/return108w-bridge.yml`.
- Dependency pins: IV tree f2e8ec89ae4bf8687a652b299b730d6d1baa43f7, RECON tree d3067677cad7a0a583ef14b5466018dfad5f0afe, Mathlib 5ed2965256430c3649e86755f9576b54eca72435, Lean 4.34.0.
- Run 46238035332, job 141268316211. Log, submission review, repair record and admission: this directory.
- Reproduction: run the workflow at that commit; it assembles the closure, builds, and runs `audit_l.py`.

## Limits of the certification

- The review before submission was a self-review. No separate reviewer has checked that the Lean definitions say what the prose says.
- The audit shows the listed theorems use only the three standard axioms, transitively. It does not check the choice of definitions.
- The Actions artifact expires 2027-02-27; the job log is the durable copy.
- Not included: the optional derivative and translation rigidity interfaces of gate K.

## Questions for regroup

1. Should an independent review of the definitions and terminal statement precede any outside use?
2. Which direction now: bounded-aperture partial results, or something else?
3. Does MASTER-RECON continue under this stop? This record covers RETURN only.
