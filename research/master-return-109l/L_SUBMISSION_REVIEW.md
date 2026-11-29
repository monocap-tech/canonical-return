# RETURN 109-L submission review (self)

Source: `LogCarrierTerminalImplication.lean`, blob `86fb753b7cbe1840c941b1b9b5c27e44d7d020c1`, 23 theorems, all named in the axiom audit. Not yet compiled.

Gate L contents:
- `terminal_of_neutral_exclusion`: NeutralExclusion implies (arithmeticForm a g >= 0 for every aperture a and every g in the actual log Hilbert carrier) and Mathlib's `RiemannHypothesis`.
- `NeutralExclusion` is the hypothesis of `nonneg_of_neutral_exclusion` (109-I), unchanged: for every c > 0, every N > exp(2c), the kernel of 1 + compactPart c N is zero.
- Converses: `nonneg_of_rh`, `neutral_exclusion_of_nonneg`; hence `neutral_exclusion_iff_rh` and `global_nonneg_iff_rh`.

Consequence to state plainly: the residual hypothesis is equivalent to the Riemann hypothesis. It is not a weaker or easier statement. Nothing here proves it.

Argument: no Weil criterion was available in the repository or pinned dependencies, so the implication is proved directly. Global nonnegativity and translation invariance bound the signed pairing of a vector with its translates. That pairing is an exponential series over the actual zero index. A bounded exponential series with exponents in the strip |Re| <= 1/2 and finitely many exponents in each horizontal window has no coefficient in Re > 0 (Laplace transform, finitely many nearby terms cleared by a polynomial, identity theorem). An explicit compactly supported test function shows each of the two Mellin evaluations is a nonzero functional, so a zero off the critical line is impossible. This differs from the residue argument in the analytic interface note.

Suppliers added to the audit script, pinned from the RECON commit used by earlier gates: V10B6e, V10B6g (positive multiplicity), V10B6h (reflection closure).

Checks: theorem set equals print set; no sorry or axiom declaration. API names checked by reading pinned Mathlib; no local Lean.
