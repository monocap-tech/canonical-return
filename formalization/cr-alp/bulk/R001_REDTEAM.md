# CR-ALP real-argument expressions and Bernoulli identification, batch R001 — pre-activation review (2026-11-28 PT)

Predecessor: batch F001 (85/85 finite expressions, run 46225228390).

Contents: (a) finite expression of psi_pair(x)[0] at x = 1/4, 1, 5/4, 3/2 in the original 046 program; (b) a proof that the numerators and denominators in PsiBer.lean equal Mathlib `bernoulli` at 2, 4, ..., 180, with the 85-frequency sums restated through it (reR_eq, imR_eq, trR_eq).

New: BulkPsiRealReceiver.lean, generator (also writes PsiBerLink.lean), replay, CI driver, workflow. Earlier receivers are unchanged; PsiBer.lean must match its F001 hash.

Executed before activation, outside Lean: the four boxes widened by 10^50 raw units equal the original program's values; a JavaScript replay with Bernoulli numbers from a different algorithm matches the boxes and the table, and the boxes agree with the known closed forms in double precision. No local Lean: the new Lean is first compiled in the run.

Limits: self-review, not independent. Not proved: that any finite expression approximates digamma or trigamma, the remainder bound, coefficient formulas, tail bounds or positivity.
