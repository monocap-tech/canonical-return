# RETURN 109-L repair 1

Run 46235811967 / job 141261476213 failed (log retained alongside). Root errors:
1. `differentiableOn_tsum_of_summable_norm` needs the `Complex.` namespace.
2. Channel summability: the exponent normalizes to `(2:ℝ)`, so `Real.rpow_two`, not `Real.rpow_natCast`.
3. Deterministic `whnf` timeout rewriting with a metavariable-laden `tsum_sub` on the carrier subtype. Replaced by explicitly typed summability and inner-sum facts.

Theorem statements unchanged. New blob `4f182f0b397a83d24e3a6106458eea1a39ea59e6`.
