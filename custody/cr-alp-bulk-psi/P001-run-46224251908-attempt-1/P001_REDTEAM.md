# CR-ALP finite Euler-Maclaurin expression, pilot P001 — pre-activation review (2026-11-28 PT)

Predecessors: arctangent batch A001 (85/85), logarithm batch L001 (85/85).

Pilot: j = 1 and 85. Per j: shift 512, 90 correction terms, the three finite sums (Re, Im, derivative real part) of psi_pair(1/4, nu_j/2) in the original 046 program. Purpose: does the design verify, and at what cost.

Design change from earlier batches: Lean computes the outward-rounded operations (gmul, gdiv), proved sound once, and checks the final boxes by `decide +kernel` (kernel reduction; no added axiom). Per-operation witnesses are not written out. The 90 powers are listed and checked step by step.

New: BulkPsiReceiver.lean, generator, replay, CI driver, workflow. Accepted trig/arctangent/log files are unchanged; the arctangent and log modules are regenerated and must match their accepted hashes.

Executed before activation, outside Lean: generator boxes widened by 10^50 raw units equal the original psi_pair output for both j; JavaScript BigInt replay with Bernoulli numbers from a different algorithm matches all boxes; double-precision sanity check passes. No local Lean: the receiver is first compiled in the run.

Limits: self-review, not independent. A pass encloses the finite expression only. Not proved: that it approximates digamma/trigamma, the 10^-290 remainder bound (the program's 10^50 widening), equality of the listed B_{2m} with Mathlib `bernoulli`, any coefficient formula, tail bound or positivity.

Repair 1 (after run 46223612447): the receiver did not compile. halfSound needed `unfold halfG` before `simpa`; that was the one error reported. No frequency module ran. The only source change is that line.
