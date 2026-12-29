# CR-INT W02 R5.7 — evidence promotion for the conditional bound <=202

Date: 2026-12-29. Status: PROMOTED_EVIDENCE_GRADE. Owner decision Dec 29, 2026 ("Promote them", after the R5.7d audit).
Standing unchanged: conditional negative index <=202 on the fixed I=(-2,2), double Mellin-pole-null Weil form (R4.47 closure).
No unconditional theorem, no global positivity, no RH, no transfer to RETURN, RECON, IV106, F41/F42 or ALP. Not merged into the default branch.

## What is promoted (labels as governance/CLAIMS.md)

| Item | Label | Statement, exactly | Receipt |
|---|---|---|---|
| R5.7a | AUDIT-PASS (Lean kernel, conditional) | crInt_negativeIndex_le_202: from the named hypotheses in ParityInputs and ParitySplit, every negative witness has rank <= (121-5)+(119-33) = 202; terminal matrices kernel-checked positive definite (38 pivots) | run 52185819542, job 161373749023, head 25bfe77c; axioms propext, Classical.choice, Quot.sound; packet blob 67e4f68a |
| R5.7b | DERIVED + AUDIT-PASS | every frozen finite-head action entry (even 8,193 x 249, odd 32,768 x 503) equals q0(e_m/sqrt M_m, v_i) times the exact coefficients inside every block budget, by Arb, given the closed-form derivation | even/odd result.json blobs 5cc22926 / bb618d3a (commit 7a7d4fc); derivation.md blob 5eb1707d |
| R5.7c | AUDIT-PASS | BN energy intervals contain the true values; AW/AQ/AS symbol arrays and receiver weights hold against the true d_j on every label; archived tail constants dominate their true values | 7 result.json blobs at dfa05ea (bn 7ad7c403/483e974a, census d9e0853d, receiver c8c0a78b/8390d878, tail c74ec943/45e59f92) |
| R5.7d | audit record | separate-session audit, AUDIT-PASS scoped to the three statements above | packet blob 75c09464 (commit b88b4a9) |

## Effect on the R4.47 conditions

- Condition 2 (inherited directed scalar and overlap enclosures): now re-verified in rigorous ball arithmetic for the finite-head action rows, BN energy, symbol census, receiver symbols and tail-lemma inputs. The historical continuous FFT/shift/derivative integration enclosures Gz and Gs are still inherited, not regenerated.
- The 240-to-202 codimension step is now Lean-checked on named hypotheses instead of a paper argument.
- Conditions 1, 3 and 4 are unchanged.

## Still open

- The tail lemma R5.6t itself (rows beyond the cutoff): expansion constants 36, 2, 74 and the N/18 integration.
- The named analytic hypotheses of R5.7a and the match of the archived objects to them.
- The explicit-formula identification of q0 (R5.6p secs. 1-2), R5.6w part B, the Python CRT products.
- No independent human review. derivation.md is not formalized.

Receipts with commit, path, blob and status: manifest.json beside this file. Committed with [skip ci]; no workflow, no CI run, no issue comment, no change to weil-lab or provenance.
