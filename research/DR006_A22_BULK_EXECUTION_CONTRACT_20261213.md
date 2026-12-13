# DR006-A2.2 bulk tail coefficient execution contract

Status: design checkpoint; no new coefficient or admission claim. Date: 2026-12-13 PST.

## Verified baseline

The receipt-aware audit at run 48928091527 certifies 11 complete modes per sector: 11/981 and 11/982. The first overlap inverse-weight batch has 16 modes per sector, but only the individual modes named in the coverage receipt have all eight component stages. The current third four-mode cohort has low, correction, pole and response custody; frozen q is in run 49128174201 and remains pending at this checkpoint. Preserve the frozen A2.1 generator, inputs, prior generated-source identities and all earlier custody records.

The plan partitions each sector's finite tail into 16-mode chunks. The overlap region has 382/383 modes; the off-bank region has 599 modes per sector. The pilot's coincident-bank diagonal omission applies only to overlap frequencies. An off-bank branch must retain its distinct receiver.

## Bulk promotion gate

For each bounded 16-mode chunk and sector, generate and compile all of the following in dependency order under one pinned upstream replay:

1. Inverse weights (positive rational denominators).
2. Low-to-tail frequency pairs.
3. Coincident-bank correction rows for overlap modes, using the exact diagonal index; use the off-bank correction contract for off-bank modes.
4. Pole responses.
5. Full response rows.
6. Frozen q contractions.
7. Trial residual coefficients.
8. Weighted residual-square prefix terms.
9. Gram outer products.

Each generated source must record the frozen input SHA-256, generator blob, exact frequency, prior stage source SHA-256 values, declaration names and printed axioms. Native compilation must fail on errors, missing or duplicate declarations, forbidden placeholders or nonstandard axioms. A stage receipt is accepted only with a successful job, exact terminal marker, expected mode inventory and independent remote readback. A chunk coverage audit must match the set of eight receiver-stage receipts and the inverse-weight batch to the plan and prior custody, then count each mode once. It must reject partial chunks rather than infer closure from a successful subset.

## Execution change

Create a separate bulk orchestrator and workflow; do not edit retired generators or rewrite their receipts. The orchestrator should consume the frozen tail plan and generate stage inputs in memory or temporary runner files. It should obtain dependency hashes from the actual generated files within the same run, while the receipt auditor compares them across stages. This removes manually transcribed per-mode hash tables and replaces eight upstream replays per cohort with one. Keep chunk size at 16 for the first complete-overlap trial and measure runner time and memory before increasing it. Preserve a compact source, executable workflow, receipt JSON and status ledger in repository custody; generated Lean and verbose traces may remain workflow artifacts under the existing compact-custody policy.

Initial trial: finish the current modes 107–113 and 106–112 by the existing gate. Then use the remaining first overlap weight-batch frequencies 115, 117, 119 (sector 1) and 114, 116, 118 (sector 2) as the small compatibility boundary before bulk promotion. No full-tail A2.2 status follows from a bulk pilot alone. Subsequent off-bank chunks and the finite sum receiver still require separate coverage and numerical decision checks.
