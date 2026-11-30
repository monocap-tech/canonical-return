# CR-ALP: Lean kernel timing on a small slice (2026-11-29 PT)

Run 46352811499 (GitHub runner, AMD EPYC 7763, 16 GB, Lean 4.34.0, core only, `decide +kernel`).
Generator: `formalization/cr-alp/timing/lean_timing.py`. Records:
`custody/cr-alp-timing/TIM001-run-46352811499/`. All cases compiled.
These files prove integer identities only. Nothing here is a statement about CR-ALP.

## Measured (grid 10^80, one run, kernel time = file with theorems minus data-only file)

| operation | rate |
|---|---|
| exact multiply-add | 143 us (137-199 across sizes) |
| matrix-entry unit (divided difference with one division) | 8.1 ms |
| series step with literal witness | 0.95 ms |
| digamma/trigamma finite expression, shift 128, 24 terms, one frequency | 4.6 s |
| parsing and elaborating one 80-digit literal | 0.43 ms and about 28 KB of memory |

## Extrapolation (`CR-ALP_kernel_cost_estimate.py`, output in the `.txt` beside it)

| part | kernel hours, both parities |
|---|---|
| per-frequency constants (2049 frequencies) | 3.0 |
| matrix entries | 6.1 |
| contractions (51 million multiply-adds) | 2.0 |
| elaborating 3.8 million literals | 0.45 |
| **total** | **about 12** |

Counts of rows and generators are from the Lean definitions. **Assumed, not measured:** 800 series
steps per frequency; 3 entry units per row-generator pair, which needs the seven-prime sums to be
precomputed per frequency (a lemma that is not written; term by term the prime part would cost
about seven times more); midpoint-radius contraction whose radius bounds cost little.

A planning allowance of three times the measured-rate total, about 35 runner-hours, covers the
soundness wrappers and these assumptions in my judgment. It is a judgment, not a measurement.

## Main risk: memory and storage, not time

3.8 million literals at 28 KB each is about 100 GB if elaborated together, against 16 GB per
runner. The work must be split into modules and jobs (for example by blocks of rows). **Not
measured:** memory and load time when data are imported from compiled files, their size on disk,
and moving them between jobs.

## Not measured

The mathlib soundness lemmas around each integer check, far-tail constants, positivity
certificates, data export in Lean coordinates.

## Precision

`CR-ALP_checks_eval.py` rerun with all matrix and coefficient values rounded to grids 10^80, 10^60,
10^50, 10^45: results unchanged to the printed digits at 80 and 60; first changes at 50 (residual
ratio, even) and 45 (energy, 6th digit). All checks still passed at 45. This tests point rounding,
not interval widths.
