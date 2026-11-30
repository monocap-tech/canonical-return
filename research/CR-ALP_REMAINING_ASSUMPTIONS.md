# CR-ALP: remaining assumptions, their sources and their cost (2026-11-29 PT)

Status: **map only**. Nothing here is a proof, an admission or a new computation of record.
Read by the producing session from the records, audit programs and result files at branch head 3c7de11.
The effort ratings are judgments. Sizes are counted from the stored results unless marked as estimates.

Target: the two arguments `even` and `odd` of `CRALP.TailWire.fixed_collar_from_rest`, each a
`Rest` structure with 30 fields.

**Update (same day):** the finding and categories B (rho facts), D and the loosening below are done.
`CRALP.Short.fixed_collar_from_core` (run 46310239871) uses the round ceilings and takes `Core`, 16 fields per
sector: 6 data (Q, q, d, Hm, U, beta), 2 sign facts, 8 computation-backed. The text below describes the state
at head 3c7de11.

**Update 2:** item 2 of "Unproved analysis" is done (run 46316399736, `CRALP.Reduce.fixed_collar_from_coeffs`).
The input is now `Coeffs`; `cross` and `high_residual` are replaced by representation identities, prefix sums and
far-tail bounds.

## Sizes

| | even | odd |
|---|---:|---:|
| low modes n | 43 | 42 |
| response bank (same parity, j <= 850) | 382 (87..849) | 383 (86..850) |
| prefix rows (86 <= j <= 2048) | 981 | 982 |
| response matrix Q, integers of up to 41 digits, grid 10^40 | 382 x 43 | 383 x 42 |
| comparator entries (prefix x bank) | 374,742 | 376,106 |
| prefix product, multiply-adds (midpoint; radius is a second pass) | 16.1M | 15.8M |
| Q^T C_B Q, multiply-adds | 7.0M | 6.8M |

## The 30 fields

**A. Supplied now by `Attachment.frame_exists` (7):** m, m_eq, V, V_eq, T, T_eq, Vker.

**B. Immediate once the numbers are written down (4):** rho_nonneg, rho_lt_one, U_nonneg, beta_nonneg.

**C. Data, to be defined from frozen records (6).**

| field | source |
|---|---|
| M | 123AC response matrix Q, through the frame change below |
| Hm | 123AQ2 `corrected_energy_lower` (H_-), through the frame change |
| f0 | 123AP3 `low_trial_coordinates` plus pole |
| qhat | 123AP3 `corrected_tail_coordinates` |
| U | prefix sum + tail^2/dc |
| beta | (Frobenius norm of the whitening matrix)^2 x bf (123AO, 123AQ2) |

**D. Short analysis, no bulk numbers (5):** Mmem, qhat_mem, moment_f0, split, frame.
These need one positivity fact, st = |pole|^2 - sum over low modes of c_j^2 > 0, and c_k != 0.
`frame` is boundedness of a map on a finite-dimensional space.

**E. Need computation (8).**

| field | analysis still to prove | computation |
|---|---|---|
| Hfloor | none beyond linear algebra | one positive-definiteness check, n x n |
| corrected | entry identities for H, R_B, C_B | Hhat = H - R^T Q - Q^T R + Q^T C Q, compared with H_- |
| cross | residual representation; tail bound | prefix Gram <= p H_-; moments; nine-function Gram; whitening |
| high_residual | residual representation; tail bound | e_j for all prefix j; tail of the pole trial |
| low_residual | entry identities; representation | low and pole residual; bank defect; check B H_- B^T >= I |
| value_pos | entry identities | energy E from low and bank entries |
| U_le | none | compare U with E |
| beta_le | none | compare beta with E |

Frame change: Lean's V uses pole-projected modes. The records use e_i - (c_i/c_k) e_k and
e_k - (c_k/B) pole, then the 049 matrix, the 123AC triangular factor and the 123AK roots.
Both span the same space when c_k != 0. The map between them must be written and applied to Hm and M.

## Unproved analysis, cheapest first

1. Fields in D.
2. Reduction of `cross` and `high_residual` to statements about coefficients e_j and a tail norm:
   C r r >= sum (Dcap_j - 21/8) r_j^2 follows from the prime-norm bound and Parseval, both in Lean;
   then Cauchy-Schwarz. Dcap_j - 21/8 >= 0.255. No numerics.
3. Collapse of the infinite capped sum to cap x st plus a finite sum (Dcap = cap for j >= 2049).
4. Entry identities. Gamma sine-sine is essentially available (`GammaSine`, `CoefficientSeries`).
   Not proved: prime sine-sine overlaps, and every entry involving the pole (122G section 2).
5. Residual representation on all of T (122G section 4). Substantial.
6. Tail bound for j > 2048 (123H, 123Y: 32-order moments, nine-function Gram, remainders). Largest item.

## Computation

- Per-frequency constants (sines and cosines at seven logarithms, digamma, trigamma): Lean holds
  j <= 85 only. j = 86..2048 is 1963 frequencies. Rough figure in CHECKLIST.md: about 15
  runner-minutes each, about 30,000 runner-minutes (about 500 hours). An extrapolation, not a measurement.
- The matrix work in the size table is **not** in that figure and has not been timed in Lean.
- Screening (local, not Lean): 80 digits, 24 Bernoulli terms, shift 128 reproduce the recorded
  ceilings to their printed places. No Lean timing at these settings.
- J = 2048 is forced by the present tail estimate (interpolated minimum about 1990). A sharper tail
  estimate is the analytic route to a smaller run.

## Finding: the final theorem's ceilings have almost no slack

`fixed_collar_from_rest` fixes uMax and xMax as the records' values rounded very finely.

| sector | uMax - (recorded U/E) |
|---|---:|
| even | 6.1e-20 |
| odd | 6.9e-19 |

xMax likewise sits just above the recorded charge. All recorded values satisfy the ceilings (checked
exactly against both result files). But an independent enclosure, at lower precision or with different
rounding, must reproduce U/E to about 19 digits to satisfy `U_le`. The screening compared only 9
places, and at 70 digits the energy interval's relative width was 1.1e-9.

The budget does not need this. With round ceilings the loss stays below 1:

| sector | rho | uMax | xMax | loss/E |
|---|---:|---:|---:|---:|
| even | 0.51 | 0.43 | 1e-20 | 0.878 |
| odd | 0.45 | 0.39 | 1e-20 | 0.710 |

(Floating-point check of u + (sqrt x + sqrt(rho u / (1 - rho)))^2; not yet in Lean.)
Loosening changes `Receiver`, `Assembly`, `Attachment` and `TailWire`. It should be done before any
computation is sized or run.

## Update 3 (2026-11-29): entries apart from the Gamma integral

`Entries.lean` (run 46321670664) proves the prime and pole parts of every entry type, replacing the
"not proved: prime sine-sine overlaps, and every entry involving the pole" line above for those parts.
Entry identities still lack the Gamma integral:

- sine-sine off the diagonal: polarize `GammaSine.gamma_sine` (which gives the quadratic form);
- sine-pole and pole-pole: the pole function against the Gamma weight (122G section 2). Not started.

No field of `Coeffs` is discharged by this step alone: each entry identity also needs its Gamma part.

## Update 4 (2026-11-29): sine-sine entries complete

`GammaEntries.lean` (run 46322789874) proves every sine-sine entry of the form in closed form,
including the Gamma term; the off-diagonal item of Update 3 is done. Still lacking among entry
identities: the Gamma term of the pole function against a mode and against itself (122G section 2).

## Update 5 (2026-11-29): every entry formula proved

`PoleGamma.lean` (run 46325123655) proves the Gamma term against the pole function. All entry identities
listed above are now in Lean. Not yet written: assembly of the projected matrix H from the entries, and
its identification with `Wb` on the pole-projected modes used by `Coeffs`.
Open analysis: that assembly; the representation identities `cross_rep`, `high_rep`; far-tail bounds
beyond 2048.

## Update 6 (2026-11-29): sector assembly proved

`Assemble.lean` (run 46327556250) gives `B` and `C` on the sector generators in closed form and writes
`V z`, `M Q z`, `qhat q`, `f0 d` as coefficient vectors, so the assembly item of Update 5 is done.
One new computation item appears: the pole-with-pole correction contains a sum over the first 2049
frequencies.
Open analysis: the representation identities `cross_rep`, `high_rep`; far-tail bounds beyond 2048
(including whether J = 2048 can be lowered).
Open computation-side work: finite-matrix checks restated as `corrected`, `value_pos`, `U_le`,
`beta_le`; entry enclosures tied to data; the numeric runs themselves (not started, no large run
without owner approval).

## Update 7 (2026-11-29): representation identities proved

`Represent.lean` (run 46330542082) proves `cross_rep`, `high_rep` and both square-summability fields
with defined coefficients. The input of the final theorem is now `Represent.Bounds`.
Open analysis: the far-tail bounds `cross_tail` and `high_tail` (123H/123Y/123Z style estimates,
including whether J = 2048 can be lowered). The coefficient formulas those estimates start from
still need to be derived in Lean from the closed-form entries.
Open computation-side work: `Hfloor`, `corrected`, `cross_prefix`, `cross_ratio`, `low_residual`,
`value_pos`, `U_le`, `beta_le` restated as finite checks; enclosures of entries tied to data; the
numeric runs (not started, no large run without owner approval).

## Update 8 (2026-11-29 PT): cutoff screening

Screening only; details in `CR-ALP_FAR_TAIL_SCREENING.md`. J = 1536 does not fit the
present rho ceilings even with sharper constants. J about 1792 fits narrowly, but needs a
prime-tail constant (11/10) with no derivation yet. At J = 2048, using the gamma constant
4/5 on the trial side as well takes U/E from .43/.38 to .22/.20. This replaces the earlier
statement that J = 2048 is forced: it is forced by the recorded tail constants.

## Update 9 (2026-11-29 PT): far-tail bound started

`FarCoeff.lean` (run 46337957941) proves the closed form of the coefficients past 2048 and the
sine-factor bounds 4/5 (Gamma) and 4 (prime). `cross_tail` and `high_tail` remain unproved: the
moment expansion of the mode sums, the pole-function terms, and the final square-sum bound.
The coefficient formulas those estimates start from are now derived in Lean (this replaces the
corresponding sentence of Update 7).

## Update 10 (2026-11-29 PT): far-tail bound reduced to the pole terms

`FarSeries.lean` (run 46340005386) bounds both tail fields by (series norm + P)^2, where the
series norm is a finite expression in moments and P^2 bounds the square sum of the pole terms.
Open: P (123Y-style estimate), and the passage from each z to tau * Hm z. The coefficient
definitions agree numerically with the program values (floating point, j <= 600).

## Update 11 (2026-11-29 PT): pole terms bounded

`FarOsc.lean` and `FarPole.lean` (run 46346563341) prove the pole-term bound P as an explicit
expression `Pn`. Both far-tail fields are now bounded by (seriesNorm + Pn)^2 with no analytic
hypothesis left. This closes item (a) of Update 10. Open: the passage from each z to tau * Hm z;
enclosures of the constants in seriesNorm and Pn for the data; the check that they meet the
ceilings. The screening ratio .503 against .51 is a program value, not a Lean evaluation.

## Update 12 (2026-11-29 PT): far tail closed on the analytic side

`FarMatrix.lean` (run 46348315478) proves the matrix-side inequality from one condition on a
column basis, derives `Hfloor` from the same condition, and fills `high_tail`. The theorem's input
is now `FarMatrix.Reduced`. This closes the open items of Updates 10 and 11 other than numerics.
Remaining fields: `corrected`, `whiten`, `cross_prefix`, `cross_ratio`, `low_residual`,
`value_pos`, `U_le`, `beta_le`. Each concerns finitely many quantities for fixed data, but they are
not yet written as checks on enclosed numbers; no enclosure is tied to data and no data is in Lean.

## Update 13 (2026-11-29 PT): conditions written as finite checks

`Checks.lean` (run 46350052150) replaces `Reduced` by `Checks`: positive semidefiniteness of
four matrices of size 43 or 42, an exact inverse, and scalar inequalities, all built from the
entry formulas. `psd_of_cert` turns entrywise enclosures plus a factor into the matrix
conditions. Remaining: (1) enclosures in Lean of the entry values and far-tail constants for
given data; (2) the data in Lean's coordinates; (3) evaluating the checks. The size of (1) is the
cost driver: entries over 426 generators per sector and residual rows up to frequency 2048.
Nothing has been timed.

## Update 14 (2026-11-29 PT): checks evaluated on the recorded data

All conditions of `Checks` pass in both parities in a local high-precision evaluation (no interval
bounds; my own check only): cross ratio .4901 / .4182 against .51 / .45, U/E0 .218 / .199 against
.43 / .39. Details: `CR-ALP_CHECKS_EVALUATION.md`. Still open: enclosures in Lean, data in Lean
coordinates, `psd_of_cert` certificates, timing at reduced size.

## Update 15 (2026-11-29 PT): kernel timing

Small standalone run 46352811499. Extrapolation at measured rates about 12 kernel hours for both
parities (planning allowance 35); memory and data movement are the main unmeasured risk.
Details: `CR-ALP_KERNEL_TIMING.md`. No bulk computation started.

## Update 16 (2026-11-29 PT): pilot block of real entries

Run 46354629074 PASS: prime-sum factorization and entry soundness proved; 108,700 real pairs
checked and contracted. Estimate about 9 kernel hours; compiled data about 11 GB is the new
constraint. Enclosures of the per-frequency quantities remain hypotheses.
Details: `CR-ALP_PILOT_BLOCK.md`.

## Update 17 (2026-11-29 PT): layout of the entry data

Entries can be computed inside the contraction, so they need not be stored; packed numerals work for
data that must be. The 11 GB constraint of Update 16 no longer applies. Estimate about 8 kernel
hours. Details: `CR-ALP_LAYOUT_COMPARISON.md`.

## Update 18 (2026-11-30 PT): per-frequency ranges proved

Run 46407434864 PASS: `freq_sound` gives `Pilot.Boxes` for every frequency `j >= 1` whose integer
checks pass, so the enclosures of `v`, `AI`, `th` are no longer hypotheses. 33 sample frequencies are
kernel-checked, about 1.5 s each; total estimate about 6 kernel hours (extrapolation). Still open:
ranges for diagonal, pole, trial and far-tail quantities, certificates, data export, job layout, the
bulk run (needs owner approval). Details: `CR-ALP_FREQUENCY_RANGES.md`.

## Update 19 (2026-11-30 PT): diagonal entry ranges proved

Run 46411078049 PASS: `diag_sound` encloses `bE e j j` and `cE e j j` for every `j >= 1` whose integer
checks pass. About 6.5 s per frequency (33 sampled), about 1.5 h more for about 850 generators; total
estimate about 7.5 kernel hours (extrapolation). Still open: pole-sine entries (every row), pole-pole
entry, far-tail constants, certificates, data export, job layout, the bulk run (needs owner
approval). Details: `CR-ALP_FREQUENCY_RANGES.md`.

## Update 20 (2026-11-30 PT): pole-sine entry ranges proved

Run 46430901594 PASS (retry 1): `pole_sound` encloses `bE e j none` and `cE e j none` for every
`j >= 1` whose integer checks pass. About 2.6 s per frequency (33 sampled), about 1.5 h for about
2,050 row frequencies; total estimate about 9 kernel hours (extrapolation). Still open: pole-pole
entry, far-tail constants, rewiring the check to the proved ranges, certificates, data export, job
layout, the bulk run (needs owner approval). Details: `CR-ALP_FREQUENCY_RANGES.md`.

## Update 21 (2026-11-30 PT): pole-pole entry ranges proved

Run 46448190712 PASS (retry 1): `bpp_sound`, `cpp_sound`, unconditional; all four numbers evaluated
by the kernel, about 120 s once. Every entry kind of the sector matrices now has a proven range
(off-diagonal ones through the per-frequency numbers and the pilot's pair lemma). Still open:
far-tail constants, rewiring the check to the proved ranges, certificates, data export, job layout,
the bulk run (needs owner approval). Estimate about 9 kernel hours (extrapolation).

## Update 22 (2026-11-30 PT): far-tail constants, one pass per frequency, representative block

- Far-tail quantities that do not depend on certificate data have proven ranges (run 46454175141).
- All per-frequency ranges are computed in one pass and proven (run 46476767064, after three
  repairs): about 1.3 to 2.1 s per frequency depending on the machine.
- A representative block passed end to end with no hypotheses (run 46479393641), with arbitrary
  column values. Estimate about 8 kernel hours on the fastest machine type seen, perhaps 13 on the
  slowest (extrapolation, not end to end). Details: `CR-ALP_FREQUENCY_RANGES.md`.

Still open: the real contraction shapes and gram matrices, positivity certificates, data export, job
layout, the bulk run (needs owner approval).

## Update 23 (2026-11-30 PT): chunked computation with a join job

Run 46491915444 PASS (after two repairs): independent chunk jobs, then one join job proving the row
results from their compiled output. Four files at once on a runner give about 2.5 times the
throughput. Projected waiting time for frequencies and rows about 20 to 25 minutes on 20 runners
(extrapolation). The row join should be split for memory. Gram matrices and certificates are not
covered. The bulk run still needs owner approval. Details: `CR-ALP_CHUNKED_TEST.md`.

## Update 24 (2026-11-30 PT): pre-launch checks 1 and 2

Check 1: the planned computation fits `Checks`, but the block and chunk tests lacked some of its
shapes (all 1024 rows per sector, the diagonal slot, the pole function, a range for `cm j`).
Check 2: all eleven fields of `Checks` pass in both sectors in a dry run outside Lean on the real
data; the smallest margin is the even cross ratio, .4914 against .51. Neither is a Lean proof.
Details: `CR-ALP_LAUNCH_CHECKS_1_2.md`. Review brief rewritten: `CR-ALP_REVIEW_BRIEF_2.md` (no
review has been started). The bulk run still needs owner approval.

## Update 25 (2026-11-30 PT): independent review II

An outside review found no fatal defect in what it inspected and withheld admission; it did not
compile Lean or reproduce numbers. Added to the open items: a compiled complex-carrier statement
composed with the two `Checks`, and a build without cached weil-lab outputs. Record:
`custody/cr-alp-independent-review-II/`.

## Update 26 (2026-11-30 PT): certificate checker (check 3, first part)

Run 46502946980 PASS (custody `custody/cr-alp-cert/CT001-run-46502946980-attempt-1`; the first run,
46502095733, stopped before Lean because the runner lacked numpy for the data export).

Proved in Lean (`formalization/cr-alp/cert/CertSound.lean`, standard axioms only):
- `certOk_sound`: a passing integer certificate, with an enclosure of the symmetrised matrix times a
  positive constant, gives `Psd`.
- `inv_of_basis`: `psd_basis` makes `W` invertible, so `Wi` can be taken as `W⁻¹`.
- `complex_from_checks`: CONDITIONAL on the two `Checks`, the inequality on the complex carrier.

Kernel test (`decide +kernel`): the four certificates of each sector, each with a rejected control,
compile in 106 s (even) and 98 s (odd), peak about 3.6 GB.

NOT proved: that the integer matrices tested enclose the matrices in `Checks`. They were computed
outside Lean from the exported data (hashes as before; numpy 2.5.5, Python 3.14.4 on the runner).
Still open in check 3: row assembly, Gram and prefix sums, far tail, export and construction of the
two `Checks`.

## Update 27 (2026-11-30 PT): row assembly (check 3, second part)

Run 46509905863 PASS after one compile repair (custody `custody/cr-alp-rows/`, files
`formalization/cr-alp/rows/`). Proved in Lean, standard axioms only:
- `RowIdentities`: the entries `Emat`, `resid`, `E0`, `zent`, `eent` of `Checks` equal explicit
  finite expressions in the entry functions.
- `RowSound`: enclosed inputs give enclosed rows (`kap`, correction rows including the bank
  diagonal, low-mode response rows, pole rows, tail coefficients), and the missing range for the pole
  coefficient `cm j` (`cm_sound`).

No row has been evaluated on data with this code yet. Still open in check 3: Gram and prefix sums,
the far tail, export and construction of the two `Checks`.

## Update 28 (2026-11-30 PT): Gram and prefix sums, final entries (check 3, third part)

Run 46516329057 PASS after one compile repair (custody `custody/cr-alp-rows/SM001-run-46516329057-attempt-1`).
The first run (46513144081) failed in one proof step that made the compiler expand the 2049-term sum;
the step was replaced, with no change to any statement or number. Proved in Lean, standard axioms only
(`SumSound`, 7 audited declarations): enclosed rows give enclosed
- correction-form matrices between the columns and the trial (`cmat_sound`);
- the tail Gram matrix `Gp` and the weighted prefix sum in `U_le` (`gram_sound`, `prefix_sound`),
  for any list that contains each tail frequency below 2049 exactly once, with the inverse weights
  taken from the proved `Dcap` table (`wt_enc`);
- the entries of `Emat`, `resid` and `E0` (`emat_sound`, `resid_sound`, `e0_sound`).

No row or sum has been evaluated on data with this code yet. Not yet written: the step from these
boxes to the matrices handed to the certificate checker. Still open in check 3: that step, the far
tail, export and construction of the two `Checks`.

## Update 29 (2026-11-30 PT): far tail (check 3, fourth part)

Run 46522644026 PASS after one compile repair (custody `custody/cr-alp-rows/FR001-run-46522644026-attempt-1`,
files `formalization/cr-alp/far/`). The first run (46520307272) failed on an ambiguous name and two
proof steps; no statement or number changed. Proved in Lean, standard axioms only (`FarBoxSound`,
9 audited declarations):
- square roots may be supplied as data and are checked (`sqOk_sound`);
- enclosed coefficients give enclosed moment charges and `H0` for one column or for the trial
  (`modeD_sound`, `farCol_sound`), and an enclosed pole entry (`qp_sound`, `pn_sound`);
- the coefficient vectors of a basis column and of the trial in the form the code uses
  (`xV_val`, `neg_yq`);
- over all columns, boxes for `tauT` and `tT` of `Checks` with order 32 (`tau_sound`, `tt_sound`).

The far-tail code has not been evaluated on data. Still open in check 3: the step from boxes to the
certificate matrices, the final inequalities, the data export and the construction of the two `Checks`.

## Update 30 (2026-11-30 PT): join from boxes to `Checks` (check 3, fifth part)

Run 46526187294 PASS on the first compile (custody `custody/cr-alp-rows/JN001-run-46526187294-attempt-1`,
files `formalization/cr-alp/join/`). Proved in Lean, standard axioms only (`JoinSound`, 9 audited):
- boxes around a matrix plus a passing integer certificate give `Psd`, including the residual
  condition on the 10^-160 grid (`psd_of_boxes`, `residual_psd`, `corrected_psd`, `basis_psd`,
  `prefix_psd`);
- the four final inequalities as Boolean tests on boxes (`cross_le`, `pos_of`, `u_le`, `beta_le_of`);
- `checks_of_boxes`: integer data, boxes that enclose `Emat`, `Gp`, `resid`, `E0`, the prefix sum,
  `tauT` and `tT`, and one passing Boolean (`sectorOk`) give `Checks` for the sector, with order 32,
  `xMax = 1/10^20`, and `rho`, `uMax` in hundredths.

`checks_of_boxes` takes the enclosures as a hypothesis (`Enclosed`). Still open in check 3:
- the driver that runs the frequency, row, sum and far-tail code on a sector's data, split into
  chunks, and proves `Enclosed` for its output;
- the data export as Lean literals;
- a test of the row, sum, far-tail and join code on real data in the kernel. None has been run.

## Update 31 (2026-11-30 PT): temporary ALP work transfer; driver input stage

The owner temporarily transferred ALP work rights to this session. Branch head before work was
`c79230c7bc4e0a235934aaefb61874077f424f99`, with no workflow running. Added
`formalization/cr-alp/driver/driver_gen.py` at commit `f8febdf597be68c929a9d1dbf479dcc3fa1bfced`.
It validates the frozen 10^-80 sector input shape, exports bounded Lean literals, enumerates all
1024 mode rows and one pole row per sector, and, on an explicitly selected slice, emits
`allCheck` frequency tests and `sameRow` response/correction contractions. It refuses full
`--compute` to avoid accidentally starting the large run. No generated inputs or traces were
committed. Synthetic even/odd low-row and first bank-diagonal-row generation passed locally;
there is no Lean compiler in this session's workspace, so **none of the generated Lean modules
has compiled**.

This is *partial check 3 work*, not a completed driver: frequency/row checks still need soundness
links to the actual `Enclosed` quantities, including the bank diagonal and pole rows; the sums
and far tail must be computed on the real data; the complete join must pass in the Lean kernel.
No real-data run or workflow was started and no claim level changed. The bulk authorization
remains outstanding.
