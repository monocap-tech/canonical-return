# CR-ALP formalization checklist

Written 2026-11-28 (PT). This tracks the Lean work required by RETIREMENT_GATE.md. It does not change any claim level or admit any theorem.
Mathematical obligations are tracked in research/CR-ALP-122_FIXED_COLLAR_TRANSFER_LEDGER.md and the later 123 records.

## Where the mathematics stands (classical route, separate from Lean)

- 123AT: direct numerical certificates pass in both sectors; analytic acceptance review left open.
- 123AU and 123AV: that review was carried out by the same investigation. 123AV disposition: local classical proof assembly complete, ready for terminal admission review.
- 123AW (custody/regroup-001-cr-alp/W02_TERMINAL_ADMISSION_HANDOFF.md): fixed-collar theorem candidate handed off, a=11/10, full logarithmic form domain.
- Independent terminal admission: NOT granted. No decision was found on this branch, main or governance/regroup-001.
- Receiving-side review (added 2026-11-28 PT): weil-lab branch governance/regroup-002-cr-alp-review, verification/regroup_002/CR_ALP_123AU_AW_INDEPENDENT_REVIEW.md (listed there at commit 87c735c910a495dd3c1c1be747d0db3abd168796). Disposition: conditional acceptance of the reviewed analytic architecture, no new obstruction in the reviewed portions, NO terminal admission, no global transfer. It is bounded, not exhaustive.
- That review could not read the AP3 and AQ2 result.json files. They are present and intact at the reviewed pin b2bf47751c886026f0a07b77f0c8c5046998f2de (AP3 blob 87af65fd9bb57ef6ecc2ad2276635a6ab4ad9508, 3389420 bytes; AQ2 blob beb5ae38d812634ca4deab6cbb5210719e3bde53, 27400689 bytes; both match their SHA256SUMS). GitHub's contents API returns empty content above 1 MB; use git or the git/blobs API.
- No native Lean positivity theorem. No arbitrary-support, global Weil or RH claim.

## IMPORTANT: which computation feeds the terminal candidate (found 2026-11-29 PT)

The 595 trigonometric pairs, 85 arctangents, 85 logarithms, 85 finite Euler-Maclaurin expressions and 259 digamma/trigamma enclosures recorded below follow the ORIGINAL 046 program: shift 512, frequencies j=1..85.
The 123AW candidate rests on 123AP3 and 123AQ2. Their matrices (the 43/42 witness matrices of gate item 2) are built by `namespace()` in src/audits/cr_alp_123ap3_high_precision_replay.py, which reruns the 046 formulas with shift 768 and frequencies j=1..2048. 046 enters there as a source of formulas, the low index list and overlap checks.
- Reusable: the remainder bound (any argument with positive real part), the series identities (any frequency), and the enclosures for j<=85, which are enclosures of the same real numbers.
- Not covered in Lean: any per-frequency value for j=86..2048, and the 123AP3/AQ2 interval assembly.
- Rough cost of j=86..2048 by the present method: about 15 runner-minutes per frequency, about 30,000 runner-minutes. Not started; needs an owner decision.

## Conditional assembly theorem (added 2026-11-29 PT)

`CRALP.Assembly.fixed_collar_conditional` (formalization/cr-alp/Assembly.lean): coercivity of the literal form on the log domain, REAL functions, assuming every field of `CRALP.Assembly.Unproven`. It is not gate item 5 and admits nothing.

- NATIVE_CONDITIONAL_ASSEMBLY_PASS; Actions run 46263348693, attempt 1; 11 audited declarations, axioms propext, Classical.choice, Quot.sound. Custody: custody/cr-alp-assembly/. Read back by the producing session only.
- Proved without analytic input: the programs' loss expression follows from four inequalities per sector and matches `Receiver.lean`; sector coercivity and the two-pole completion need no completeness, Riesz representer or operator inverse.
- Still hypotheses: the analytic facts (see bulk/T001_REDTEAM.md, split into routine and substantive). They sit one level above entry identities and enclosures.
- Gaps at T001: complex functions; the Garding bound on the full domain; no Lean proof that `Wlit` equals weil-lab `literatureRHS`. All three are addressed by the RETURN coverage bridge below.
- Reviewer brief: research/CR-ALP_REVIEW_BRIEF.md.

## RETURN coverage bridge (added 2026-11-29 PT)

`formalization/cr-alp/ReturnBridge.lean`, run 46286067338, 7 audited declarations, standard axioms; pinned to weil-lab 5a9e4d57. Strict positivity of `Wlit` on nonzero real functions of `Dom` implies the full-domain coercivity. It proves no positivity, no parity split, and does not construct `Unproven.D` or `B`. Record: research/CR-ALP_RETURN_COVERAGE.md. Self-readback only; not gate item 5.

## Attachment complete, sector inputs remain (added 2026-11-29 PT)

`formalization/cr-alp/Attachment.lean`, run 46287035661, 10 audited declarations (17 with the bridge), standard axioms; custody/cr-alp-return-bridge/T002-run-46287035661-attempt-1/.

- `CRALP.Attachment.fixed_collar_from_sectors`: full-domain coercivity for real f from the two `SectorInput`s alone (`CRALP.Attachment.Sectors`). No D, B, parity or Garding hypothesis. Complex f follows from it through `ReturnBridge.carrier_coercive_of_real_positivity`; that composite is not stated as one theorem.
- Proved: D is a submodule; B is the polarized form, symmetric, B f f = `Wlit f`; even/odd split with `Wlit` additive; sine modes and pole functions lie in D.
- `frame_exists`, `both_frames`: the moment, frame, tail and kernel fields of `SectorInput` can be supplied. `Assembly.lean` is unchanged and still lists them.
- Still unproven inside each sector: M, C, Hm, f0, qhat, U, beta and their properties (comparator, split, floors, corrected, cross, residuals, value and ceilings).
- Self-readback only; not gate item 5. Supersedes the "not covered" items on the split, D and B in research/CR-ALP_RETURN_COVERAGE.md.

## Prime-term bound (added 2026-11-29 PT)

`CRALP.PrimeNorm.prime_term_bound` (run 46288734188, custody/cr-alp-prime-norm/): for f in L2
vanishing outside [-11/10, 11/10], the prime term of the literal form is at most 21/8 times the
squared norm. 44-cell weighted Schur test; the finite check is `row_certificate` (kernel).
This is the prime half of the comparator and tail floor. The Gamma half (Dcap bands, pole
boundary penalty) is not proved in Lean. Numerical stress test of the full comparison:
research/CR-ALP_COMPARATOR_STRESS.md (numerics, not proof). Self-readback only.

## Gamma term on sine modes (added 2026-11-29 PT)

`CRALP.GammaSine.gamma_sine` (run 46291059800, custody/cr-alp-gamma-sine/): for q a finite
combination of sine modes j >= 1 of one parity (epsilon = (-1)^j), with v_j = j pi/(2a):
(1/2pi) int |FT q|^2 gammaBracket = sum c_j^2 gammaBracket(v_j)
- sum_m (2/a)(1 - epsilon exp(-2a beta_m)) (sum_j c_j v_j/(beta_m^2+v_j^2))^2, beta_m = 2m+1/2.
The integrand is integrable and the boundary series is summable. Also proved: Parseval for q
(`normSq_q`, `plancherel`). Stated for `CRALP.GammaSine.q`, built from Assembly's `mode`.
Not proved: lower bounds for the right side, passage to infinite combinations. Self-readback only.

## Boundary bound (added 2026-11-29 PT)

`CRALP.Boundary.boundary_bound` (run 46292450306, custody/cr-alp-boundary/): for a one-parity
sine combination with all j >= 86 and vanishing pole moment, and any split points B_j >= 64,
the boundary series is at most sum_j c_j^2 tf(v_j)^2 pen(v_j, B_j). pen and tf are the
expressions of CR-ALP-066/068, with the same constants (S0, C, Imax, alpha, tail term).
`pole_null`: Assembly's pole moment zero gives the centred condition (even sector odd j, odd
sector even j). `gamma_lower`: Gamma term >= sum c_j^2 (gammaBracket(v_j) - tf^2 pen).
Not proved: lower bound for gammaBracket(v_j), band values, infinite combinations.
Self-readback only.

## Comparison inequality on finite combinations (added 2026-11-29 PT)

Run 46300814769 (T005), custody/cr-alp-comparator/. Standard axioms only. Comparator.lean is
written by generate_comparator.py from Comparator.template.lean and the CR-ALP-068 band file;
the CI regenerates it and requires an identical file.
`gamma_weight_lower`: gammaBracket r >= log r - 369/200 - 2/r for r >= 120 (1/200 stronger
than the 37/20 the records use).
`dcap_le`: for every j >= 86, Dcap j <= gammaBracket(v_j) - tf(v_j)^2 pen(v_j, B) for a split
B >= 64. Dcap is the 123AQ2 weight: min(cap, floor at 1e-9 of the 068 gamma_lower), cap =
555992307/125000000 from band 2049 on. 114 bands below 2049 plus one check for all larger j.
`dcap_floor`: Dcap j >= 72/25.
`comparison`: for finite one-parity sine combinations q with all j >= 86 and vanishing pole
moment, sum c_j^2 Dcap j - (prime term of q) <= Wlit(q), and (51/200) normSq q <= that same
comparison value.
Not proved: the same for infinite combinations (the whole tail in the log domain), hence the
SectorInput fields C, Cfloor, comparator. Self-readback only.
Run history: T001, T002 stopped on a wrong audit count for PrimeNorm in the new CI script
(stopped and asked the owner after the repeat); T003, T004 Lean errors; T005 pass.

## Comparison inequality on the whole tail (added 2026-11-29 PT)

TailCore.lean: run 46302067579, custody/cr-alp-tail/. TailWire.lean: run 46303017385,
custody/cr-alp-tail-wire/ (12 modules, 68 named declarations, standard axioms only, weil-lab
5a9e4d57).
`sine_parseval`: the squared sine coefficients of a window function sum to its squared norm.
`gamma_tail` / `tail_comparison`: for every tail element of either parity, sum_j Dcap_j f_j^2
minus the prime term is at most Wlit and at least (51/200) normSq. Method: each truncation of
the Gamma symbol series is a bounded weight, so it passes from pole-null finite sine sums to
the limit in L2; then the truncation goes to infinity. No density in the log norm is used.
`plan`, `tailFn`: Plancherel and Gamma integrability on the log domain discharge the core
hypotheses.
`C_bounds`: the comparison form C(f,g) = sum_j Dcap_j f_j g_j - (prime form) has the floor and
the comparator property on both parity tails.
`fixed_collar_from_rest`: the final statement, conditional on `Rest` for each parity: the
`SectorInput` fields without C, Csymm, Cfloor, comparator (30 of 34 fields remain).
Not proved: anything in `Rest` beyond what `frame_exists` already supplies for m, V, T.
Self-readback only. No admission.
Run history: TailCore T001 had four local errors in sine_parseval, T002 passed. TailWire T001
had one type-name error, T002 passed.

## Rounded ceilings and short sector fields (added 2026-11-29 PT)

`CRALP.Short.fixed_collar_from_core` (formalization/cr-alp/Short.lean): full-domain coercivity for real f
conditional on `Core` for each parity. Run 46310239871, NATIVE_TAIL_WIRE_PASS, 13 modules, 76 declarations,
axioms propext, Classical.choice, Quot.sound, weil-lab 5a9e4d57; custody/cr-alp-tail-wire/T007-run-46310239871-attempt-1/.

- Ceilings are now rho 51/100 (even), 45/100 (odd); uMax 43/100, 39/100; xMax 10^-20. `Assembly`, `Attachment`
  and `TailWire` changed in place; `Receiver` unchanged (it keeps the records' finer arithmetic). Runs above that
  quote the finer ceilings refer to the earlier sources.
- Proved: the response lies in the tail, the trial lies in the tail, the pole trial has moment one, the splitting,
  the frame bound; sine modes are orthonormal; the pole function is not a combination of the low modes.
- `Core` (16 fields per sector): coefficients Q, q, d, matrix Hm, ceilings U and beta; two sign facts; Hfloor,
  corrected, cross, high_residual, low_residual, value_pos, U_le, beta_le. None of the eight is proved.
- Q and Hm are in Lean's coordinates (pole-projected modes). The change of coordinates from the records' frame
  is not written.
- Compile attempts T003-T006 failed (recorded under custody/cr-alp-tail-wire/).
- Self-readback only; not gate item 5.

## Tail inequalities reduced to coefficients (added 2026-11-29 PT)

`CRALP.Reduce.fixed_collar_from_coeffs` (formalization/cr-alp/Reduce.lean): full-domain coercivity for real f
conditional on `Coeffs` for each parity. Run 46316399736, NATIVE_TAIL_WIRE_PASS, 14 modules, 81 declarations,
standard axioms; custody/cr-alp-tail-wire/T009-run-46316399736-attempt-1/. (T008 failed on a missing type
annotation; no statement changed.)

- Proved: for every r in a parity space, C r r >= sum_j (Dcap_j - 21/8) r_j^2; weighted Cauchy-Schwarz for series;
  for j >= 2049 the weight is exactly 227867307/125000000 (the records' dc).
- `cross` is replaced by: coefficients Z with a representation of B(Vz,r) - C(Mz,r) on the tail; a prefix bound
  (j < 2049) by p Hm; a bound on the coefficients beyond by tau Hm; p + tau/dc <= rho.
- `high_residual` is replaced by: coefficients e with a representation of B(f0,r) + C(qhat,r); a bound t on the
  coefficients beyond 2048. U is now the prefix sum plus t/dc.
- Not proved: both representations, both far-tail bounds, both prefix bounds, and Hfloor, corrected,
  low_residual, value_pos, beta_le.
- Local check outside Lean: recorded AP3/AQ2 values fit the new numeric conditions (p + tau/dc = 0.50289,
  0.43372; prefix plus tail within uMax). This is arithmetic on stored fields, not a check of the representations.
- Self-readback only; not gate item 5.

## Entry formulas apart from the Gamma integral (added 2026-11-29 PT)

`Entries.lean`, run 46321670664 (T013) PASS; custody/cr-alp-tail-wire/T013-run-46321670664-attempt-1.
15 modules, 95 declarations, standard axioms only.

- Prime overlaps in closed form: two modes of one parity (`overlap_ne`, `overlap_diag`), mode with
  pole function (`overlap_pole`), pole function with itself (`overlap_pole_pole`).
- Prime sum reduces to n in {2,3,4,5,7,8,9} for any two functions of D (`prime_sum`), with weights
  log p (`weights`); the four assembled prime terms (`prime_modes_ne`, `prime_modes_diag`,
  `prime_mode_pole`, `prime_pole_pole`).
- Pole moments c_j (`pole_moment`), pole norm (`pole_mass`), pole term of the form on one parity
  (`pole_term`: 2 s (moment f)(moment g)).
- Compared by reading with `src/audits/cr_alp_046_full_finite.py`: c_j, mode-mode and mode-pole
  prime terms agree. The pole-pole terms were not compared with the program.
- Not covered: every Gamma-integral entry.
- Compile repairs, no statement or number changed: T010, T011 failed on proof steps; T012 passed;
  T013 added the four assembled theorems.

## Sine-sine entries including the Gamma term (added 2026-11-29 PT)

`GammaEntries.lean`, run 46322789874 (T014) PASS on the first run;
custody/cr-alp-tail-wire/T014-run-46322789874-attempt-1. 16 modules, 100 declarations, standard
axioms only.

- `gamma_ne`: Gamma term between two distinct modes of one parity, by polarising `gamma_sine`.
- `gamma_diag`: Gamma term of one mode.
- `form_ne`, `form_diag`: `Wb (mode i) (mode j)` in closed form, pole term included. The part without
  the pole term `2 s c_i c_j` has the shape of `Hss` in `src/audits/cr_alp_046_full_finite.py`,
  with R, R2 as digamma expressions and E, E2 as the exponentially weighted series.
- Gamma formulas also compared with direct numerical integration outside Lean (8 index pairs,
  differences at most 3e-9, the size of the quadrature cutoff).
- Not covered: Gamma term against the pole function (sine-pole, pole-pole); enclosures of E, E2.

## Gamma term against the pole function; all entries (added 2026-11-29 PT)

`PoleGamma.lean`, run 46325123655 (T017) PASS; custody/cr-alp-tail-wire/T017-run-46325123655-attempt-1.
17 modules, 107 declarations, standard axioms only.

- `gamma_general`: Gamma term of any integrable function from its resolvent forms.
- `gamma_mode_pole`, `gamma_pole_pole`: shapes of `Hb` and `Hbb` in the 046 program, with
  beta = 1/2 treated separately (`resP_half`).
- `form_mode_pole`, `form_pole_pole`: the form against the pole function, pole and prime terms included.
- With `GammaEntries` and `Entries`, every entry of `Wb` on modes of one parity and the pole function
  is proved in closed form. The pole term `2 s (moment)(moment)` is carried explicitly. The rest was
  compared with the program by reading (sine-sine, sine-pole, `jtail`, `kk`, constants S1, S2, S4).
  The pole-pole prime sum is stated through sinh and cosh; its equality with the program's `Pbb`
  was not checked.
- Gamma formulas also compared with direct numerical integration outside Lean (largest difference 3e-8,
  at the size of the quadrature error).
- Not covered: enclosures of the E, E2, EC and gpp series (only the tail bound `resolvent_tail`
  exists); assembly of the projected matrix H from these entries.
- Compile repairs, no statement or number changed: T015, T016 failed on proof steps.

## Assembly of the sector matrices (added 2026-11-29 PT)

`Assemble.lean`, run 46327556250 (T020) PASS; custody/cr-alp-tail-wire/T020-run-46327556250-attempt-1.
18 modules, standard axioms only. Source commit 688e844, evidence commit 7cd4d13.

- `B_entry`, `C_entry`: the form `Wb` and the tail correction `Cf` on every pair of generators
  (sine modes of the sector parity, pole function), in closed form.
- The correction of the pole with itself has an infinite capped sum. By Parseval and the constant
  weight from frequency 2049 it equals (21/8+dc)·mass plus a sum over the first 2049 frequencies
  (`cPP`). It was not compared with any program output.
- `B_comb`, `C_comb`: both forms on any two combinations of the generators of a sector, as finite
  double sums of these entries.
- `V_eq`, `qhat_eq`, `M_eq`, `f0_eq`: coefficient vectors of the four fields that `Reduce.Coeffs` uses.
- Not covered: the `Coeffs` fields are still stated through `B` and `C`; no theorem yet turns a
  finite numeric matrix check into `corrected`, `value_pos`, `U_le` or `beta_le`; no enclosures of
  the entries (series E, E2, EC, gpp, digamma values) tied to data; no numeric run.
- Compile repairs, no statement or number changed: T018, T019 failed on one parity step
  (retries 1 and 2 of 3).

## Representation identities (added 2026-11-29 PT)

`Represent.lean`, run 46330542082 (T022) PASS; custody/cr-alp-tail-wire/T022-run-46330542082-attempt-1.
19 modules, 125 declarations, standard axioms only. Source commit 278678b, evidence commit f9c7a81.

- `rep`: a linear functional on the domain bounded in the L2 norm is the series of its values on the
  sine modes times the sine coefficients, and those values are square summable.
- Applied to `R(g,·)` (the form without its pole term) for sine modes and the pole function
  (`reg_mode`, `reg_pole`: Gamma weight times transform is square integrable), hence for every sector
  field; and to the tail correction `C(g,·)` for every g in the domain.
- `cross_rep`, `high_rep`: the two identities on all pole-null tail elements, with coefficients
  defined as `Zc`, `ec'`. A free multiple (`lam`, `mu`) of the pole coefficients is allowed, which
  covers the records' choice of projection. Coefficients vanish at low modes and wrong parity.
- `cross_summable`, `high_summable`: proved for those coefficients.
- `R_entry`, `C_value`: the values on generators in closed form.
- `fixed_collar_from_bounds`: the final theorem conditional on `Bounds` for each parity; `Bounds` is
  `Coeffs` without `Z`, `e`, the two identities and the two summability fields.
- Agreement of `ec'` with the raw coefficient formula of 123H is by reading of its structure only;
  not checked term by term or numerically. The closed form of `ec'` and `Zc` for the combined fields
  is not written out.
- Compile repairs, no statement or number changed: T021 failed on two proof steps (retry 1 of 3).

## Far-tail bound, first piece (added 2026-11-29 PT)

`FarCoeff.lean`, run 46337957941 (T023) PASS; custody/cr-alp-tail-wire/T023-run-46337957941-attempt-1.
Cutoff stays 2049; sine-factor constants 4/5 (Gamma) and 4 (prime) on both sides.

- [x] `abs_AG_le`: |AG_j| <= 4/5 for j >= 2049.
- [x] `abs_th_le`: |th_j| <= 4 for all j.
- [x] `coef_far`: closed form of the combined coefficient past the cutoff (the split of record
  123H section 1, compared by reading, not numerically). The multiple of the pole coefficients
  stays free.
- [x] `freq_even`, `freq_odd`: all generator frequencies are below 2049.
- [x] Expansion of the three mode sums in moments, with remainder (see next section).
- [ ] Bounds for the pole-function terms (record 123Y: sums with oscillating prime phases).
- [ ] The square-sum bound for `cross_tail` and `high_tail` in finitely computable form
  (reduced to moments plus the pole terms; see next section).

## Far-tail bound, second piece (added 2026-11-29 PT)

`FarSeries.lean`, run 46340005386 (T026) PASS; custody/cr-alp-tail-wire/T026-run-46340005386-attempt-1.
Two proof-only repairs (T024 and T025 failed; no statement or number changed).

- [x] `coef_split`: past the cutoff, coefficient = pole terms + series part, with the series part
  bounded by finitely many moments (centred as in the programs) and a remainder.
- [x] `sum_v`: square sums of inverse powers of v over one parity.
- [x] `high_tail_of`, `cross_tail_of`: the tail field is at most (series norm + P)^2, given only
  that the pole terms have square sum at most P^2.
- [ ] A bound P for the pole terms (record 123Y).
- [ ] For the matrix side: turning the bound at each vector z into tau * Hm z by finite
  quadratic-form checks.
- Numeric comparison (floating point, not proof): the definitions behind AI, cm, the pole Gamma
  entry and the pole prime entry agree with the 046/123AQ2 program values to 1e-12 or better for
  j <= 600; research/CR-ALP_far_coeff_check.py.

## Lean gate items

| Gate item | Standing | Evidence |
|---|---|---|
| 1 Scalar Schur and inverse budget | PASS; physical bounds are explicit hypotheses | custody/cr-alp-lean-01-native-receiver |
| 2 Six 43/42 witness matrices | Matrix soundness and 10,839 entries PASS; full clause coverage not rechecked here; no physical attachment | custody/cr-alp-lean-02ar2-matrix-soundness, cr-alp-lean-02b2-complete-matrices/run-46092426583-attempt-1 |
| 3 Analysis bridge: guards, elementary series, log 2, pi, prime logs, log pi | Scoped component PASS | custody/cr-alp-lean-03a-*, 03b1-*, 03b2a-*, 03b2b1-*, 03b2b2a-*, 03b2b2b1-* |
| 3 Original 046 sine/cosine table, j=1..85, n in {2,3,4,5,7,8,9} | PASS, 595/595 pairs (below) | custody/cr-alp-bulk-trig |
| 3 One aggregate table theorem, joined to item 2 | OPEN | none |
| 3 Shifted arctangent, j=1..85 | PASS, 85/85 (below) | custody/cr-alp-bulk-atan |
| 3 Shifted logarithm lr, j=1..85 | PASS, 85/85 (below) | custody/cr-alp-bulk-log |
| 3 Finite Euler-Maclaurin expression in psi_pair(1/4, nu_j/2), j=1..85 | PASS, 85/85 (below); finite expression only | custody/cr-alp-bulk-psi |
| 3 Finite expression of psi_pair at the real arguments 1/4, 1, 5/4, 3/2; B_2..B_180 = Mathlib bernoulli | PASS (below) | custody/cr-alp-psi-real |
| 3 The 10^-290 remainder bound; the program's psi_pair values used by 046 enclose digamma and trigamma | PASS (below) | custody/cr-alp-digamma |
| 3 Series identities for R, R2, Gamma symbol, S1, S2, S4, 256-row tail | PASS (below) | custody/cr-alp-coefficient |
| 3 Matrix-entry formulas equal to the Weil form | PASS (Entries, GammaEntries, PoleGamma, 2026-11-29); sector assembly proved (Assemble, 2026-11-29); entry enclosures not tied to data | custody/cr-alp-tail-wire |
| 3 Gamma lower bound, band values, prime norm, infinite-tail comparator | PASS (2026-11-29) | custody/cr-alp-tail-wire |
| 4 Infinite-dimensional Schur, two-pole completion, form attachment | Assembled in Lean, conditional on `Represent.Bounds`: representation identities proved; prefix bounds, far-tail bounds (coefficient form and sine constants done) and computation fields open | Short, Reduce, Represent, FarCoeff |
| 5 Final named theorem, axiom audit, pins | OPEN; conditional form only (`Represent.fixed_collar_from_bounds`) | none |
| Independent terminal admission | OPEN | 123AW awaits review |

## 595-pair record

Theorems, for each pair (J = three-digit j): `CRALP.BulkTrig.J<J>N<n>.sinActual` and `.cosActual`, stating
`Encl Sin.out (Real.sin (j*(Real.pi/(11/5))*Real.log n))` and the cosine analogue, on the 10^340 integer grid.
That each output box equals the original 046 program's table entry is checked outside Lean (generator assertions).

| | B001 | B002 |
|---|---|---|
| j range | 1..6 | 7..85 |
| Pairs passed | 42/42 | 553/553 |
| Shards | 3 | 16 |
| Actions run (attempt 1) | 46196995982 | 46199444787 |
| Source commit | 7c274151fdcabb94fc67d6ad07f6b0347d2df837 | 0800f16174e509004a28add9be1a4ac261149b0e |
| Evidence commit | 5dea2cb713f0476168dde6b8079103779004f7c5 | af2d96abf42f9293b73da480b2cb232981e3f4d4 |
| receipts.json SHA256 | 1bfbb15fd0ce13aa0982bc64d8f2cbf3a6d73f4f0faf5e5e4223da05611977ff | 4a17b9d08bd43d75aadc8e054ca0e17d74140bc88cf71073378f97ad51d375f4 |
| SHA256SUMS SHA256 | 7a669208971b0a11f6c6e42cc84c1b09ea837b03ff225ce1b246b8bece61fa4e | ad7cac7f2db9bfcb198826b11245fe02a2d0f23d69fc4fae7de3722e27ba15a2 |
| generated.sha256 SHA256 | 600661fa982bd9819ddb60097729eda2207fbec7a56540107ca311349908758e | 84fd9d434fdf9b7c15ff1e87a1ff635290f8bb858badebb5ef67e0d1c78d57b9 |

Custody directories: custody/cr-alp-bulk-trig/B001-run-46196995982-attempt-1 and custody/cr-alp-bulk-trig/B002-run-46199444787-attempt-1.

Pins: 046 generator blob 554e7ab54da4545987d89aa660a4abe6c951cb63; BulkTrigReceiver.lean blob 969b397da8b6aeb0828a53d435d930381e9a5464;
generate_bulk_trig.py blob f0c8512cc58fdc248f61c0e7f6630edbb030c711; leanprover/lean4:v4.34.0; mathlib 5ed2965256430c3649e86755f9576b54eca72435.
Remaining dependency blobs are listed in each directory's .inputs file.

Axioms reported for the pair theorems: propext, Classical.choice, Quot.sound.

Custody is compact: generated Lean sources and series traces are not in git. They are reproduced from the pinned generator and inputs and compared with generated.sha256.

Review level: the saved evidence was read back by the session that produced it. No independent party has replayed or reviewed it.

## 85 shifted arctangent record (added 2026-11-28 PT)

Theorems `CRALP.BulkAtan.J<J>.atanActual`: `Encl out (Real.arctan ((j*(Real.pi/(11/5))/2)/(2049/4)))`, j=1..85, on the 10^340 grid.
This is the arctangent taken in psi_pair(1/4, nu_j/2) of the original 046 program. Equality of each box with the program's value is checked outside Lean.

- NATIVE_BULK_ATAN_PASS 85/85, 5 shards; Actions run 46217564676, attempt 1.
- Source commit a922a1720f6ba5ef55d8da7c1c7ccdb22dae5ed6; evidence commit 9abe1712edaed34608fb40653b95de3326f75a92.
- Custody: custody/cr-alp-bulk-atan/A001-run-46217564676-attempt-1 (114 files verified against SHA256SUMS).
- receipts.json SHA256 20ea53877356c8a53ac877c59ea824312c2e74c5c32bacd684b6fb085fe104a3
- SHA256SUMS SHA256 34f9a3f9aae2943db1bbbb2c32de0023d49679fe1f45480010c7d7957b53a4cf
- generated.sha256 SHA256 1d52556c53d60c700a409ec6fc23dda6ac52cf49db6d5c83ed32111f01b1c480
- BulkAtanReceiver.lean blob 98fef84859cd745c08f3060bee93805d2945b2d4; generate_bulk_atan.py blob 0b029fdca9bca4f09d34afb5e4e910ecc6b2ae3d; other pins in the custody A001.inputs.
- Axioms: propext, Classical.choice, Quot.sound. Compact custody; read back by the producing session only.
- Not covered: the logarithm, Euler-Maclaurin terms and shift sums of psi_pair, its remainder bound, or any aggregate theorem.

## 85 shifted logarithm record (added 2026-11-28 PT)

Theorems `CRALP.BulkLog.J<J>.logActual`: `Encl out (Real.log ((2049/4)^2+((j*(Real.pi/(11/5)))/2)^2)/2)`, j=1..85, on the 10^340 grid.
This is lr in psi_pair(1/4, nu_j/2) of the original 046 program. Equality of each box with the program's value is checked outside Lean.

- NATIVE_BULK_LOG_PASS 85/85, 5 shards; Actions run 46220141099, attempt 1.
- Source commit 2fd482f898e7ff8ce00f728334680a387ec7b64a; evidence commit 006f14a735d215fa61abbdd7655d7779e64d80c7.
- Custody: custody/cr-alp-bulk-log/L001-run-46220141099-attempt-1 (119 files verified against SHA256SUMS).
- receipts.json SHA256 ba6179630b05e8750fe41e381d5e817b03c93d0abd2d239d36b36593c3ebe97c
- SHA256SUMS SHA256 ab06b1c664cb5aef151b188f471c48e1c1534e025fc3b4377504740453119c6b
- generated.sha256 SHA256 20d99cceb50ff8fccc4aabdd1ae2a76f77076eb8447c02541d577061a9026464
- BulkLogReceiver.lean blob 7e6c326817f50bd27541bd7fd92781f099950581; generate_bulk_log.py blob aeab9aed53e2501ac3ff3c0c0ab6506396fd4ed4; other pins in the custody L001.inputs.
- Axioms: propext, Classical.choice, Quot.sound. Compact custody; read back by the producing session only.
- Not covered: Bernoulli correction terms, 512-term shift sums, remainder bound of psi_pair, or any aggregate theorem.

## 85 finite Euler-Maclaurin record (added 2026-11-28 PT)

Theorems `CRALP.BulkPsi.J<J>.psiActual`, j=1..85: boxes `re`, `im`, `tr` on the 10^340 grid enclose
`reR`, `imR`, `trR` (defined in BulkPsiReceiver.lean) at Y = j*(pi/(11/5))/2, with the logarithm and arctangent terms supplied by the accepted theorems for the same j.
These are the shift-512, 90-term expressions of psi_pair(1/4, nu_j/2) in the original 046 program, before its 10^50 raw-unit widening.
That each box widened by 10^50 equals the program's output is checked outside Lean (generator assertions and a JavaScript replay).

- NATIVE_BULK_PSI_PASS 85/85, 5 shards; Actions run 46225228390, attempt 1.
- Source commit cd1e02375d335c14bb20f11cc5ead483df854416; evidence commit 90af084e78b7e0c5c0d41bdf8b3ae050a687e618.
- Custody: custody/cr-alp-bulk-psi/F001-run-46225228390-attempt-1 (SHA256SUMS verified).
- receipts.json SHA256 eb6cc87439172df904ded480577a71829a061c1159e367f80a67264e8d87dfcc
- SHA256SUMS SHA256 09d294792c43dae65afe91a4dfab67afefa28a74cddd6e234537a8706b5514e5
- generated.sha256 SHA256 3a188122c5e2d73aa7824b45e3922e2c250d499cd2354b1a136771c1eaf91011
- BulkPsiReceiver.lean blob fd9562930d8db33d6309be5c778264a0bb0a2e60; generate_bulk_psi.py blob 84517865970c29301ee112595e908e0ac30ca035; other pins in the custody F001.inputs.
- Axioms: propext, Classical.choice, Quot.sound.
- Method differs from earlier batches: Lean computes the outward-rounded operations (proved sound in the receiver) and checks final boxes by `decide +kernel`, so no per-operation witness is generated.
- Pilot P001: run 46223612447 failed (receiver did not compile: halfSound needed `unfold halfG`; evidence c5ef279); run 46224251908 passed after that one-line repair (j=1, 85).
- Module compile seconds, three in parallel: 91 to 185 (63 to 64 when run alone in the pilot).
- Compact custody; read back by the producing session only.
- Not covered: that the finite expression approximates digamma or trigamma; the remainder bound; identification of the listed numbers with Mathlib `bernoulli`; the recursion `pR` as complex powers; psi_pair at real arguments; coefficient formulas; any aggregate theorem, tail bound or positivity.

## Real arguments and Bernoulli identification (added 2026-11-28 PT)

- `CRALP.PsiReal.A<a>.psiRealActual`, a in {1,4,5,6} (x = a/4): the box `re` encloses log X - 1/(2X) - sum_{i<90} B_{2(i+1)}/(2(i+1)) X^{-2(i+1)} - sum_{m<512} 1/(x+m), X = x+512, with B = Mathlib `bernoulli`.
- `CRALP.PsiBerLink.bernoulliLink`: the numbers in PsiBer.lean equal `bernoulli (2(i+1))`, i<90. `reR_eq`, `imR_eq`, `trR_eq` restate the 85-frequency sums through `bernoulli`.
- That each box widened by 10^50 equals the program value is checked outside Lean.
- NATIVE_PSI_REAL_PASS, first attempt; Actions run 46230481017; source commit 5ea4b381f2d194d21a4bdc8e0cbc2ad22a87d8e4; evidence commit cf799910ffb9dec6cd6ce37ec95ba3d74d936d6a.
- Custody: custody/cr-alp-psi-real/R001-run-46230481017-attempt-1 (SHA256SUMS verified).
- receipts.json SHA256 ea2a37290439809646a97e6c9bfc7d10d11e13a0a8be9f288cbc159c85c16abf
- SHA256SUMS SHA256 e068703376c30869ba3ba0c9e4f86c1d611951059fe5de320dd936c00cbafb7e
- generated.sha256 SHA256 2a6d6bc7828a785820f101a5cbce325605c566e6fb2cca4c9df635f0a7d85138
- BulkPsiRealReceiver.lean blob aab6eba73c3706b010d82a9233347c811d25e81f; generate_psi_real.py blob aef83afc6d7798394a7393c893a5782278c72272; other pins in the custody R001.inputs.
- Axioms: propext, Classical.choice, Quot.sound. Compact custody; read back by the producing session only.
- Not covered: that any finite expression approximates digamma or trigamma; the remainder bound; coefficient formulas; any aggregate theorem, tail bound or positivity. Mathlib at the pinned commit defines `Complex.digamma`; its file lists no asymptotic expansion or error bound.

## Remainder bound and digamma link (added 2026-11-29 PT)

The three sections above each say the finite expression was not linked to digamma. This section supplies that link.

- `CRALP.Digamma.digamma_shift`, `trigamma_shift` (DigammaBound.lean): for every z with Re z > 0, Mathlib `Complex.digamma z` and its `deriv` are within 10^-290 of the shift-512, 90-term expressions.
- `CRALP.DigammaLink.psiFreq`, `psiRealLink`: those expressions are `reR`, `imR`, `trR` at z = 1/4 + iY, and the real-argument expression at a/4 (a > 0).
- `CRALP.DigammaFinal.J<J>.digammaActual`, j=1..85: the endpoints returned by the original 046 psi_pair(1/4, nu_j/2) enclose Re and Im of digamma(1/4 + i nu_j/2) and Re of its derivative there, with nu_j = j*pi/(11/5).
- `CRALP.DigammaFinal.RealArgs.digammaA1`, `A4`, `A5`, `A6`: the same for the real part at 1/4, 1, 5/4, 3/2. In all, 259 enclosures.
- Lean checks that each written endpoint pair equals the accepted box widened by 10^50 raw units. That these endpoints are the program's output is checked outside Lean (generator assertions in F001 and R001, regenerated and compared in this run).
- Method: repeated integration by parts gives the remainder as a sum of integrals of one Bernoulli polynomial; its size from the Fourier series; the value at infinity from log-convexity of Gamma on the positive reals; the identity theorem carries it to Re w > 1.
- NATIVE_DIGAMMA_PASS, 85/85 and the four real arguments, 5 shards, first attempt; Actions run 46236187656; source commit d4c6014ab6a4b6ab67774f34f7ef925e4e0081d0; evidence commit 192f77e (full: 192f77e9536b064c4a5766964734ee7497d5708e).
- Custody: custody/cr-alp-digamma/D001-run-46236187656-attempt-1 (SHA256SUMS verified).
- receipts.json SHA256 5a48e464ae44f6bbd888dbd1940120ccd40ffb1921a73558b0a71469aab2bddc
- SHA256SUMS SHA256 8f0928781ca7fe39621c62487f24c091d30287dc6848ba5537fdce068a2fff95
- DigammaBound.lean blob 14fbb43c79eb775d018487f306f56ff96fe00e14; DigammaLink.lean blob d6ce807b5b435abe14e8ab6431dbf41c31224d94; generate_digamma.py blob 6a407c4c461365b792e9191b686645b089335748; other pins in the custody D001.inputs.
- Axioms: propext, Classical.choice, Quot.sound. Compact custody; read back by the producing session only. No independent review of the statements or the proof.
- Compile checks before qualification (no custody): 46232620546 failed (one unused simp step), 46232835851 failed (ambiguous name `val`), 46233481532 passed, 46234208611 failed (shell error in the check script, no Lean failure), 46234774811 passed (composition for j=1 and the real arguments).
- Not covered: Gamma-factor coefficient formulas built from these values, prime norm and tail bounds, any aggregate theorem, positivity, admission.

## Coefficient series identities (added 2026-11-29 PT)

With beta_m = 2m+1/2 and psi = Mathlib `Complex.digamma` (CoefficientSeries.lean, namespace CRALP.Coefficients):
- `R_eq` (v != 0): sum 1/(beta^2+v^2) = Im psi(1/4+iv/2)/(2v).
- `R2_eq` (v != 0): sum 1/(beta^2+v^2)^2 = Im psi/(4v^3) - Re psi'/(8v^2).
- `symbol_series`: sum 2v^2/(beta(beta^2+v^2)) = Re psi(1/4+iv/2) - Re psi(1/4).
- `S1_eq`, `S2_eq`, `S4_eq`: the sums over m>=1 equal 1-log 2, 2psi(5/4)-psi(1)-psi(3/2), pi^2/6-1-2(1-log 2).
- `resolvent_tail`: for |c_m|<=100, the rows from m=256 of sum q^(4m+1) c_m, q=exp(-11/10), have size at most 10^-340. That the program's coefficients obey |c_m|<=100 is not proved.
- NATIVE_COEFFICIENT_SERIES_PASS; Actions run 46243953390; source commit b27d9ffc8454cd2661175b495311df90bbd0e51f; evidence commit 313f26ffec7b15d4e8b07ef60e64001b21ae5ca6.
- Custody: custody/cr-alp-coefficient/S001-run-46243953390-attempt-1 (SHA256SUMS verified).
- receipts.json SHA256 ada4ad656d591bbf6989b66924c3eaa94fc881efffd829dfabe2936ca90b761a
- SHA256SUMS SHA256 db63c52fbe14d33c703367c210874a5085932c9e49a3637a67e09352c9c20a7a
- CoefficientSeries.lean blob 9e155b5277b413ef884dd366c9b40f4593714241.
- Axioms: propext, Classical.choice, Quot.sound. Read back by the producing session only; no independent review.
- Compile checks before qualification: 46243344040 failed (three tactic steps), 46243644701 passed.
- Not covered: that the entry formulas Hss, Hb, Hbb equal the Weil form on the sine basis; the interval assembly of any matrix; other tails; positivity.

## Far-tail bound, third piece: pole terms (added 2026-11-29 PT)

- `CRALP.FarOsc.abel`, `cos_partial`: summation by parts with a dominating weight; one-parity cosine sums bounded by 1/|sin|.
- `radial`, `lead_bound`: square sum of (A + B log(j/J) + sum C_i cos(j theta_i))/j over j = J+2, J+4, ... bounded by `Qlead`.
- `CRALP.FarPole.gamma_log` (u >= 1): |Gamma bracket(u) - log(u/(2 pi))| <= 4/u.
- `Gam_bound`, `pMP_bound` (j >= 2049): leading term plus inverse square and cube remainders for the two pole entries.
- `regular`: the sines of the seven prime phases, their doubles, sums and differences are nonzero.
- `pole_norm`: for every x, y, mu and N, sum over one parity of polePart^2 <= Pn^2.
- `high_tail_final`, `cross_tail_final`: both far-tail fields <= (seriesNorm + Pn)^2, for any frame with frequencies <= 850 and any moment order p. No pole hypothesis remains.
- `Pn` has the same terms as `leading` in cr_alp_123y_signed_pole_tail.py (compared by reading; the remainder norm uses 2047 and 15/11 where the program uses J0 and a lower bound for nu). Not evaluated numerically.
- NATIVE_TAIL_WIRE_PASS; Actions run 46346563341 (T028), 23 modules. T027 (46345802645): FarOsc passed, four proof-only errors in FarPole.
- Custody: custody/cr-alp-tail-wire/T028-run-46346563341-attempt-1. Axioms: propext, Classical.choice, Quot.sound. Read back by the producing session only; no independent review.
- Not covered: enclosures of D, E2, the sines and the other constants in `Pn`; that (seriesNorm + Pn)^2 meets the ceilings for the actual data; the matrix side (tau * Hm z).

## Far-tail bound, matrix side (added 2026-11-29 PT)

- `CRALP.FarMatrix.cross_tail_basis`: if W * Wi = 1 and sum u^2 <= kappa * Hm (W u) for all u, then the cross tail of every z is <= tauT * Hm z, with tauT = kappa * (Sbar + Pbar)^2.
- Sbar: for each series charge, square root of the sum over the columns of W of the squared charge, times Nf. Pbar: square root of the sum over columns of Pn^2.
- `floor_basis`: the same condition (kappa > 0) gives `Hfloor`.
- `Reduced`: `Bounds` without `cross_tail`, `high_tail`, `Hfloor`; tau and t are defined. `fixed_collar_from_reduced` concludes coercivity from the two `Reduced` inputs.
- Same grouping as cr_alp_123aq2_frozen_response_audit.py (column basis, one norm per power, trace of the pole part), compared by reading. Not evaluated numerically from the Lean definitions.
- NATIVE_TAIL_WIRE_PASS; Actions run 46348315478 (T030), 24 modules. T029 (46347712377): one ambiguous name.
- Custody: custody/cr-alp-tail-wire/T030-run-46348315478-attempt-1. Axioms: propext, Classical.choice, Quot.sound. Read back by the producing session only; no independent review.
- Not covered: that any data satisfies `Reduced`; enclosures of the constants; the record's integer whitening matrix needs an exact inverse supplied.

## Remaining conditions as finite checks (added 2026-11-29 PT)

- `CRALP.Checks.Checks`: per sector, data (Q, q, d, lam, mu, H, W, Wi, ord, kappa, p, beta) and conditions on finite expressions in the entry formulas bE, cE, cm and the far-tail constants.
- Conditions: W * Wi = 1; kappa > 0; beta >= 0; Psd of Emat - H, of kappa W^T H W - 1, of p H - Gp, of beta H - resid resid^T; cross_ratio; value_pos; U_le; beta_le.
- `fixed_collar_from_checks`: coercivity from the two `Checks` inputs. No hypothesis about the form, the comparator or the tails remains in the input type.
- `psd_of_cert`: |A - A0| <= R entrywise and diagonal dominance of A0 - L L^T (with the radius added) imply Psd A.
- `rowR_eq`, `rowC_eq`, `quad_Emat`, `resid_sum`, `value_eq`: the entry expansions used.
- NATIVE_TAIL_WIRE_PASS; Actions run 46350052150 (T032), 25 modules. T031 (46349398790): two lemmas had an over-strong class assumption.
- Custody: custody/cr-alp-tail-wire/T032-run-46350052150-attempt-1. Axioms: propext, Classical.choice, Quot.sound. Read back by the producing session only; no independent review.
- Not covered: any data; enclosures of bE, cE, cm and of the far-tail constants; the change from the records' coordinates to Lean's; whether the recorded data passes these checks.
