# CR-ALP: brief for an independent reviewer of the classical argument (2026-11-29 PT)

**Superseded (2026-11-30 PT) by `CR-ALP_REVIEW_BRIEF_2.md`.** Kept as history.

For a reviewer who has not worked on CR-ALP. Written by the session that holds CR-ALP,
which is therefore not independent. Treat every earlier "accepted" or "PASS" as a claim to test.

## The claim under review
Let a = 11/10, I = (-a, a), D the functions in L2(I, C) with finite log-Fourier energy.
Claim (123AV section 4, handed off in 123AW): there is eps > 0 with W(f,f) >= eps ||f||_D^2
for all f in D, where W is the literal signed explicit-formula right-hand side.
Nothing about other radii, global Weil positivity or RH.

## Access
Repository github.com/monocap-tech/canonical-return, branch
research/cr-alp-122-fixed-collar-transfer-staged. Read files with git. The two main result
files are 3.4 MB and 27.4 MB; GitHub's contents API returns them empty, so use a clone:

    git clone https://github.com/monocap-tech/canonical-return
    git checkout research/cr-alp-122-fixed-collar-transfer-staged
    git cat-file -s 87af65fd9bb57ef6ecc2ad2276635a6ab4ad9508   # AP3 result
    git cat-file -s beb5ae38d812634ca4deab6cbb5210719e3bde53   # AQ2 result

Python needs sys.set_int_max_str_digits(0) to read the numbers.
The native source identity is in github.com/monocap-tech/weil-lab at
018f7e59f4129ce521cd3ae86d1afd59d3b64b5f.

## What to read (blob ids at the time of writing)
- research/CR-ALP-024_FIXED_COLLAR_WEIL_LOG_SPECTRAL_FINITE_NEGATIVE_INDEX.md  d9dc473a269ac5f2ed7be6e403699e8cb5d094f0
- research/CR-ALP-046_COMPLETE_SIGNED_E85.md  a358b23cf61bd359f63c00c5f1426d3cfd28d46c
- research/CR-ALP-066_FULL_FREQUENCY_GAMMA_DIAGONAL.md  3d840001fbc619afc51ece1f2c2a60a4d5a8f78a
- research/CR-ALP-068_ALL_RESOLVENT_POLE_CENTERING.md  62063403bc46086d8f47667453a451d7d8459d5c
- research/CR-ALP-122A_LITERAL_SOURCE_AND_LOG_DOMAIN.md  b913be9de56d4f95afffd135b52aa1f8fa106556
- research/CR-ALP-122G_CONTINUUM_COEFFICIENT_TAIL_DERIVATION.md  03ba719e50d58b01b9f3fb0977418afe7b344a16
- research/CR-ALP-122R_CONSOLIDATED_COLLAR_AND_POLE_COMPLETION.md  b530c8180323f1eb444d010ed66967f913580379
- research/CR-ALP-123H_CANCELLATION_SENSITIVE_COEFFICIENT_TAIL.md  a685eaa7322a13f29933f66c494beff58818892f
- research/CR-ALP-123M_CENTERED_DENOMINATOR_AND_PREFIX_READBACK.md  f7686c2b9b35338ab997667ad7e1bb3633ce0ee2
- research/CR-ALP-123Y_SIGNED_POLE_TAIL.md  8c363cd6174ea44a2407d50d974ad46218f2a21a
- research/CR-ALP-123AB_RESPONSE_COLUMN_DEFECT_RECEIVER.md  374773999ff7f5140536c398eace37a4d8180a49
- research/CR-ALP-123AM_CONDITIONAL_TWO_POLE_COMPLETION.md  b14fc8a20f5a3fa871163add5838276e87e32e78
- research/CR-ALP-123AO_DIRECT_SCHUR_DEPENDENCY_REDUCTION.md  3d449316d6b00471a752bd4cba44d5c5c92ef607
- research/CR-ALP-123AR_INDEPENDENT_GAMMA_COMPARATOR_AUDIT.md  dd008225896a6c1e8b1432aff9653805aed2942c
- research/CR-ALP-123AT_DIRECT_NUMERICAL_CLOSURE_AND_ADMISSION_CENSUS.md  f71b9cddf7cfbf653b61097380a063094b967cd8
- research/CR-ALP-123AU_ANALYTIC_TAIL_AND_INVERSE_RECEIVER_REVIEW.md  48cc4efe68b98452d6e4aae68967200dfb8410fa
- research/CR-ALP-123AV_LITERAL_SOURCE_AND_ELEMENTARY_ENCLOSURE_ACCEPTANCE.md  4cfbf72e1ae83b7a3553c9c5bce6630e69bd4d96
- custody/regroup-001-cr-alp/W02_TERMINAL_ADMISSION_HANDOFF.md  53a594043fb01f2963b73b888caf06e299924a16
- src/audits/cr_alp_046_full_finite.py  554e7ab54da4545987d89aa660a4abe6c951cb63
- src/audits/cr_alp_123ap3_high_precision_replay.py  30ae775ce313465c85325840448b939cae1b0a96
- src/audits/cr_alp_123aq2_frozen_response_audit.py  37477b7b0b7dfcf2b488af092fd7946dc26fda56
- src/audits/cr_alp_123y_signed_pole_tail.py  a5812874b3924e1b76574211e13ab3ab2f59604d
- src/audits/cr_alp_123an_independent_receiver_audit.py  922675a877ee2cbbf5102f8ce154cb6917f6d941
- src/audits/cr_alp_123ar_independent_gamma_bands.js  3eaf29b481dda966a9c93b62f1b51d29eff3fbd8
- src/audits/cr_alp_123as_independent_prime_norm.js  c1e3629bc12aa8a18e80a6718d2e067b2754ac91

## Questions, in the order a flaw would matter most
1. Source: is W, with its signs, normalisation and the weights for n = 2,3,4,5,7,8,9, the
   intended Weil form on this support?
2. Comparator: is W >= Dcap + P on the whole tail (every high frequency), with the stated
   Gamma bands, prime norm bound 21/8 (the value the response audit uses; this part is now proved
   in Lean, formalization/cr-alp/PrimeNorm.lean) and floor 51/200? Check the form-order argument,
   not only the band arithmetic.
3. Entry formulas: do the 046 formulas (and the code) equal W on the sine and pole functions?
   Include the resonant term and the reflected exponential sums.
4. Infinite tail: the projected-diagonal identity, the 32-order expansion, the geometric and
   pole remainders, and the nine-function Gram bound for all frequencies above 2048.
5. Receiver: do the four per-sector inequalities in formalization/cr-alp/Assembly.lean
   (`corrected`, `cross`, `high_residual`, `low_residual`) follow from what AQ2 and AP3
   actually compute, including which basis each matrix and vector lives in?
6. Domain: density, continuity of the form on D, the bound W >= Elog - 16 ||f||^2 on the
   FULL domain including the pole term, parity splitting, and complex-valued f.
   Update: formalization/cr-alp/ReturnBridge.lean (see research/CR-ALP_RETURN_COVERAGE.md)
   derives the full-domain and complex statements from strict positivity on real f, so the
   Garding bound is not needed on that route. Check that its statements say this, and check
   the parity split, which it does not cover.
   Further update: formalization/cr-alp/Attachment.lean proves the parity split and states
   `fixed_collar_from_sectors`, conditional on `CRALP.Attachment.Sectors` only. Check that
   each unproven field of `SectorInput` is true of the objects the programs compute.
7. Arithmetic: outward rounding, range reductions, series remainders, the Euler-Maclaurin
   bound, the positive-definiteness test, and the NumPy object-array use.
8. Recompute the final margins from the result files yourself.

## Lean map (conditional, not a proof of the claim)
`CRALP.Assembly.Unproven` lists what Lean does not have. Its algebraic part is proved, so a
reviewer can concentrate on whether each hypothesis is true of the real objects.

## What to report
For each question: holds / flaw / could not check, with file and line, and what was read or
rerun. Say plainly what was not covered. Do not edit this branch; return findings to the owner.
