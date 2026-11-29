# CR-ALP formalization checklist

Written 2026-11-28 (PT). This tracks the Lean work required by RETIREMENT_GATE.md. It does not change any claim level or admit any theorem.
Mathematical obligations are tracked in research/CR-ALP-122_FIXED_COLLAR_TRANSFER_LEDGER.md and the later 123 records.

## Where the mathematics stands (classical route, separate from Lean)

- 123AT: direct numerical certificates pass in both sectors; analytic acceptance review left open.
- 123AU and 123AV: that review was carried out by the same investigation. 123AV disposition: local classical proof assembly complete, ready for terminal admission review.
- 123AW (custody/regroup-001-cr-alp/W02_TERMINAL_ADMISSION_HANDOFF.md): fixed-collar theorem candidate handed off, a=11/10, full logarithmic form domain.
- Independent terminal admission: NOT granted. No decision was found on this branch, main or governance/regroup-001.
- No native Lean positivity theorem. No arbitrary-support, global Weil or RH claim.

## Lean gate items

| Gate item | Standing | Evidence |
|---|---|---|
| 1 Scalar Schur and inverse budget | PASS; physical bounds are explicit hypotheses | custody/cr-alp-lean-01-native-receiver |
| 2 Six 43/42 witness matrices | Matrix soundness and 10,839 entries PASS; full clause coverage not rechecked here; no physical attachment | custody/cr-alp-lean-02ar2-matrix-soundness, cr-alp-lean-02b2-complete-matrices/run-46092426583-attempt-1 |
| 3 Analysis bridge: guards, elementary series, log 2, pi, prime logs, log pi | Scoped component PASS | custody/cr-alp-lean-03a-*, 03b1-*, 03b2a-*, 03b2b1-*, 03b2b2a-*, 03b2b2b1-* |
| 3 Original 046 sine/cosine table, j=1..85, n in {2,3,4,5,7,8,9} | PASS, 595/595 pairs (below) | custody/cr-alp-bulk-trig |
| 3 One aggregate table theorem, joined to item 2 | OPEN | none |
| 3 Shifted arctangent for all j | OPEN; j=85 pilot only | custody/cr-alp-lean-03b2b2b2a-signed-pilot/run-46106226926-attempt-1 |
| 3 Gamma enclosures and coefficient identities | OPEN in Lean | classical: 123AR, 123AV section 2 |
| 3 Prime norm and infinite tail bounds | OPEN in Lean | classical: 123AS, 123AU |
| 4 Infinite-dimensional Schur, two-pole completion, explicit-formula attachment | No Lean source found for positivity; the IV103 source identity is native in weil-lab (not rechecked here) | classical: 122A, 123AU, 123AV |
| 5 Final named theorem, axiom audit, pins | OPEN | none |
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
