# CR-ALP: precision, shift and frequency-count screening (2026-11-29 PT)

Status: **screening only**. Local runs of patched copies of the programs. Not a
qualification run, not a custody record, no change to the certificate of record.

## How to reproduce

Copy `src/` and the input custody directories to a scratch tree, apply
`CR-ALP-LEAN_precision_screening.patch`, and set `P_D` (decimal digits),
`P_M` (Bernoulli terms), `P_SHIFT`, `P_J` (frequency cutoff, default 2048).
Commands are those of the 123AP3 and 123AQ2 workflows. The patch skips the
123AQ2 hash check on the AP3 input, rescales the 046 overlap check to the new
grid, and sets the digamma remainder allowance from `4(2M)!/6^(2M)` and the shift.
When `P_J != 2048`, mismatches against frozen receipts are counted, not fatal.

## Precision and shift (J = 2048)

| digits | M | shift | AP3 | AQ2 |
|---|---|---|---|---|
| 340 (record) | 90 | 768 | pass | pass |
| 100 | 30 | 768 | pass | not run |
| 80 | 24 | 768 | pass | not run |
| 80 | 24 | 128 | pass | pass |
| 70 | 24 | 768 / 128 | pass | not run |
| 70 | 32 | 64 | **fail** (energy interval straddles 0) | not run |

At 80/24/128 the recorded `loss_over_E_upper`, `U_over_E_upper` (AP3) and
`rho_upper`, `loss_over_E_upper`, `prefix_relative_upper` (AQ2) are identical to
the committed 340-digit results. At 70 digits the sector-1 energy relative width
is about 1.1e-9 against the limit 1e-8, so 70 is near the floor of that check.

## Frequency cutoff J (70 digits, frozen trial vectors, AP3 only)

| J | tail^2/dc / E, s1 | s2 | U/E s1 | s2 |
|---|---|---|---|---|
| 2048 | 0.383 | 0.329 | 0.426 | 0.378 |
| 1920 | 0.578 | 0.495 | 0.621 | 0.543 |
| 1536 | 1.068 | 0.906 | 1.108 | 0.950 |

`prefix/E` is about 0.04-0.05 throughout; the tail bound dominates. With a
re-solved trial the finite charge would be small again and the requirement is
about `U/E < 1 - rho` (0.497 in sector 1, 0.566 in sector 2), assuming `rho` unchanged.
So the present tail estimate allows J only slightly below 2048 (interpolated
about 1990). This is an inference from frozen trials, not a re-solved test.
At J=2048 the sine-series charges are about 70% of the tail norm and the leading
pole envelope about 30%.

## Not done

No Lean timing at reduced parameters. The existing Lean error lemmas
`digamma_shift`, `trigamma_shift` are specialised to shift 512 and 90 terms
(`digamma_bound` itself is general).
