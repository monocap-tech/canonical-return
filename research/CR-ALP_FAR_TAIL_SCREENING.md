# CR-ALP: far-tail estimate and frequency cutoff screening (2026-11-29 PT)

Status: **screening only**. Local runs of patched copies of the programs, with the
frozen trial vectors (not re-solved). Not a qualification run, not a custody record,
not a proof, no change to the certificate of record or to any Lean statement.

Question (owner: "Agree", 11-29 17:20 PT): can a sharper far-tail estimate let the
cutoff J drop well below 2048?

Notation: values are sector 1 / sector 2. Lean ceilings: trial U/E .43 / .39, matrix
ratio rho .51 / .45. The far-tail sine factor is (20/11)·c. "Recorded" means c as the
frozen programs use it: AP3 (trial side) c = 4 for both gamma and prime; AQ2 (matrix
side) c = 4/5 for gamma and c = 4 for prime.

## What the true tails look like (exact coefficients to 8192, rest extrapolated)

| J | trial U/E | matrix rho |
|---|---|---|
| 900 | .081 / .086 | .295 / .254 |
| 1024 | .075 / .080 | .272 / .234 |
| 1280 | .067 / .072 | .240 / .205 |
| 1536 | .063 / .068 | .227 / .192 |
| 2048 | .060 / .065 | .216 / .183 |

So the cutoff is forced by the looseness of the tail bound, not by the tail itself.

## Bounds at J = 2048

| constants | trial U/E | matrix rho |
|---|---|---|
| recorded | .426 / .378 | .503 / .434 |
| gamma 4/5 on both sides, prime 4 | .218 / .199 | .503 / .434 |
| gamma 4/5, prime 11/10 | .134 / .129 | .359 / .310 |

* The matrix side already depends on gamma 4/5: with c = 4 there it does not fit.
* With recorded constants the room under the ceilings is only .004 (trial) and
  .007 (matrix) in sector 1.

## Lower cutoffs, gamma 4/5 and prime 11/10 (comparator clipped to its value past J)

| J | trial U/E | matrix rho | fits both ceilings |
|---|---|---|---|
| 1792 | .208 / .190 | .498 / .437 | yes, rho margin .012 / .013 |
| 1664 | .236 / .214 | .546 / .477 | no (rho) |
| 1536 | .274 / .246 | .609 / .530 | no (rho) |
| 1280 | .493 / .430 | .995 / .875 | no |
| 1024 | 1.17 / .99 | not run | no |

With prime c = 4 the matrix side at 1536 is .998 / .864.

At 1536 the budget condition U/E < 1 − rho would still hold (.27 < .39, .25 < .47),
so 1536 is only available with higher rho ceilings. That changes theorem numbers
(owner decision).

## Which constants are justified

* gamma 4/5: plain sup bound on |A^G_j| for j past the cutoff (recorded derivation
  value 11/14 + small term, custody used by 123AN/AQ2). Not yet proven in Lean.
* prime 4: plain sup bound (sup is about 3.54). Not yet proven in Lean.
* prime 11/10: **not** a sup bound. It is a mean-square size (about 1.0), and using it
  needs a summation-by-parts argument for the cross terms that has not been derived.
* The pole part is untouched. It is the largest piece of the matrix tail at every
  cutoff screened, and was not itself screened for sharpening.

## Limits

* The matrix rho values add a floating-point prefix ratio to the program's exact
  tail bound. At J = 2048 with recorded constants this reproduces .502886 / .433724.
* The trial vectors were built for J = 2048; re-solving could move lower-J numbers.

## Reproduce

Scripts are in `CR-ALP_far_tail_screening/` and run in a scratch tree prepared as in
`CR-ALP-LEAN_PRECISION_SCREENING.md` (P_D=70 P_M=24 P_SHIFT=128). Paths inside them
point to the scratch directory used (`/tmp/scr`) and need editing elsewhere.
`ap3_sharp.patch`: trial side (P_J, P_G, P_P = gamma and prime c).
`make_aq2_sharp.py`: builds the tail-only matrix-side script (P_J, P_P = prime c).
`aq2_prefix_dump.patch`, `true_trial_tail.py`, `true_matrix_tail.py`: true tails.
