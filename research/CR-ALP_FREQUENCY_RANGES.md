# CR-ALP: proven ranges for the per-frequency numbers (2026-11-30 PT)

Sources: `formalization/cr-alp/freq/`. Run 46407434864 PASS; custody
`custody/cr-alp-freq/F001-run-46407434864-attempt-1`. The first run (46404895784) failed with
compile errors in four places of `FreqSound.lean`; the repair changed no statement or number.
Self-readback only; no independent review or admission.

## What is proved

`FreqCore.freqCalc e j` computes, by integer arithmetic on the grid 10^-80, three ranges and a flag.
`FreqSound.freq_sound`: for every sector `e` and every `j >= 1`, if the flag is true then the ranges
contain `v j`, `AI e j` and `th j`, that is, `Pilot.Boxes e j (freqCalc e j).1`. This was a
hypothesis of the pilot block. Axioms of the audited theorems: `propext`, `Classical.choice`,
`Quot.sound`.

Settings: digamma shift 128 with 24 Bernoulli terms; 44 terms of the exponential series with a
tail bound; arctangent by two half-angle steps and 55 terms; sine after reduction modulo 2 pi with
45 terms.

## What was evaluated

- In Lean (`decide +kernel`): 33 frequencies from 1 to 2050 in both sectors. All flags true, and the
  ranges equal those of the Python replica digit for digit. 32 of them took 50.3 s to compile
  against 2.2 s for the definitions alone, about **1.5 s per frequency** on an EPYC 7763.
- In the replica only (`freq_replica.py`, not proof): the flag is true for all `j <= 2100`; widest
  range found about 3e-71; the 581 even-sector frequencies of `pilot_input.json`, whose values were
  computed separately at 130 digits, all lie inside their ranges.

## Cost

2049 frequencies at 1.5 s is about 0.9 kernel hours. The earlier estimate allowed 3.0 hours for
this line, extrapolated from parts. With the other lines unchanged the total moves from about 8
to about 6 kernel hours. This is still an extrapolation, not an end-to-end run.

## Not covered

- Only 33 flags are checked in Lean. The rest belong to the bulk run.
- Diagonal entries, pole and trial entries, and the far-tail constants have no ranges yet. Their cost
  is not in the figure above.
- The pilot block still uses its point-value boxes; it has not been rewired to `freqCalc`.

## Diagonal entries (2026-11-30 PT)

Run 46411078049 PASS on the first try; custody `custody/cr-alp-diag/D001-run-46411078049-attempt-1`.
Self-readback only.

**Proved.** `FreqDiagSound.diag_sound`: for every sector `e` and every `j >= 1`, if the flag of
`diagCalc e j` is true then its two ranges contain `bE e j j` and `cE e j j`. Audited theorems use
`propext`, `Classical.choice`, `Quot.sound` only. New ingredients: logarithm of a range, `log pi`,
the real parts of digamma and of its derivative, the squared exponential series, cosines, the
squared boundary coefficient, and the 114-branch weight table (`FreqDcap.dcap_eq`).

**Evaluated.** In Lean: 33 diagonal frequencies (j from 1 to 2048, both sectors), all flags true,
ranges equal to the replica digit for digit. The batch of 32 took 209 s, about **6.5 s per diagonal
frequency**. In the replica only: 54 cases (j up to 2050) contain values computed separately at 130
digits; widest range about 1.4e-71; flags true for all `j <= 2100`.

**Cost.** Diagonals are needed for the mode generators, about 425 per sector: 850 x 6.5 s = about
1.5 kernel hours. This was not in the earlier estimate, which moves from about 6 to about 7.5 hours
(extrapolation). Where the 6.5 s goes has not been profiled; it recomputes the imaginary digamma
part and could likely share more work with the off-diagonal computation.

**Next.** The pole entries `bE e none j` and `cE e none j` are needed for every row frequency (about
2,050), not only for generators. They need the real part of digamma and one more exponential series.
Their cost is unmeasured and could be the largest remaining per-frequency line.

## Pole-sine entries (2026-11-30 PT)

Run 46430901594 PASS; custody `custody/cr-alp-pole/P001-run-46430901594-attempt-1`. The first try,
46427994274, failed on one compile error in the proof file (a rewrite without its argument);
repaired with no statement or number change (retry 1). Self-readback only.

**Proved.** `FreqPoleSound.pole_sound`: for every sector `e` and every `j >= 1`, if the flag of
`poleCalc e j` is true then its two ranges contain `bE e j none` and `cE e j none`. Audited theorems
use `propext`, `Classical.choice`, `Quot.sound` only. New ingredients: digamma at 1 and at 1/4 and
the closed form `S2 = 2 psi(1/4) - 2 psi(1) + 2 log 2 + 6`; the integral at the resonance
`beta = 1/2`; `exp(+-11/20)`, `sqrt a`, `P(log n - a)`; the 44-term exponentially small series per
sector with its tail bound.

**Evaluated.** In Lean: 33 frequencies (j from 1 to 2048, both sectors), all flags true, ranges equal
to the replica digit for digit. The batch of 32 took 83 s, about **2.6 s per frequency**. In the
replica only: 54 cases contain values computed separately at 130 digits; widest range about 1.6e-74;
the replica flags (reduction and logarithm checks) are true for all `j <= 2100` in both sectors.

**Cost.** Needed at every row frequency, about 2,050 in total: about 1.5 kernel hours, not in the
earlier figure of about 7.5. The total estimate is now **about 9 kernel hours** (extrapolation, not
end to end). The pole computation repeats the digamma and sine work of `freqCalc`; sharing it could
reduce the figure, unmeasured.

**Not covered.** The pole-pole entry, the far-tail constants, certificates, data export, job layout.

## Pole-pole entries (2026-11-30 PT)

Run 46448190712 PASS; custody `custody/cr-alp-pp/Q001-run-46448190712-attempt-1`. The first try,
46444753035, failed on one compile error (two leftover proof lines after a goal was already closed);
repaired with no statement or number change (retry 1). Self-readback only.

**Proved, with no side flags.** `FreqPPSound.bpp_sound` and `cpp_sound`: for both sectors, the
computed ranges contain `bE e none none` and `cE e none none`. `FreqPPUse` states the four results
with explicit integer endpoints (`bpp_value_true`, `cpp_value_true`, and the `false` pair). All four
numbers are evaluated by the kernel in Lean; there is nothing left to sample. Standard axioms only.

**Replica only (not proof).** The four ranges contain values computed separately at 130 digits;
widest about 2.8e-75.

**Cost.** About 120 s for all four, once. Most of it is likely the finite sums of 1,024 squared
coefficients per sector (not profiled). The estimate stays about 9 kernel hours.

**Entry status.** All four entry kinds of the sector matrices now have proven ranges (off-diagonal
through `v`, `AI`, `th` and the pilot's pair lemma; diagonal; pole-sine; pole-pole). Not covered:
far-tail constants, certificates, data export, job layout, and joining these into one checked run.

## Far-tail constants (2026-11-30 PT)

Run 46454175141 PASS on the first try; custody `custody/cr-alp-far/FC001-run-46454175141-attempt-1`.
Sources `formalization/cr-alp/freq/FreqFarCore.lean`, `FreqFarSound.lean`. Self-readback only.

**Scope of the word "constants".** The far-tail quantities `Sbar`, `Pbar`, `tauT`, `tT` depend on the
certificate data (`W`, `Q`, `q`, `d`, `lam`, `mu`). They are not constants and are not computed here;
they belong to the final checks. What is proved is the part of them that does not depend on that data.

**Proved** (standard axioms only, 13 audited declarations): integer ranges containing, for each
sector, `D0c`, `Dc`, `E2c` (both infinite sums with their tails), `log (J0 / (4a))`, `gam2`, `gam3`,
`pr2`, `pr3`, `Σ W_n bt_n`; for the seven prime powers, `sin` and `cos` of `thS` and the kernel
`FarOsc.kern` for all 49 pairs; `Nf (2l+k) · 1214^(2l)` for `l <= 32`, `k = 2, 3` (scaled, because
`Nf` alone falls below the integer grid); and `AG e j` from the per-frequency ranges.

**Replica only (not proof).** 287 replica ranges contain values computed separately at 130 digits.
**Cost.** About 25 s once.
