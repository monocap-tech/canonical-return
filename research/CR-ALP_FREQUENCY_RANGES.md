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
