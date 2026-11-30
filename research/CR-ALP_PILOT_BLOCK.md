# CR-ALP: pilot block of real entries (2026-11-29 PT)

Run 46354629074 PASS (`custody/cr-alp-pilot/P002-...`), sources `formalization/cr-alp/pilot/`.
Run 46354422705 was cancelled by me after one minute to compile the soundness module earlier.
Standard axioms; data theorems use `propext` only. Not part of the audited tail-wire chain.

## What was proved

- `pN_agg`: the seven-prime sum of an off-diagonal entry equals
  `2/a (v_j th_i - v_i th_j) / (v_j^2 - v_i^2)`. The per-frequency sum `th` was already defined.
- `pair_sound`, `row_sound`: a passing integer check encloses `bE - 2 sg cm cm` and `cE` for the
  pair, **given enclosures of `v`, `AI`, `th` at both frequencies**.
- 256 rows of the even sector against its 425 low and bank modes: 108,700 off-diagonal pairs, both
  entries, grid 10^80. `first_row` passes one block through the generic soundness.
- 870,400 exact multiply-adds with the data imported from the compiled blocks.

**Not proved:** the boxes of `v`, `AI`, `th` are 130-digit point values widened by a few units,
not certified enclosures. Diagonal pairs and the pole generator are not covered. Odd sector not run.
Before the run, every computed box was checked in Python to contain the point value of the entry.

## Measured (Intel Xeon 6975P-C, 16 GB)

| module | time | peak memory | compiled size |
|---|---|---|---|
| data block (64 rows, 27 thousand pairs), 4 of them | 373-391 s | 5.3-5.6 GB | 302-328 MB |
| same data without the checks | 81 s | 5.0 GB | 302 MB |
| importing all four blocks | 0.9 s | 0.66 GB | |
| contraction over all four | 119 s | 1.6 GB | 7 MB |
| soundness module (with mathlib) | 4.4 s | 7.3 GB | |

## What changes in the estimate (`CR-ALP_pilot_extrapolation.py`)

About 9 kernel hours for both parities (TIM001: about 12). Constants (3.0 h of it) were not piloted.

- Memory is manageable: importing compiled data costs little. Elaborating the source is the cost,
  so a block should stay near 27 thousand pairs (about 31 blocks of row entries).
- **Compiled size is now the constraint:** 11.7 KB per pair, about 11 GB in all. That is awkward to
  move between runners and close to a runner's free disk.
- Untested idea: pack each row into a few large numerals and decode in the kernel. The numbers
  themselves are about 133 bytes per pair, so there is much room, but decoding time is unknown.
