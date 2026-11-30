# CR-ALP: chunked block with a separate join job (2026-11-30 PT)

Owner: "we're *definitely* splitting these among chunks", then "Go." (10:41 PT).
Run 46491915444 PASS; custody `custody/cr-alp-chunk/CH001-run-46491915444-attempt-1`. Sources
`formalization/cr-alp/chunk/`, workflow `cr-alp-chunk.yml`. Self-readback only. A test with the block
test's arbitrary column values, **not the bulk run** and not a proof of CR-ALP.

Two earlier attempts failed, neither changing a statement or number: 46487563552 (values file
imported the wrong module) and 46488256092 (join script left a docstring behind when trimming a proof
file; all four chunk jobs passed). Retries used: 2 of 3.

## Layout

- `prep`: generates sources; compiles the core modules, the frequency values (`BlockVal`) and the
  column data (`BlockData`). Shared by all jobs (64 MB compiled).
- Four chunk jobs, core Lean only, independent of each other: 449 frequencies in two, 24 rows in two.
- `join`: imports the compiled chunk results and proves the 24 row statements with no hypotheses.
  Standard axioms only. It does not recheck the chunk theorems; it checks file hashes, sources and
  Lean version. The axiom audit of the final theorems covers imported theorems.
- `PilotSound` is compiled without its one sample theorem, so the old pilot data is not built.

## Join growth (this run)

| join module | contents | time | peak memory |
|---|---|---|---|
| LinkK2 | 114 frequencies | 3.5 s | 7297 MB |
| LinkK4 | 228 frequencies | 3.7 s | 7315 MB |
| BlockLink | 449 frequencies and the generator list | 5.2 s | 7413 MB |
| Join4 | 4 rows | 3.6 s | 7302 MB |
| Join8 | 8 rows | 3.8 s | 7317 MB |
| Join12 | 12 rows | 4.0 s | 7333 MB |

About 7.3 GB is the maths library. Per row: about 0.05 s and 3.9 MB. Linear extrapolation to 1963
rows (from at most 12, so rough): about 100 s and 7.6 GB extra if in one module, near the 16 GB of a
runner. So the row join should be split into several modules.

## Four files at once

One module uses one core (user time equals elapsed). Four at once on a 4-vCPU runner gave 2.6 times
the throughput (frequencies, EPYC 9V45) and 2.5 (rows, EPYC 7763); run 46488256092 gave 2.5
(frequencies, 7763) and 2.8 (rows, 9V74). Peak 2.4 GB per row module.

## Other measurements

- Frequencies: 1.4 to 2.1 s each, one at a time, across runners. Rows: 11.9 to 13.2 s each.
- Compiled sizes: about 4 KB per frequency, 0.32 MB per row (about 0.6 GB for all rows).
- Wall time of this run: 15 min 46 s (prep 1 min; slowest chunk 8 min; join 6 min, of which about
  2.5 min setup and most of the rest unchanged prerequisite proofs).

## Projection (extrapolation)

Frequencies and rows: about 8 kernel hours one at a time, about 3 hours of runner time at 2.5 times
throughput, so about 10 minutes of computing on 20 runners. With setup and join, roughly 20 to 25
minutes of waiting for these parts. The earlier model's 1.1 h of gram and other contractions, if it
behaves alike, adds a few minutes.

**Not covered.** Gram matrices, positivity certificates (and the join they need), real certificate
data and its size, the real contraction shapes, the odd sector, more than 24 rows at once.
