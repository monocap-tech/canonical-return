# CR-ALP: layouts for the entry data (2026-11-29 PT)

Run 46360938278 (`custody/cr-alp-timing/TIM004-...`), script `formalization/cr-alp/pilot/pack_timing.py`,
core Lean 4.34.0, `decide +kernel`, real pilot data: 16 rows x 425 generators = 6,800 slots (diagonal
slots hold zeros). One run on one machine (AMD EPYC 7763, 16 GB). The run is marked failure: the last
case (string blob) was killed after about three minutes, cause not established. Timing only.

Prompted by the project note `cr-alp-kernel-verification-cost-note-2026-11-29` and my proposal after
the pilot.

## Results

| layout | check | loading the data | compiled size per pair |
|---|---|---|---|
| plain numerals (as in the pilot) | 92 s | 26 s | 12 KB |
| 4 pairs per numeral | 95 s | 2.0 s | 0.5 KB |
| 16 pairs per numeral | 90 s | 2.1 s | 0.2 KB |
| 64 pairs per numeral | 89 s | 4.6 s | 0.1 KB |
| text string, 8 pairs | did not finish | | |

- Decoding packed numerals inside the kernel costs nothing visible beside the arithmetic. A packed
  pair is 550 bits.
- **Nothing stored:** computing the entries inside the contraction also works. With 43 columns
  (4 rows) it took 41 s, against 42 s predicted if each entry is computed once and 865 s if once per
  column. So the kernel reused each entry here. That is observed behaviour of Lean 4.34.0, not a
  guarantee; if it changed, the cost would rise but no result would be wrong.
- A `ByteArray` form was not tested.

## Consequence

Compute the response entries in place and keep only the 43 results per row. The 11 GB of compiled
entry data disappears, and with it the separate checking pass. Estimate for both parities about
8 kernel hours (`CR-ALP_layout_estimate.py`), of which 3 for constants that have not been piloted.
Packed numerals are the fallback for anything that must be stored, such as per-frequency boxes.

## Still to be shown

- Interval handling: the test used lower endpoints only. A sound version needs a radius or both
  endpoints; cost not measured. Box widths here (5 units of 10^-80) come from point values; certified
  boxes will be wider.
- The soundness lemma for the in-place form (the same arithmetic as `pair_sound`).
- Gram entries (used on both sides of a product) in this pattern.
