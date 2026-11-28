# LEAN-03B2B2B2B1 — negative reduced-argument pilot, pre-submission review (2026-11-28)

Accepted predecessor: LEAN-03B2B2B2A-R1, run 46106226926, custody head 4a616e74f63180c91a8d40acb69df3d632988d8e. SignedGridSeries.lean is reused unchanged.

Why this step: the predecessor covered one pair with a positive reduced argument. A survey with the original 046 interval code finds 298 of the 595 pairs have a negative reduced argument and none straddles zero.

Pairs: (j,n)=(18,8), period 9, the most negative reduced argument (about -3.0988; (27,4) and (54,2) tie), so the largest series terms of either negative case; it also consumes the derived log 8 receiver. (j,n)=(73,4), period 23, the negative reduced argument closest to zero (about -0.00073), so late terms sit at the rounding unit; it consumes log 4.

New named content beyond the recurrence: reducedNegative proves in Lean that each reduced argument is below zero. Sine and cosine only; the shifted arctangent depends on j alone and is not part of this step. 46 pilot names plus the 8 receiver names.

Executed before activation, outside Lean: generator output endpoints equal the original 046 sincos endpoints for both pairs; independent JavaScript BigInt replay matches the full data, 3202 four-corner checks, 6404 inward endpoint mutations rejected; double-precision sanity comparison of all four enclosures; log 4, log 8 and pi receiver literals equal the pinned input data; no forbidden proof construct in the generated source.

Generated SignedNegPilot.lean SHA256 cb1f7b48a45386a43982e29640644263bb8f206fc4ed3a4262c5d1ed1dbbbf70.
signed-neg-pilot.json SHA256 afbeb3a2a485723e2e01f307785dc858d32a2479b52f9bc1eba4e0be16883063.

Not done: Lean was not compiled locally. Both programs were written by the same session; this is self-review, not independent audit.

Scope: two pairs. No claim about the full trigonometric table, Gamma enclosures, coefficient formulas, tail bounds or terminal positivity.
