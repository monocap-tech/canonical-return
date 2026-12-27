# CR-ALP band trigonometric table, batch B003 — pre-activation review (2026-12-27)

Purpose: the sine/cosine values sin(nu_j log n), cos(nu_j log n) with nu_j = j pi/(11/5) for the CR-ALP-049 band modes j = 86..205 and all seven n (2,3,4,5,7,8,9): 840 pairs, 24 shards, at most 10 in parallel. Batches B001 (j = 1..6) and B002 (j = 7..85) cover the low modes.

Receiver, arithmetic, replay, audit and module shape are those of B001/B002 (BulkTrigReceiver, redteam_bulk_trig.js, bulk_trig_ci.py compile and collect). The generator generate_band_trig.py is generate_bulk_trig.py with the j range assertion changed from 1..85 to 86..205; it still executes the pinned 046 source up to its Euler-Maclaurin marker, and still asserts that every result equals the 046 sincos endpoints at scale 10^340.

Executed before activation, outside Lean (2026-12-27): generator over all 840 pairs (the 046 sincos equality assertion held for every pair; no period-0 pair; 422 negative reductions); JavaScript BigInt replay INDEPENDENT_BULK_TRIG_PASS, 840 pairs, 1344000 operations, 2688000 inward mutations rejected.

Expected cost from B002: about 220 seconds of compiling per pair, three at a time, about 45 minutes per shard.

Limits: self-review, not independent. A pass gives one pair of theorems per (j,n). It says nothing about the band coefficients, the fit, residual or tail bounds of 049, or positivity.
