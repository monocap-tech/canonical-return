# RETURN109-I repair 1

Run 46220454139 (job 141213712793) failed on one compile error: `MemLp` in the pinned Mathlib is the single inequality `eLpNorm f p mu < top`, not a pair, so the anonymous constructor at line 127 of `limit_realization` was invalid. Replaced with `memLp_iff.mpr`. The `sorryAx` entries in that log are the error recovery for `limit_realization` and its consumers; nothing is admitted from that run. No statement changed.

Source blob 4dd7af0b1c03aa174d424ef2d1a4b5e075959d00 -> c065884101964fa261e5cfbf7c481bf21f9fa6c0. Audit script blob -> 138d8000f0e1e9f6bb51fa5cdafec7cf84d8a096.
