# RETURN109-G first submission: one failure and its repair

Run 46209096642, job 141178515632, activation weil-lab d3aea2e, conclusion failure. LogCarrierGammaRemainderBound: MODULE PASS 9/9 (named audit lines in the job log). LogCarrierCompactFactor: build failed with one error, line 312 column 10, "typeclass instance problem is stuck" at the closing exact of actual_compact_signed_factor (inner_re_symm could not determine the inner product space). No admission is taken from the failed module.

Repair (proof text only): replace that exact with inner_conj_symm at explicit vectors followed by Complex.conj_re. No statement changed. New blob 3b983aaa1507b552309e8dd28e2970d101e59ef7 (was 36c870befb57d03ccf8661a5062f387ae76b1e75). A recurrence of this diagnostic suspends retries.
