# DR006-A2.2 third bulk wave, 2026-12-15 PST

[Wave two](https://github.com/monocap-tech/canonical-return/actions/runs/49691537348) succeeded on 614eb1e1dc92a82ebccfd145e80c324299085449, job 153066219793. The timing line from stderr arrived during stdout rows, 26 ms before the terminal marker. Auditor e1dca7cf147cd01f5ba56ddd4a82c355a16c01e1 checks for a unique timing line within the same step. Regression tests and the prior trial replay passed. Unchanged wave two log reconstruction matched the digest and downloaded artifact exactly for 387 sources and 1824 declarations. Wall time for the bulk step was 2807.72 seconds and maximum module RSS was 10625320 KiB.

[Receipt](../DR006A22-bulk-run-49691537348/receipts.json) readback 2cf8f160e3cd1528ed03406aee3a0436523786ea. [Checkpoint](../bulk-checkpoints/251b7d2471b2f8e54a6506e02bdba58507d6677c859bb7b1fb378ff8d858bebf.json) readback 2390aa2949799f8543b118a8309f3f1f66f2afbf. Independent replay verified 50/981 and 50/982.

[Wave three](https://github.com/monocap-tech/canonical-return/actions/runs/49704825728) was in progress on 872e85672fdb907073b337ddd5cd4c302c2dfa22, job 153110761474. Workflow blob 6e11c3301199855faeb3e218cbf0bee4020973e4. Request blob 7c19acaec84858964b3612301f5b13c42a51a9bd. S1-overlap-003, S2-overlap-003 and S1-overlap-004 pending. One worker, zero retries. Do not redispatch.

Recover live run and job first. Require successful native log audit, artifact and digest match, receipt readback, independent replay and immutable checkpoint before counting coverage. All finite-sum, numerical and admission holds remain in force.
