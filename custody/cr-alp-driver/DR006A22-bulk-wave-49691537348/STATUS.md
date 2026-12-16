# DR006-A2.2 second bulk wave, 2026-12-15 PST

[Trial 49672947079](https://github.com/monocap-tech/canonical-return/actions/runs/49672947079) succeeded. The external auditor reconstructed all 129 source records and 608 declarations from native logs. The candidate matched the independently downloaded artifact byte for byte. [Receipt](../DR006A22-bulk-run-49672947079/receipts.json) readback blob ef6d1a09d37bdc9b23903cac700fa7be448812be. [Immutable checkpoint](../bulk-checkpoints/af783ace3d6fd7d82730c8d3c58bb268c7c478192ba2d00e5911c405d9e98d31.json) readback blob fb073b3997f9537de7e240f49d0d7d36120c1295. Independent replay verified **34/981 and 18/982**.

The trial bulk step took 953.05 seconds. The largest module RSS was 10,676,684 KiB. The parent process reported only 26,108 KiB. Keep one worker for this wave. Three serial chunks fit the estimated time budget with one upstream replay.

[Run 49691537348](https://github.com/monocap-tech/canonical-return/actions/runs/49691537348), job 153066219793, was in progress on 614eb1e1dc92a82ebccfd145e80c324299085449. Workflow blob 6e11c3301199855faeb3e218cbf0bee4020973e4. Request blob e4cc5a91da22e3d8d093c180f9158abf0e8ea33b. Initial attempt, zero retries. S2-overlap-001, S1-overlap-002 and S2-overlap-002 are pending. Do not redispatch.

Check the run and job before any action. Require exact native audit with tail_bulk_native_audit.py, artifact and digest comparison, permanent receipt readback, then independent replay with tail_bulk_verify.py and an immutable checkpoint. Preserve all mathematical, numerical and admission holds.
