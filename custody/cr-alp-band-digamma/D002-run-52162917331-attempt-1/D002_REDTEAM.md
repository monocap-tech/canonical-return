# CR-ALP band digamma values, batch D002 — pre-activation review (2026-12-27)

Purpose: enclosures of Re and Im of Mathlib `Complex.digamma(1/4 + i nu_j/2)` and of the real part of its derivative, nu_j = j pi/(11/5), for the CR-ALP-049 band modes j = 86..205 (120 frequencies), as batches A001, L001, F001 and D001 gave them for j = 1..85.

One combined run: each of 24 shards (at most 10 in parallel) compiles the shared receivers, then AtanJ and LogJ, PsiJ and DigJ for its five frequencies. Receivers (BulkAtanReceiver, BulkLogReceiver, BulkPsiReceiver, PsiBer, PsiBerLink, BulkPsiRealReceiver, DigammaBound, DigammaLink) are the accepted ones; PsiBerLink comes from the authenticated R001 preparation and PsiBer must equal the F001 hash.

Generators: generate_band.py runs the accepted generate_bulk_atan.py, generate_bulk_log.py, generate_bulk_psi.py and generate_digamma.py with only the frequency range changed by an exact counted replacement. Every check inside them still runs: each atan and log result equals the 046 routine's endpoints, each Euler-Maclaurin expression equals the 046 psi_pair endpoints minus the 10^50 widening.

Executed before activation, outside Lean (2026-12-27): all four generators over j = 86..205 (atan arguments stay at most 1/3; one logarithm reduction class, k = 18); PsiBer equal to F001; JavaScript BigInt replay of the Euler-Maclaurin expressions INDEPENDENT_BULK_PSI_PASS for 120 frequencies.

Expected cost from D001: about 400 seconds of compiling per frequency, three at a time.

Limits: self-review, not independent. The generated DigReal.lean is in the manifest but not compiled (the real arguments are D001's). A pass says nothing about the band coefficients, the fit, residual or tail bounds of 049, or positivity.
