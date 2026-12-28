# Worker packet: CR-INT R5.7b closed-form rows and Arb check of every finite-head row (plan steps 1 and 2)

Format: monocap-tech/provenance (private) protocols/PROVIDER_NEUTRAL_CONTINUATION_v0_1.md, plus status and unchecked fields. Agent record only; changes no native ledger, gate or claim level. Not an admission.

```yaml
packet_id: CR-INT-R57B-ARB-ROWS-20261228-1
status: SUBMITTED
submitted_utc: 2026-12-28T19:45:00Z
claimed_utc: 2026-12-28T18:40:00Z
role: worker (owner-directed session; task handed over by the owner from the Tasks page on Dec 28; local runs only, no CI)
repository: monocap-tech/canonical-return
branch: research/cr-int-w02-r56b-executed-source-range
branch_head_at_claim: a1429ac
plan: project file weil/cr-int/enclosure-lean-plan-2026-12-27.md, steps 1 (row derivation) and 2 (rigorous containment sweep)
standing: CONDITIONAL, promotion WITHHELD, standing conditional index <=202 (unchanged)
derivation: >
  custody/w02-int/r57b-arb-row-containment/derivation.md. q0(e_m/sqrt M_m, v_i) for every Neumann row in closed form:
  digamma divided difference 32(D_m-D_n)/(pi^2(m^2-n^2)), D(w) = w Im psi(1/4+iw/2)/2 + w sum (log q/sqrt k) sin(w log k);
  diagonal M(Re psi - log pi) + Im psi/(2w) + Re psi'/4 minus the prime diagonal; image series
  -(-1)^p sum_{k>=1} 2a_k^2 e^{-4a_k}/(a_k^2+w_m^2)[1/(a_k^2+w_n^2) - r_i/(a_k^2+w_p^2)], a_k=(4k+1)/2, whose k=0
  term vanishes for pole-null lifts. Truncation after k=39 leaves at most 5.8e-140 per entry. Parities decouple.
  Term-by-term integration justified by a uniform log bound on the digamma partial sums. This is what bq_action.py
  evaluates, so the archived rows are this closed form for every m. Paper proof, not Lean.
check:
  script: custody/w02-int/audits/w02_r57b_arb_rows.py (python-flint 0.9.0 Arb, 192 bits; shares no code with bn_energy.py or bq_action.py)
  inputs: same assembly and pins as w02_r445b_finite_action.py; frozen action sha256 527108dc... (even 8193x249), 1f651dc8... (odd 32768x503)
  test: per column block, Frobenius distance upper bound (Arb action x exact coefficients vs frozen centers) plus ||action||_F x coefficient error, below the block's original finite_error
  even: PASS, all 8193 rows (m 0..16384), 2,040,057 entries, max |Arb - frozen| 1.0e-12 (output grid), max radius 4.6e-25, worst block ratio 0.0016, 19 s
  odd: PASS, all 32768 rows (m 1..65535), 16,482,304 entries, max |Arb - frozen| 1.0e-12, max radius 2.0e-24, worst block ratio 0.0008, 172 s
  controls: >
    halved primes and no image series FAIL on rows 0-63 and the last 64 rows of both parities; log 2pi FAIL on rows 0-63
    of both parities; on the last rows log 2pi cannot discriminate (no row index meets a lift index, Gram block zero), as in R5.6s.
    Records under custody/w02-int/r57b-arb-row-containment/controls/.
  where: local run on the session's cloud machine, 2026-12-28; no CI, no workflow added
statement_obtained: >
  Every entry of the frozen finite-head action (even 8193x249, odd 32768x503) equals the Weil line form
  q0(e_m/sqrt M_m, v_i) applied to the exact coefficients within 1.2e-9 Frobenius per block, inside every original block
  budget, by rigorous ball arithmetic, given the closed-form derivation (paper) and the pinned inputs.
grh: INDEPENDENT
unchecked:
  - The derivation is not formalized; independent audit pending.
  - Rows beyond the cutoff (tail lemma R5.6t) and the scalar constants of R5.6p/r/t/w (plan step 3).
  - The python-flint/Arb library itself and Python's integer arithmetic are trusted.
next: plan step 3 (Arb re-dos of R5.6p/r/t/w scalars), then Auditor pass on R5.7a and R5.7b. CI not needed for steps 1-2.
```
