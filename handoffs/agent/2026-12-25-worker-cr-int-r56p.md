# Worker packet: CR-INT R5.6p source normalization against the Weil explicit formula

Format: monocap-tech/provenance (private) protocols/PROVIDER_NEUTRAL_CONTINUATION_v0_1.md, plus status and unchecked fields. Agent record only; changes no native ledger, gate or claim level. Not an admission.

```yaml
packet_id: CR-INT-R56P-SOURCENORM-20261225-1
status: SUBMITTED
submitted_utc: 2026-12-25T19:37:00Z
claimed_utc: 2026-12-25T19:30:12Z
role: worker (owner-directed session; owner ask Dec 25 19:06 UTC, "All three", item 1: signed Weil normalization and outer lift)
repository: monocap-tech/canonical-return
branch: research/cr-int-w02-r56b-executed-source-range
branch_head_at_claim: d67a3adf6be24bb936e6de160a5849f2e18cf353
parent: R5.6o evidence 2af71a11, run 51831373796, packet handoffs/agent/2026-12-25-worker-cr-int-r56o.md (SUBMITTED)
target: >
  First part of "original signed Weil normalization and outer lift/action chain": the source-form normalization
  that R5.6k left unadmitted. Derivation: custody/w02-int/r56p-source-normalization/derivation.md.
  The outer lift/action chain is a later step.
standing: CONDITIONAL, promotion WITHHELD, standing conditional index <=202 (unchanged)
local_preflight: >
  Full script run locally 2026-12-25: PASS. Line, circle and zero-side q0 agree within 7e-12 for all four test
  functions; wrong constants move it by 0.01 to 0.69; arrays sit 0.003 to 0.018 below the true diagonal.
run:
  run: https://github.com/monocap-tech/canonical-return/actions/runs/51836729817
  attempt: 1
  head_sha: 7224bd34
  job: 160257889469 audit success
  evidence_commit: 5a743314 (custody/w02-int/r56p-source-normalization/native/result.json)
  result: >
    PASS_SOURCE_NORMALIZATION_MATCHES_WEIL_EXPLICIT_FORMULA. am_prime.pp equals the 24 prime powers n<=54.
    414 zeros to height 700. For four pole-null test functions (even and odd, support half-widths 2 and 1.7),
    line q0, circle-plus-image q0 and the zero sum agree within 6.7e-12 (circle vs zeros within 3e-15).
    Each wrong constant (halved prime factor, log 2pi, psi shift 1/2) moves q0 by 0.010 to 0.69. Image term
    4.4e-8 to 4.9e-7, so the circle form needs it. AW floors sit 0.0027 to 0.018 below the true diagonal;
    AQ deficit and AS surplus bounds 0.0156 to 0.0166 below; unlisted coordinates j<5.6e7 have d_j >= 0.5158 > 1/2.
statement_obtained: >
  On the pole-null source, q0 with m_Gamma = Re psi(1/4+i xi/2) - log pi and kappa_n = log p/sqrt n over n<=54
  is the Weil explicit-formula functional sum_rho |fhat(gamma)|^2 (written classical derivation, section 1),
  and the literal AQ/AS/AW arrays encode that normalization (float check). Floating-point falsification
  evidence, not an enclosure, not Lean.
grh: INDEPENDENT (zeros enter only the test side, never a bound)
remaining_per_lane: outer lift/action chain (BO lifts, energy normalization, correctors, action, tails, terminal transport) attachment; exceptional-sector reduction 240 to 202 and Lean; proof-grade statement of the identification
next_permitted_operation: outer lift/action chain attachment (start from R4.38 BO lift replay and R4.39/R4.40 normalization receipts); not yet derived. Audit of this packet.
unchecked: artifact zip (download blocked by network; result.json read from git); the explicit-formula statement is cited, not re-proved; independent audit pending.
```
