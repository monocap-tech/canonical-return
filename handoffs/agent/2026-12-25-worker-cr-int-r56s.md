# Worker packet: CR-INT R5.6s corrector rows (BQ signed action) against the Weil line form

Format: monocap-tech/provenance (private) protocols/PROVIDER_NEUTRAL_CONTINUATION_v0_1.md, plus status and unchecked fields. Agent record only; changes no native ledger, gate or claim level. Not an admission.

```yaml
packet_id: CR-INT-R56S-CORRECTOR-20261225-1
status: IN-PROGRESS
claimed_utc: 2026-12-25T23:32:54Z
role: worker (owner-directed session; owner ask Dec 25 21:39 UTC "admit and start", item 2: start the correctors)
repository: monocap-tech/canonical-return
branch: research/cr-int-w02-r56b-executed-source-range
branch_head_at_claim: 0d2d7b290661981d5944a9c50993295db03dbbee
parent: R5.6r evidence fcf32dcb/2a35c50d, run 51848200811, packet handoffs/agent/2026-12-25-worker-cr-int-r56r.md (SUBMITTED)
target: >
  Corrector link: the rows of the corrector, receiver and head systems (R4.41-R4.44) come from bq_action.py;
  test them against the Weil line form. Derivation: custody/w02-int/r56s-corrector-action/derivation.md.
standing: CONDITIONAL, promotion WITHHELD, standing conditional index <=202 (unchanged)
local_preflight: >
  Local runs 2026-12-25: even m 0-510 (157 lifts) max difference 2.5e-8; odd m 1-511 (155 lifts) 2.5e-8, via the
  native script too. log 2pi / halved primes miss by 0.98 / 2.39. The m near 4000 tiles were not finished locally.
next_permitted_operation: read the native run's four jobs and custodied result.json files; record the result here.
unchecked: native run; m near 4000 tiles; artifact download (blocked by network).
```
