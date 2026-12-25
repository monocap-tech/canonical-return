# Worker packet: CR-INT R5.6p source normalization against the Weil explicit formula

Format: monocap-tech/provenance (private) protocols/PROVIDER_NEUTRAL_CONTINUATION_v0_1.md, plus status and unchecked fields. Agent record only; changes no native ledger, gate or claim level. Not an admission.

```yaml
packet_id: CR-INT-R56P-SOURCENORM-20261225-1
status: IN-PROGRESS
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
next_permitted_operation: read the native run's job and custodied result.json; record the result here.
unchecked: native run; artifact download (blocked by network).
```
