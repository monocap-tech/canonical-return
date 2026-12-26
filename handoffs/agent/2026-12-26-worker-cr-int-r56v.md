# Worker packet: CR-INT R5.6v terminal transport receiver and surplus enclosures

Format: monocap-tech/provenance (private) protocols/PROVIDER_NEUTRAL_CONTINUATION_v0_1.md, plus status and unchecked fields. Agent record only; changes no native ledger, gate or claim level. Not an admission.

```yaml
packet_id: CR-INT-R56V-RECEIVER-SURPLUS-20261226-1
status: CLAIMED
claimed_utc: 2026-12-26T18:53:00Z
role: worker (owner-directed session; owner message relayed Dec 26 18:51 UTC "Go on": check Gs and the PV/PS receiver and surplus parts)
repository: monocap-tech/canonical-return
branch: research/cr-int-w02-r56b-executed-source-range
branch_head_at_claim: a458b1f98a86d8ff9f163a6a966c2720b4442976
parent: R5.6u run 51989064033, packet handoffs/agent/2026-12-26-worker-cr-int-r56u.md (SUBMITTED)
target: >
  R4.46c/R4.47 limitation "Gz/Gs and directed FFT integration enclosure premises reused", remaining part after R5.6u:
  the receiver and surplus cell averages PV, PS, the surplus coefficients SC and the smooth variance bound Gs.
  Derivation: custody/w02-int/r56v-receiver-surplus-transport/derivation.md.
standing: CONDITIONAL, promotion WITHHELD, standing conditional index <=202 (unchanged)
local_preflight: >
  Local runs 2026-12-26. Even: SC relative diff 1.2e-15; PS error 2.31e-12 <= ePS 4.47e-12, PV 4.55e-12 <= ePV 8.94e-12,
  pointwise errors inside the floor windows [0,1] and [0,2] grid units; Var/Gs 0.060, min eig(Gs-Var) 4.2e-7.
  Odd: SC 1.4e-15; PS 5.77e-12 <= 1.15e-11, PV 1.15e-11 <= 2.30e-11; Var/Gs 0.0064, min eig(Gs-Var) 2.8e-9.
  Wrong pole function or alpha in place of alpha/(1-alpha): errors 0.005 to 0.15.
run: pending
unchecked: CI run; surplus weights (AS producer) and receiver coefficients as inputs; directed enclosure; Lean; independent audit pending.
```
