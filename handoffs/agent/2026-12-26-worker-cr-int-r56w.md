# Worker packet: CR-INT R5.6w terminal receiver inputs

Format: monocap-tech/provenance (private) protocols/PROVIDER_NEUTRAL_CONTINUATION_v0_1.md, plus status and unchecked fields. Agent record only; changes no native ledger, gate or claim level. Not an admission.

```yaml
packet_id: CR-INT-R56W-RECEIVER-INPUTS-20261226-1
status: SUBMITTED
submitted_utc: 2026-12-26T19:50:00Z
claimed_utc: 2026-12-26T19:40:00Z
role: worker (owner-directed session; owner message relayed Dec 26 19:37 UTC "Check those two inputs": surplus weights and receiver coefficients)
repository: monocap-tech/canonical-return
branch: research/cr-int-w02-r56b-executed-source-range
branch_head_at_claim: 2d40965a69174e47f841429bc97b82b79f8784af
parent: R5.6v run 51995043050, packet handoffs/agent/2026-12-26-worker-cr-int-r56v.md (SUBMITTED)
target: >
  The two inputs R5.6v took as given: the surplus weights alpha and the receiver coefficients (Neumann, trig, pole),
  including the deficit dictionary weights and census behind the trig part.
  Derivation: custody/w02-int/r56w-receiver-inputs/derivation.md.
standing: CONDITIONAL, promotion WITHHELD, standing conditional index <=202 (unchanged)
local_preflight: >
  Local runs 2026-12-26, both PASS. Deficit weights exceed the true Weil deficit by at least 0.0053 (even 5081, odd 5143
  labels); no label below 56,000,000 with d<1/2 is missing; tail d >= 0.527 > 1/2. Surplus: min d-1/2 0.016,
  alpha margin >= 2.2e-4 (even) and 2.6e-4 (odd). Assembly matches to 1e-15; pole exact.
run:
  run: https://github.com/monocap-tech/canonical-return/actions/runs/51999073464
  attempt: 1
  head_sha: 82010f38
  jobs: 160774773851 audit (even) success; 160774773485 audit (odd) success
  evidence_commits: 0dc30b0d (even), 8c276c9b (odd)
  result: >
    Both parities PASS_TERMINAL_RECEIVER_INPUTS_HOLD. Deficit dictionary weights exceed the true Weil-symbol deficit
    (t-d_j)/t by at least 0.00533 (even 5081, odd 5143 labels); every label below 56,000,000 with d_j<1/2 is in the
    dictionary (5010 even, 5061 odd), and d >= 0.527 beyond. Surplus labels have d_j-1/2 >= 0.016 (even) / 0.0156 (odd)
    and alpha below 1-1/(2d_j) by at least 2.2e-4 / 2.6e-4. Neumann and trig coefficients match the authenticated
    action and dictionary assembly to 1e-15 relative; pole coefficients exact. Wrong sign of A fails 312 / 344 weights.
statement_obtained: >
  The terminal receiver's surplus weights and deficit weights are valid for the Weil circle symbol with the 24 prime
  powers, the deficit census below the 56,000,000 cutoff is complete with an analytic tail beyond, and the stored
  receiver coefficients are the authenticated action and dictionary times the frozen trial coordinates, in both
  parities (float evaluation). Not an enclosure, not Lean.
grh: INDEPENDENT
remaining_per_lane: action-row semantics beyond the R5.6s tiles and R5.6t tails; directed independent enclosure; Lean
next_permitted_operation: owner decides; audit of this packet.
unchecked: action-row semantics beyond R5.6s/R5.6t; directed enclosure; Lean; independent audit pending.
```
