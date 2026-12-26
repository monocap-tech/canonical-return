# Worker packet: CR-INT R5.6t structured tail lemma against the actual action

Format: monocap-tech/provenance (private) protocols/PROVIDER_NEUTRAL_CONTINUATION_v0_1.md, plus status and unchecked fields. Agent record only; changes no native ledger, gate or claim level. Not an admission.

```yaml
packet_id: CR-INT-R56T-TAIL-20261226-1
status: SUBMITTED
submitted_utc: 2026-12-26T06:50:00Z
claimed_utc: 2026-12-26T06:46:16Z
role: worker (owner-directed session; owner ask Dec 26 06:43 UTC "Go on": finite action and tails)
repository: monocap-tech/canonical-return
branch: research/cr-int-w02-r56b-executed-source-range
branch_head_at_claim: d2e7d84ca7ef131d291ca938b1b08bd4d6c4219d
parent: R5.6s evidence 9bc15c1c/acfb774f/5632df60/0283d401, run 51866202531 (finite-action rows to m=4511 match the line form)
target: >
  R4.45 limitation "inherited signed source and tail lemma": test the lemma's pointwise bound against actual action
  rows past the cutoff. Derivation: custody/w02-int/r56t-tail-lemma/derivation.md.
standing: CONDITIONAL, promotion WITHHELD, standing conditional index <=202 (unchanged)
local_preflight: >
  Local run 2026-12-26 odd, rows 65537-65551: constraint rows M0,H0,M1,H1 = 1e-54; action row norms 4e-11 to 5.9e-10
  against a bound of 4.47e-9 (ratio at most 0.131); raw uncancelled entry scale about 5e-3.
run:
  run: https://github.com/monocap-tech/canonical-return/actions/runs/51911170051
  attempt: 1
  head_sha: 897c3cfd
  jobs: 160496557583 audit (even) success; 160496557768 audit (odd) success
  evidence_commits: e3bca8ac (even), 18bb674d (odd)
  result: >
    Both parities PASS_TAIL_LEMMA_BOUNDS_ACTUAL_ACTION_ROWS. Constraint rows M0,H0,M1,H1 at 1e-54 for the archived
    corrector coefficients. Even: 32 rows at m=16386, 65536, 262144, 1048576 (8 each); odd: 24 rows at m=65537,
    262145, 1048577. Every actual row norm is below the lemma bound: largest ratio 0.193 even, 0.150 odd
    (e.g. even m=16386 3.6e-7 vs 7.5e-6; odd m=1048577 8.5e-17 vs 4.2e-15). Raw uncancelled entry scale 3e-5 to 1e-2,
    so without the moment cancellation the bound would fail by many orders.
statement_obtained: >
  At every sampled row past the head cutoff, the actual normalized signed action (pinned bq_action rows, validated
  against the Weil line form by R5.6s) lies within the structured tail lemma's pointwise bound, with the moment rows
  and A recomputed independently at 120 digits. High-precision floating evidence, not an enclosure, not Lean.
grh: INDEPENDENT
remaining_per_lane: rows between samples; proof of the lemma and the squared-tail integration; terminal transport (R4.46c); exceptional-sector reduction 240 to 202 and Lean
next_permitted_operation: terminal transport to the 202 bound (R4.46c); not yet derived; owner decides whether to start. Audit of this packet.
unchecked: rows between samples; artifact zips (download blocked; result.json read from git); the lemma is tested, not proved; independent audit pending.
```
