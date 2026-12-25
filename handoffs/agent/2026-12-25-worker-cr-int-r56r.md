# Worker packet: CR-INT R5.6r BN energy intervals at BO precision

Format: monocap-tech/provenance (private) protocols/PROVIDER_NEUTRAL_CONTINUATION_v0_1.md, plus status and unchecked fields. Agent record only; changes no native ledger, gate or claim level. Not an admission.

```yaml
packet_id: CR-INT-R56R-BNHP-20261225-1
status: SUBMITTED
submitted_utc: 2026-12-25T21:11:00Z
claimed_utc: 2026-12-25T21:07:57Z
role: worker (owner-directed session; owner ask Dec 25 21:04 UTC, "All four", item 2: BO lifts and their normalization)
repository: monocap-tech/canonical-return
branch: research/cr-int-w02-r56b-executed-source-range
branch_head_at_claim: 745e9fa4355f362d66ef3ebaa082ea507e4289ed
parent: R5.6q evidence c9de0537/31bebae7, run 51840244243, packet handoffs/agent/2026-12-25-worker-cr-int-r56q.md (SUBMITTED)
target: >
  BO lift/normalization input: R4.38 open item "independent BN signed-energy enclosure acceptance", at the
  1e-73 scale BO's normalizer (norm up to 7e28) needs. BO's congruence itself was replayed literally by R4.38-R4.40.
  Derivation: custody/w02-int/r56r-bn-energy-highprecision/derivation.md.
standing: CONDITIONAL, promotion WITHHELD, standing conditional index <=202 (unchanged)
local_preflight: >
  Local runs 2026-12-25: all 10011 even and 9730 odd entries inside the archived intervals, at about the interval
  centers (minimum margin 0.4985 and 0.49999998 of the width). Without exponential terms or with log 2pi: 0 inside.
run:
  run: https://github.com/monocap-tech/canonical-return/actions/runs/51848200811
  attempt: 1
  head_sha: 416e3f01
  jobs: 160294598839 audit (even) success; 160294599180 audit (odd) success
  evidence_commits: fcf32dcb (even), 2a35c50d (odd)
  result: >
    Both parities PASS_BN_ENERGY_INTERVALS_CONTAIN_INDEPENDENT_HIGH_PRECISION_VALUES. Every lower-triangle entry
    (10011 even, 9730 odd) of the archived 10^-110 BN intervals (width up to 3.5e-73) contains the independent
    140-digit value, at the interval center (minimum margin 0.4985 even, 0.49999998 odd of the width).
    Without the exponential image terms, or with log 2pi, 0 entries land inside.
statement_obtained: >
  The BN signed-energy intervals that BO's joint lifts and energy congruence consume contain the values of the
  BN formula computed independently at 140 digits; R5.6q showed that formula equals the Weil line form within 1e-8.
  With R4.38-R4.40's literal replay of the congruence on these intervals, the BO normalization input is supported
  at the precision its normalizer needs. High-precision floating evidence, not a directed enclosure, not Lean.
grh: INDEPENDENT
remaining_per_lane: proof of the AF Neumann identity and a directed independent enclosure; correctors (R4.41-R4.43), finite action and tails (R4.45), terminal transport (R4.46c); exceptional-sector reduction 240 to 202 and Lean
next_permitted_operation: next outer-lift link, the corrector coefficients and moment chain (R4.41-R4.43); not yet derived. Audit of this packet.
unchecked: artifact zips (download blocked; result.json read from git); BO congruence not re-implemented here (R4.38-R4.40 replays stand); independent audit pending.
```
