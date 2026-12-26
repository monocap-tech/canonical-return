# Worker packet: CR-INT R5.6s corrector rows (BQ signed action) against the Weil line form

Format: monocap-tech/provenance (private) protocols/PROVIDER_NEUTRAL_CONTINUATION_v0_1.md, plus status and unchecked fields. Agent record only; changes no native ledger, gate or claim level. Not an admission.

```yaml
packet_id: CR-INT-R56S-CORRECTOR-20261225-1
status: SUBMITTED
submitted_utc: 2026-12-26T00:02:00Z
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
runs:
  first: >
    https://github.com/monocap-tech/canonical-return/actions/runs/51864808438 (head 3967ddbb): low tiles PASS;
    high tiles matched (max 7.9e-10) but my own discrimination assert failed, because the log 2pi shift is
    -log2 times the Gram block, which is zero when no row index meets a lift index. Evidence of that attempt:
    ac92dd20, fbb3b464, aba6c879, bf7722fd (status FAILED on the high tiles, recorded as is).
  repair: 6e1c76da applies the log 2pi check only where the Gram block is nonzero; the halved-prime check stays on every tile.
  second: >
    https://github.com/monocap-tech/canonical-return/actions/runs/51866202531 (head 6e1c76da), jobs 160352415646
    even-0, 160352415819 even-4000, 160352415861 odd-1, 160352415975 odd-4001: all success.
    Evidence 9bc15c1c, acfb774f, 5632df60, 0283d401.
  result: >
    All four tiles PASS_BQ_SIGNED_ACTION_ROWS_MATCH_WEIL_LINE_FORM. even m 0-510 (157 lifts, 40192 entries) max 2.5e-8;
    odd m 1-511 (155 lifts, 39680) max 2.5e-8; even m 4000-4510 max 7.7e-10; odd m 4001-4511 max 7.9e-10.
    Halved primes miss by 2.48 / 2.39 / 0.216 / 0.0118; log 2pi misses by 0.98 on the low tiles.
statement_obtained: >
  On these tiles the BQ rectangular signed action (direct and fast Euler–Maclaurin digamma, complex phase
  recurrence, factored exponential terms) equals q0(e_m/sqrt(mass), v_i) on the line, so the rows the corrector and
  receiver systems were solved against are the Weil form's action (floating check). Not an enclosure, not Lean.
grh: INDEPENDENT
remaining_per_lane: rows outside the tested tiles up to the 65536 cutoff; directed independent enclosure; action and tail acceptance (R4.45), terminal transport (R4.46c); exceptional-sector reduction 240 to 202 and Lean
next_permitted_operation: next link, finite action and structured tails (R4.45); not yet derived. Audit of this packet.
unchecked: other row ranges; artifact zips (download blocked; result.json read from git); corrector solves not re-checked (exact replays by R4.41-R4.43 stand); independent audit pending.
```
