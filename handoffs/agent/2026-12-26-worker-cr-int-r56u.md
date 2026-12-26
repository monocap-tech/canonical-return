# Worker packet: CR-INT R5.6u terminal transport shift-action enclosures

Format: monocap-tech/provenance (private) protocols/PROVIDER_NEUTRAL_CONTINUATION_v0_1.md, plus status and unchecked fields. Agent record only; changes no native ledger, gate or claim level. Not an admission.

```yaml
packet_id: CR-INT-R56U-TRANSPORT-20261226-1
status: SUBMITTED
submitted_utc: 2026-12-26T18:24:00Z
claimed_utc: 2026-12-26T18:21:22Z
role: worker (owner-directed session; owner message in this task's thread Dec 26 18:17 UTC "Go on": transport to the 202 bound)
repository: monocap-tech/canonical-return
branch: research/cr-int-w02-r56b-executed-source-range
branch_head_at_claim: 6b32f9597fb92101e21ce00ba7178e43e952afdc
parent: R5.6t evidence e3bca8ac/18bb674d, run 51911170051, packet handoffs/agent/2026-12-26-worker-cr-int-r56t.md (SUBMITTED)
target: >
  R4.46c/R4.47 limitation "Gz/Gs and directed FFT integration enclosure premises reused": check the shift-action
  cell means (Zbar, eZbar) and the within-cell variance enclosure Gz from closed forms.
  Derivation: custody/w02-int/r56u-terminal-shift-transport/derivation.md.
standing: CONDITIONAL, promotion WITHHELD, standing conditional index <=202 (unchanged)
local_preflight: >
  Local runs 2026-12-26: even mean error 3.8e-11 vs eZbar 2.25e-10, min eig(Gz - exact) 3.7e-13 with exact/Gz 0.9999993;
  odd mean error 9.7e-11 vs 5.8e-10, min eig 2.3e-12, ratio 0.9999988. Factor 1 instead of 6/5: mean error 0.0115.
run:
  run: https://github.com/monocap-tech/canonical-return/actions/runs/51989064033
  attempt: 1
  head_sha: 2e0a5d74
  jobs: 160742820325 audit (even) success; 160742819999 audit (odd) success
  evidence_commits: 4d3b6663 (even), 5e5633a0 (odd)
  result: >
    Both parities PASS_TERMINAL_SHIFT_ACTION_MEANS_AND_GZ_HOLD. Even (262144 cells, 5 columns): exact-minus-archived
    mean 3.78e-11 <= eZbar 2.25e-10; min eig(Gz - exact within-cell Gram) 3.68e-13 >= 0, exact/Gz 0.9999993.
    Odd (131072 cells, 33 columns): 9.69e-11 <= 5.79e-10; min eig 2.32e-12, ratio 0.9999988.
    With factor 1 for 6/5 the mean misses by 0.0115 / 0.0110.
statement_obtained: >
  The terminal certificate's shift-action means and within-cell variance enclosure Gz contain the exact values computed
  from the translation semantics of z=(I+B)U with the Weil arithmetic weights, in both parities (float evaluation of
  exact closed forms). Not an enclosure, not Lean.
grh: INDEPENDENT
remaining_per_lane: Gs (receiver and surplus smooth parts) and the PV/PS cell averages; directed independent enclosure; Lean; the terminal Sylvester comparison and 240-to-202 bookkeeping stand on the exact R4.46c/R4.47 replays
next_permitted_operation: Gs and the PV/PS receiver and surplus cell averages of the terminal certificate; not yet derived; owner decides. Audit of this packet.
unchecked: Gs and PV/PS; artifact zips (download blocked; result.json read from git); independent audit pending.
```
