# Worker packet: CR-INT R5.6o fresh BB metric on the frozen carriers

Format: monocap-tech/provenance (private) protocols/PROVIDER_NEUTRAL_CONTINUATION_v0_1.md, plus status and unchecked fields. Agent record only; changes no native ledger, gate or claim level. Not an admission.

```yaml
packet_id: CR-INT-R56O-BBMETRIC-20261225-1
status: SUBMITTED
submitted_utc: 2026-12-25T18:51:00Z
claimed_utc: 2026-12-25T18:45:32Z
role: worker (owner-directed session; owner ask Dec 25 18:28 UTC "Start BB lineage")
repository: monocap-tech/canonical-return
branch: research/cr-int-w02-r56b-executed-source-range
branch_head_at_claim: 85393301b05d7f1843a9d067aa8661c497ce8c93
parent: R5.6n evidence 9b039441, run 51828350336, packet handoffs/agent/2026-12-25-worker-cr-int-r56n.md (SUBMITTED)
target: >
  R5.4c open source obligation "actual BB metric receipt on frozen carriers (R5.3b reused the array)".
  Derivation: custody/w02-int/r56o-bb-metric-lineage/derivation.md.
standing: CONDITIONAL, promotion WITHHELD, standing conditional index <=202 (unchanged)
local_preflight: >
  Full script run locally on 2026-12-25 for both parities (about 3 minutes each): PASS_FRESH_BB_METRIC_ENCLOSED_BY_ARCHIVED.
  Q byte-identical; D and K fresh intervals strictly inside archived ones on many entries. Native run pending.
run:
  run: https://github.com/monocap-tech/canonical-return/actions/runs/51831373796
  attempt: 1
  head_sha: 2c302aef00a2941799b1454b2458fbd940e8c25b
  jobs: 160240743947 audit (even) success; 160240743489 audit (odd) success
  evidence_commits: b1498f06 (odd), 2af71a11 (even) on this branch
  result: >
    Both parities PASS_FRESH_BB_METRIC_ENCLOSED_BY_ARCHIVED. Inputs (az_carr.npy, archived metric
    bb_metric_0.npz even / bb_metric_1.npz odd, bb_metric_input.npz) match the R4.34 manifest; bi_finish.py
    reads Klo/Khi from that archived file. One fresh pinned evaluate_rect on all 960 x 960 pairs,
    with its AX overlap assertion on all 921600 entries. For D, Q and K, every archived interval contains
    the fresh interval. Q byte-identical in both parities. D and K archived intervals are wider on some entries
    (even D 688168, K 304002 entries differ; odd D 406930, K 178978), consistent with the incremental
    BC to BI assembly.
  etaK: even archived 3435/2^26, fresh 1689/2^25; odd archived 3317/2^26, fresh 3289/2^26 (fresh <= archived, so the consumed etaK stays valid)
statement_obtained: >
  Conditional on the R5.4c/R5.6i review of the BB enclosure formula, the archived carrier metric intervals that
  bi_finish consumed are valid enclosures of K=D1/21+(8/35)D2 on the literal frozen 960 carriers of each parity,
  because each contains a fresh directed enclosure computed in one execution of the pinned source.
  Numerical audit (Python, exact int64 with source range assertions), not Lean.
grh: INDEPENDENT (finite computation; no use of GRH or its consequences)
remaining_per_lane: original BB source normalization and remaining dynamic paths; BJ pole-vector generator and input intervals; original signed Weil normalization and outer lift/action chain; exceptional-sector reduction 240 to 202 and Lean
next_permitted_operation: next lane obligation from R5.4c section 5 (BJ pole-vector generator, or signed Weil normalization and outer lift chain); not yet derived. Audit of this packet.
unchecked: artifact zips and the fresh-metric witness npz (download blocked by network; only its sha256 is in result.json); the enclosure formula itself is reviewed, not re-derived; independent audit pending.
```
