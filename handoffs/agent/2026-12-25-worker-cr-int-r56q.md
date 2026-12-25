# Worker packet: CR-INT R5.6q BN signed energy against the Weil line form

Format: monocap-tech/provenance (private) protocols/PROVIDER_NEUTRAL_CONTINUATION_v0_1.md, plus status and unchecked fields. Agent record only; changes no native ledger, gate or claim level. Not an admission.

```yaml
packet_id: CR-INT-R56Q-BNENERGY-20261225-1
status: SUBMITTED
submitted_utc: 2026-12-25T20:08:00Z
claimed_utc: 2026-12-25T20:00:20Z
role: worker (owner-directed session; owner ask Dec 25 19:06 UTC, "All three", item 1: signed Weil normalization and outer lift)
repository: monocap-tech/canonical-return
branch: research/cr-int-w02-r56b-executed-source-range
branch_head_at_claim: 4eeade5199be79b7cc573d6d5f38c76e7d097b62
parent: R5.6p evidence 5a743314, run 51836729817, packet handoffs/agent/2026-12-25-worker-cr-int-r56p.md (SUBMITTED)
target: >
  First outer-lift link: the BN signed Neumann energy that BO's lifts and energy congruence consume equals the
  tested Weil line form on the pole-null lifts (R5.4d.4d open item "analytical identity of BN signed kernel").
  Derivation: custody/w02-int/r56q-bn-signed-energy/derivation.md.
standing: CONDITIONAL, promotion WITHHELD, standing conditional index <=202 (unchanged)
local_preflight: >
  Local runs 2026-12-25: even 19881 entries max difference 9.3e-9 (median 3.7e-10); odd prototype max 9.4e-9.
  log 2pi or halved primes miss by 1.4 and 4.1.
run:
  run: https://github.com/monocap-tech/canonical-return/actions/runs/51840244243
  attempt: 1
  head_sha: e2d2ae34
  jobs: 160269109422 audit (even) success; 160269109250 audit (odd) success
  evidence_commits: c9de0537 (even), 31bebae7 (odd)
  result: >
    Both parities PASS_BN_SIGNED_ENERGY_MATCHES_WEIL_LINE_FORM. Archive and energy files authenticated by the
    R5.4d.2 BN manifest; lift pole moments vanish. Even 19881 entries (141 lifts), max difference 9.3e-9,
    median 3.7e-10; odd 19321 entries (139 lifts), max 9.4e-9, median 2.4e-10, against archived values up to 15.5.
    log 2pi misses by 1.41/1.42 and halved primes by 4.15/3.75.
statement_obtained: >
  The BN complete signed Neumann energy on the pole-null extension lifts, built from the AF Neumann identity,
  equals the Weil line form of R5.6p on those lifts within 1e-8 in every entry (floating check). This attaches
  the energy consumed by the BO lifts and normalization to the Weil normalization. Not an enclosure, not Lean.
grh: INDEPENDENT
remaining_per_lane: BO joint lifts, energy congruence and coefficient allowances (R4.38-R4.40) beyond this energy identity; correctors, finite action, tails and terminal transport; exceptional-sector reduction 240 to 202 and Lean
next_permitted_operation: next outer-lift link (BO joint lifts and normalization congruence on this energy, R4.38-R4.40); not yet derived. Audit of this packet.
unchecked: artifact zips (download blocked; result.json read from git); the AF Neumann identity is tested, not re-proved; independent audit pending.
```
