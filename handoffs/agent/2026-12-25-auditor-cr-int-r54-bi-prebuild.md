# Auditor packet: CR-INT R5.4 historical metric source bi_prebuild.py (recheck of a finished item)

Format: monocap-tech/provenance (private) protocols/PROVIDER_NEUTRAL_CONTINUATION_v0_1.md, plus verdict and unchecked fields. This packet is a readback record. AUDIT-PASS is an audit label, not an admission. It changes no native ledger, gate or claim level.

```yaml
packet_id: CR-INT-R54-BIPREBUILD-AUDIT-20261225-1
verdict: AUDIT-PASS (scoped to the recovery question below)
observed_utc: 2026-12-25T06:27:50Z
role: auditor
selection: >
  No Worker packet under handoffs/agent/ had status SUBMITTED on the four named branches at
  2026-12-25T06:2xZ: weil-lab formalization/f42-p07c-packed-pilot (bb527100) holds
  2026-12-25-worker-f42.md, status NEEDS-OWNER; weil-lab formalization/f41-nf690-moment-soundness
  (e57da24c) holds 2026-12-25-worker-f41.md, status OPEN; weil-lab
  research/iv-full-low-reconciliation-20261127 (31846140) and this branch (93676267) hold none.
  Rotation item (a), ALP DR006-A2.2, already has
  canonical-return research/cr-alp-122-fixed-collar-transfer-staged:handoffs/agent/2026-12-25-auditor-alp-dr006a22.md,
  so this run takes item (b).
repository: monocap-tech/canonical-return
jurisdiction: Canonical Return native custody (governance/CLAIMS.md, governance/WORKFLOW.md); no receiving gate touched
branch: research/cr-int-w02-r56b-executed-source-range
branch_head_at_observation: 936762675a843a6b14ae4ee5a25ec8d57d673fda
provenance_main_at_observation: b1a0c80d92c385c541af75e1e4a5705fbafd8b55
target_obligation: >
  Owner order item 6 (provenance registries/research_standing.json rank "6 — CR-INT",
  "CR-INT R5.4 historical metric source"): was the missing source
  custody/w02-int/r54d4c1-metric-lineage/sources/BI/even/bi_prebuild.py, cited by failed run
  49282064586, recovered?
naming_note: >
  Run 49282064586 is the R5.6b workflow (CR-INT R5.6b executed source and AZ range audit).
  "R5.4" refers to the R5.4d.4c1 metric-lineage custody directory that holds the file.
standing: certified-scoped readback (source-identity recovery only; no admission)

failed_run:
  run: https://github.com/monocap-tech/canonical-return/actions/runs/49282064586
  attempt: 1
  event: push
  head_sha: 273a2553a752342c3e4851dd29f9712b3f3eddd9
  conclusion: failure
  job: 151627176608 audit, failure
  failed_step: "6 Authenticate sources and verify integer range bounds"
  error: "FileNotFoundError: custody/w02-int/r54d4c1-metric-lineage/sources/BI/even/bi_prebuild.py (audit script line 50)"
  steps_7_8: upload-artifact success (artifact 16749220610, 1560 bytes, sha256:29b68c5f...6dcbe); Publish evidence success -> commit 90f60e8613b1c5df52cc91e896ef5624d3bd06ff, result.json status FAILED

finding_direct_cause: >
  The file was never absent from repository custody. It is present at the failing commit 273a2553
  (blob 826d476d18195a53c5699cb1e9cb9ac370d2315b) and was added on 2026-12-09 by bot commit
  931060a6dfb47cd0dc77f699145043ea063ee324 ("R5.4d.4c1 historical metric lineage evidence",
  from run 48236607686 attempt 1, success). The R5.6a inventory
  (custody/w02-int/r56a-acceptance-inventory/result.json, status PASS_STATIC_INVENTORY_WITH_OPEN_REACHABILITY,
  249 files) lists two identical copies (r53b-comparator-inventory and r54d4c1-metric-lineage,
  same sha256 3d97763f...6819c). The audit's sha256->entry map keeps the later entry, the r54d4c1
  path, but the workflow's sparse checkout at 273a2553 included only
  custody/w02-int/r53b-comparator-inventory/sources, so that path was not checked out.
  Cause: checkout scope, not a lost source.

repair:
  commit: e252db09f8afde7ae2d33fb3d9f99b71ca067cc3 ("R5.6b repair: admit complete static source inventory parent directories")
  diff_273a2553_to_e252db09: workflow sparse-checkout list only (+30/-2) plus the bot's FAILED result.json; audit script and all source files unchanged
  sources_unchanged: even bi_prebuild.py blob 826d476d... and odd bi_prebuild.py blob de202129... identical at 273a2553, e252db09 and branch head 93676267

recovery_run:
  run: https://github.com/monocap-tech/canonical-return/actions/runs/49498991572
  attempt: 1 (only attempt; workflow has 2 runs total)
  event: push
  head_sha: e252db09f8afde7ae2d33fb3d9f99b71ca067cc3
  conclusion: success
  job: 152384312022 audit, success; steps 1-8, 15-17 success, none skipped or failed
  artifact: 16858927095 r56b-executed-source-range, 3849 bytes, digest sha256:65096f493ef9eaf5e19189ffe864d3dab61fbad45da61ecdf630a48635b7d58d, expires 2027-03-15T08:36:16Z
  evidence_commit: c799bd297232d691418928dc1e892fc5a62b1ec7 (bot push e252db0..c799bd2 in the log)
  result_json_blob: 058dfa7a79ecf8157d0af0a8c8057b376dd3740c, identical at c799bd29 and branch head
  result_status: PASS_EXECUTED_SOURCE_AND_AZ_RANGE_AUDIT
  source_matches: >
    even and odd: 14 sources each (10 original_inventory, 4 adapted_native_source);
    bi_prebuild.py resolved to the r54d4c1 path, sha256 and git blob both match the inventory
    (even 3d97763f.../826d476d..., odd 0a6bb038.../de202129...).
    Receipt pins: even a1c316f3.../blob 209065d2..., 281 integer dots; odd cfb0af4b.../blob 0b8582b3..., 245 integer dots.

checks_done:
  - re-read both runs, attempts, jobs and steps from the REST API; read full logs of both
  - verified the sha256 and git blob of both bi_prebuild.py copies against the R5.6a inventory at e252db09
  - verified the file's introducing commit and run predate the failure (2026-12-09 vs 2026-12-14)
  - verified that the repair changed no source or audit logic, only checkout scope
  - local diagnostic replay: sparse worktree of e252db09 with the workflow's 32 paths, Python 3.13.18, numpy 2.5.3
    (workflow pins Python 3.12 / numpy 2.2.6); output result.json equal, as parsed JSON, to the c799bd29 receipt
  - refutation attempts: substituted source (no: hashes match inventory and receipt), recovery by edit after the
    failure (no: file unchanged since 931060a6), green job with failed inner step (no: step 6 success, status PASS),
    retried attempt hiding a failure (no: attempt 1 only)
  - GRH: the audit is source-hash authentication and integer range bounds; no use of GRH or its consequences found
  - axiom report: not applicable; no Lean declaration in this item (sorryAx check N/A)

unchecked:
  - artifact 16858927095 and 16749220610 bytes: download refused by this agent's network (blob storage host, HTTP 403); not retried
  - replay used a different Python/numpy version from the pins; it is diagnostic, not a native receipt
  - the mathematical content of R5.6b and later stages (R5.6c-R5.6n) was not audited
  - push access to weil-lab and canonical-return was not tested in this run (no push by instruction)

blockers: none for the recovery question
cross_repository_edges: none; no CR->IV claim (weil-lab #935 untouched)
stale_index: >
  provenance CURRENT_SITUATION.md (observed 2026-12-25T06:22:44Z) and registries/research_standing.json rank 6
  still describe the source as missing and point at failed run 49282064586; native evidence shows recovery by run
  49498991572 at c799bd29. Updating the index is the provenance owner's decision.
next_permitted_operation: >
  Owner: decide whether rank 6 is closed by run 49498991572 / c799bd29 and update the provenance index.
  The R5.6b receipt's own "remaining" list stays open: full dynamic helper closure outside R5.3b,
  AX/BI non-dot fixed-width accumulation, independent analytical and runtime verification, Lean.
forbidden_inference: >
  This packet does not admit R5.6b or any CR-INT result, does not change a claim level, and does not
  establish any CR->IV transfer, Weil positivity or RH.
```
