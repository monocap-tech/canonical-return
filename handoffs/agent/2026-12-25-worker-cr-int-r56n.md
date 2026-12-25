# Worker packet: CR-INT R5.6n repair and re-run

Format: monocap-tech/provenance (private) protocols/PROVIDER_NEUTRAL_CONTINUATION_v0_1.md, plus status and unchecked fields. Agent record only; changes no native ledger, gate or claim level. Not an admission.

```yaml
packet_id: CR-INT-R56N-REPAIR-20261225-1
status: SUBMITTED
submitted_utc: 2026-12-25T18:31:00Z
claimed_utc: 2026-12-25T18:20:30Z
role: worker (owner-directed session; owner ask Dec 25 18:16 UTC "CR-INT, fix")
repository: monocap-tech/canonical-return
branch: research/cr-int-w02-r56b-executed-source-range
branch_head_at_claim: de7db50a1beab16c9254e31e4c32ac2e262fe5f3
target: R5.6n targeted V/Y norm and literal pole-action replay (custody/w02-int/r56n-vy-action-attachment/derivation.md)
standing: CONDITIONAL, promotion WITHHELD, standing conditional index <=202 (unchanged)

failed_run:
  run: https://github.com/monocap-tech/canonical-return/actions/runs/50698120061
  attempt: 1
  head_sha: 936762675a843a6b14ae4ee5a25ec8d57d673fda
  jobs: 156440528617 audit (even) failure; 156440528343 audit (odd) failure
  defect_1_script: >
    get() passed an absolute runner path to git show
    ("dc35fe37...:/home/runner/work/.../r56g-guarded-comparator/even/result.json", exit 128).
    Failed at script line 84, before any computation. Not a mathematical result.
  defect_2_publish: >
    Evidence push to a new per-run branch was refused by GitHub:
    "Unable to determine if workflow can be created or updated due to timeout; `workflows` scope may be required."
    So the FAILED result.json was never custodied.

repair:
  script: get() now converts the path to a repository-relative POSIX path before git show; nothing else changed.
  workflow: Publish step pushes evidence to the lane branch (as R5.6m run 50697760351 did) with fetch, rebase and retry, since the two parity jobs write disjoint folders in parallel.
  local_preflight: >
    Even parity, authentication section only (up to the first builder run), passed locally on 2026-12-25:
    R5.6m result blob, Z sha256, R5.6g source receipt dc35fe37 result.json blob, BD archive blob,
    BD builder hashes, R5.6g integer-product sources, AQ/AS/AW and az_carr hashes. Odd parity not preflighted.

rerun:
  run: https://github.com/monocap-tech/canonical-return/actions/runs/51828350336
  attempt: 1
  head_sha: cbe75694907d2440f19ca743806ffce6bdfb2414
  window_utc: 2026-12-25T18:20:55Z to 2026-12-25T18:27:08Z
  jobs: 160231125827 audit (even) success; 160231126331 audit (odd) success
  evidence_commits: b1dc8da0 (even), 9b039441 (odd, rebased onto even by the retry loop) on this branch
  result_even: >
    PASS_VY_NORMS_AND_LITERAL_POLE_ACTIONS. Source receipt dc35fe37. Grids and V byte-identical to R5.6g pins
    (V sha256 c37a3b3c...). V norm 3811419/2^20, Y norm 3580331/2^20, both equal to the R5.6m inherited bounds.
    Pole channel 5081 coordinates and constant cross column 5080 coordinates match the retained R5.6g correction literally.
    Action witness sha256 a43f1a8b...
  result_odd: >
    PASS_VY_NORMS_AND_LITERAL_POLE_ACTIONS. Source receipt d16f4e82. V sha256 1b2b57a8...; V norm 3856253/2^20,
    Y norm 1685833/2^19, equal to inherited bounds. Pole channel 5143 coordinates match literally.
    Action witness sha256 c085f19b...
statement_obtained: >
  For both parities, the pinned builders reproduce the R5.6g V proposal byte-for-byte, the reconstructed V and Y
  satisfy the admitted historical norm bounds by exact integer Cauchy-capped arithmetic, and the exact integer
  pole/constant actions t - V^T r + floor(8 Z^T(Y^T r - p)/35) reproduce every retained R5.6g correction coordinate.
  Y has no retained historical array, so this shows norm and action agreement, not Y byte identity.
  No accuracy premise on the floating Cholesky solve. Numerical audit (Python, exact integer checks), not Lean.
grh: INDEPENDENT (finite computation; no use of GRH or its consequences)
remaining_per_lane: original BB metric and remaining dynamic paths; original signed Weil normalization and outer lift/action chain; exceptional-sector reduction 240 to 202 and Lean
next_permitted_operation: next CR-INT intervention on the remaining list (BB metric lineage first); not yet derived. Audit of this packet.
unchecked: artifact zips (download blocked by network; custodied result.json read from git instead); trial-actions.npz bytes not re-read; independent audit pending.
```
