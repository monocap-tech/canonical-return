# Worker packet: CR-INT R5.6n repair and re-run

Format: monocap-tech/provenance (private) protocols/PROVIDER_NEUTRAL_CONTINUATION_v0_1.md, plus status and unchecked fields. Agent record only; changes no native ledger, gate or claim level. Not an admission.

```yaml
packet_id: CR-INT-R56N-REPAIR-20261225-1
status: IN-PROGRESS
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

next_permitted_operation: read the re-run's jobs and custodied result.json for both parities; record the result here.
unchecked: everything after authentication (builders, norms, actions) until the re-run finishes; artifact downloads (blocked by network).
```
