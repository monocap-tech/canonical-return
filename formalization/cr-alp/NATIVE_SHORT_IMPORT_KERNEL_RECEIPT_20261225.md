# CR-ALP native checks: Short.Frame import gate kernel receipt (2026-12-25)

**PASS_SHORT_IMPORT_CLOSURE_AND_CONDITIONAL_NATIVE_LEMMAS. RAW_ENTRY_ATTACHMENT_OPEN. CHECKS_ATTACHMENT_AND_PSD_HALTED.**

Closes stop item 1 of `NATIVE_COORDINATE_BRIDGE_KERNEL_BLOCKER_20261222.md` and
retires the "do not claim kernel verification" note on `NativePhysicalPivot.lean`
in `NATIVE_TYPED_PHYSICAL_PIVOT_KERNEL_RECEIPT_20261222.md`. Those files are kept
as written; this receipt is the correction.

- Kernel run: https://github.com/monocap-tech/canonical-return/actions/runs/51829122872 (attempt 1, conclusion success)
- Workflow: `.github/workflows/cr-alp-native-short-import-kernel.yml`; driver `formalization/cr-alp/native_short_import_ci.py`
- Verified source commit: `e809b8f` (branch `formalization/cr-alp-native-checks-closure`)
- Pinned native checkout: weil-lab `5a9e4d5752d7a16b60380d68a5901e7b3c01f719`, RETURN closure assembled and checked out at `f2e8ec89ae4bf8687a652b299b730d6d1baa43f7`, RETURN109-L staged by its own `audit_l.py` (STAGE PASS L 23), Lean v4.34.0, mathlib `5ed2965256430c3649e86755f9576b54eca72435`. This is the same preparation as `cr-alp-tail-wire.yml` T032, run 46350052150 (NATIVE_TAIL_WIRE_PASS, Nov 30).
- All 25 closure modules (Receiver … TailWire, Short, … Checks) compiled with sources whose sha256 equals the T032 receipt; every named audit PASS.
- Native-checks modules, named axioms read from the job log, each `[propext, Classical.choice, Quot.sound]`, no `sorryAx` anywhere in the log:
  - `CRALP.NativePivotCoordinate.weighted_adjusted`, `aq2_pivot_moment_null`, `physicalColumn_moment_null`
  - `CRALP.NativeCoordinateBridge.physicalColumn_apply`, `producerColumn_eq_physical`
  - `CRALP.NativePhysicalPivot.aq2Physical_moment_null`

## Source repairs in this step

- Runs 51825452473 (RETURN109-L not staged; ReturnBridge could not import `LogCarrierSignedRadical`) and 51827225986 (whole Short closure PASS; `NativeCoordinateBridge` failed: `paritySub` unknown) are execution failures, not counterexamples.
- `NativeCoordinateBridge.lean` and `NativePhysicalPivot.lean`: added `CRALP.Assembly` to `open` (where `paritySub` lives). No statement changed.
- `cr-alp-coordinate-bridge-kernel.yml` set to manual-only; its single-module project cannot see `Short` (run 51108983056).

## Still open (unchanged)

1. Identify the CR-ALP-049 physical row semantics, then prove the raw-entry attachment or a one-sided enclosure (stop item 3). `producerColumn_eq_physical` remains conditional on `raw_entry_attachment`.
2. `Emat/Gp/resid/E0` attachment, `Checks` construction and all PSD obligations stay **HALTED**.
3. Artifact `cr-alp-native-short-import` bytes not read (download host blocked from this session); evidence is the job log.

This is an execution-local receipt, not an admitted theorem or global Weil-positivity claim.
