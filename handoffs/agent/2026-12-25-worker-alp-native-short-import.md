# Worker packet: CR-ALP native checks, Short.Frame import gate

- item: CR-ALP native checks closure (owner asked for this lane on 2026-12-25 17:51 UTC, in parallel with IV106)
- branch: formalization/cr-alp-native-checks-closure
- status: IN-PROGRESS
- claimed_utc: 2026-12-25T17:56:58Z
- base head: e5ac62ed3552094fd21ee73ab9d0bf6a9cbd7c42 (2026-12-22 18:29 PST)

## Gate being closed

`formalization/cr-alp/NATIVE_COORDINATE_BRIDGE_KERNEL_BLOCKER_20261222.md`, stop item 1:
resolve the genuine `Short.lean` import closure (TailWire, TailCore, Attachment,
ReturnBridge, pinned WeilDefect modules) against an exact weil-lab commit, then
re-run the kernel with named axiom reports.

## Pinned checkout used

The recipe already proven by `.github/workflows/cr-alp-tail-wire.yml` T032,
run 46350052150 (success, source d9d9af433e2f04016682cc874b13d0ba44f8fa58,
receipt custody/cr-alp-tail-wire/T032-run-46350052150-attempt-1 status
NATIVE_TAIL_WIRE_PASS, Short PASS with 8 named axiom audits):
weil-lab 5a9e4d5752d7a16b60380d68a5901e7b3c01f719, RETURN closure assembled at
f2e8ec89ae4bf8687a652b299b730d6d1baa43f7, Lean v4.34.0, mathlib
5ed2965256430c3649e86755f9576b54eca72435.
All 25 closure sources on this branch have the same sha256 as in that receipt
(checked locally 2026-12-25 17:56 UTC).

## Step

New source-scoped workflow `cr-alp-native-short-import-kernel.yml` and driver
`native_short_import_ci.py`: recompile the 25-module closure in the T032 order,
then NativePivotCoordinate, NativeCoordinateBridge, NativePhysicalPivot, with the
named axiom audit (allowed: propext, Classical.choice, Quot.sound).
No weil-lab change; no placeholder modules.

Result: pending first run.
