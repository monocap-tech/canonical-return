# CR-ALP native Checks closure — execution cursor

Status: ACTIVE. No theorem admission is asserted by this file.

## Goal

Close the remaining native formalization boundary for the fixed collar a = 11/10 by constructing concrete

- `CRALP.Checks.Checks evenFrame (51/100) (43/100) (1/10^20)`
- `CRALP.Checks.Checks oddFrame (45/100) (39/100) (1/10^20)`

from authenticated AP3/AQ2 evidence, then apply `CRALP.Checks.fixed_collar_from_checks`.

## Frozen inputs

- AP3 result blob: `87af65fd9bb57ef6ecc2ad2276635a6ab4ad9508`
- AQ2 result blob: `beb5ae38d812634ca4deab6cbb5210719e3bde53`
- AP3 producer: `src/audits/cr_alp_123ap3_high_precision_replay.py`
- AQ2 producer: `src/audits/cr_alp_123aq2_frozen_response_audit.py`
- Lean checker: `formalization/cr-alp/Checks.lean`

## Exact open interface

For each sector instantiate Q, q, d, lam, mu, H, W, Wi, ord, kappa, p, beta and prove:

1. W * Wi = 1
2. kappa > 0 and beta >= 0
3. PSD(Emat - H)
4. PSD(kappa W^T H W - I)
5. PSD(p H - Gp)
6. PSD(beta H - resid resid^T)
7. cross_ratio
8. value_pos
9. U_le
10. beta_le

Use `psd_of_cert` for interval-enclosed PSD obligations. External programs may produce certificates but may not be trusted as axioms or Boolean proof bypasses.

## Immediate work order

1. Extract exact AP3/AQ2 coordinate/data dictionary and prove the coordinate correspondence to `Frame` / `Checks`.
2. Emit rational interval certificates for bE, cE, cm, far-tail constants, and the four PSD matrices.
3. Generate Lean data modules and kernel-check both `Checks` values.
4. State the closed fixed-collar theorem and compose the existing ReturnBridge.
5. Strict axiom audit: only propext, Classical.choice, Quot.sound; no sorry/admit/custom axiom/native_decide bypass.

FC-07 remains parked in parallel and is not modified by this branch.
