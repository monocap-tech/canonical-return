# CR-ALP-049 V columns attached to Short.Frame — kernel receipt (2026-12-25)

**PASS_TYPED_COLUMN_ATTACHMENT_049_TO_SHORT_FRAME. H/FORM_ATTACHMENT_OPEN. CHECKS_AND_PSD_HALTED.**

Closes stop item 3 of `NATIVE_COORDINATE_BRIDGE_KERNEL_BLOCKER_20261222.md` in its typed form.

- Kernel runs: https://github.com/monocap-tech/canonical-return/actions/runs/51831662895 (pinned Short closure, all 30 modules PASS, NATIVE_SHORT_IMPORT_PASS) and https://github.com/monocap-tech/canonical-return/actions/runs/51831663014 (Mathlib-only `NativePivotBasis`). Both success, attempt 1.
- Verified source commit: `b509f14` (branch `formalization/cr-alp-native-checks-closure`), same pinned weil-lab checkout as `NATIVE_SHORT_IMPORT_KERNEL_RECEIPT_20261225.md`.
- New sources: `formalization/cr-alp/NativePivotBasis.lean` (6 named theorems), `formalization/cr-alp/NativeRowAttachment.lean` (16 named theorems). Every named declaration: `[propext, Classical.choice, Quot.sound]`; no `sorryAx` in either log.

## Typed dictionary (source reading, then kernel-checked where stated)

The Dec 22 candidate `row_i(Short.projEl F p) = V049[i,p]` had the wrong type and is withdrawn. Source facts:

1. `cr_alp_046_full_finite.py` `build(k)`: projects each low mode, `Πe_j = e_j - (c_j/B) b`, then `convert` gives the basis `w_j = Πe_j - (c_j/c_k) Πe_k` (j ≠ k), `u_k = Πe_k`, saved in order `ids = [k+2, k+4, ..., k]` (`cr_alp_046_check_saved.py` asserts this order). The pivot mode `k` (1 even, 2 odd) is the **last** coordinate.
2. `cr_alp_049_trial_inverse.py`: `H` is 046's interval Gram in that basis and `V` is a rational coefficient matrix with `VᵀHV ≈ I`; the tail code's `coef`/`bcoef` is exactly the AQ2 `adjusted`/`sourcePole` recipe. `cr_alp_123aq2_frozen_response_audit.py` uses the same basis (`raw` rows, pivot `k`, `low = ids`) on `Vt = V·perm·LDL`.
3. Scalars: 046 `c(j) = 2 b0 ν_j/(√a(ν_j²+1/4))` with `b0 = cosh(a/2)` (k=1) or `-sinh(a/2)` (k=2), and `Bmass = sinh a ± a`. These are the closed forms Lean already proves for `Short.c` and `Short.Bp` (`Assemble.c_mode`, `Assemble.Bp_eq`, with `Entries.P e (-a)`).

So column `p` of `V` (saved order) is the literal vector `∑_q V[q,p] • basis049 F 0 (finRotate q)`.

## Kernel-checked statements

- `NativePivotBasis.physicalColumn_eq_sum`: the AQ2 recipe assembles `∑ x_i • pivotVec_i` (any real module).
- `NativePivotBasis.pivotVec_of_proj` / `NativeRowAttachment.basis049_eq_projEl`: the basis equals 046's `convert` of `Short.projEl`.
- `NativePivotBasis.transformed_column`: the `Vt = V·perm·LDL` column is the LDL combination of permuted 049 columns.
- `NativeRowAttachment.even_source_index`, `odd_source_index`: saved positions carry modes `[3,5,…,85,1]` and `[4,6,…,84,2]`.
- `NativeRowAttachment.source_column_even/odd`: the 049 column in saved order equals `aq2Physical` of its frame-order coefficients, pivot at frame index 0.
- `NativeRowAttachment.c_even/odd`, `Bp_even/odd`, `cm_ne_zero`, `even/odd_pivot_ne`: 046 scalars are Short's, and the pivot moment is nonzero.
- `NativeRowAttachment.column_moment_null_even/odd`: **for every real coefficient vector**, `m F (aq2Physical F x 0) = 0` in both literal frames, with no hypothesis.

## Still open

1. `H` attachment: that 046's interval entries (`Hss`, `Hb`, `Hbb`, `convert`) enclose the literal form `Assemble.Bs` on `basis049`, so 049's `VᵀHV ≈ I` and AQ2 matrix tests transfer. The source formulas are inherited analytic premises, not kernel-certified.
2. `Emat/Gp/resid/E0`, `Checks` objects and every PSD field stay **HALTED** until (1).
3. The numeric `V`, `perm`, `LDL` packets are not read by Lean in this step; the theorems hold for all real coefficient vectors, so they cover them.

This is an execution-local receipt, not an admitted theorem or global Weil-positivity claim.
