# CR-ALP coordinate enclosure: native Lean kernel receipt

**Result: PASS_FINITE_TRANSFORM_ENCLOSURE_ONLY. PHYSICAL_ATTACHMENT_OPEN. PSD_HALTED.**

- Native GitHub Actions run: https://github.com/monocap-tech/canonical-return/actions/runs/51211296217
- Verified source commit: `6b214c3050891f3c91caae287e82dd89db703dc9`
- Module: `formalization/cr-alp/NativeCoordinateEnclosure.lean`
- Lean toolchain: `leanprover/lean4:v4.34.0`
- Pinned Mathlib Git revision (workflow): `5ed2965256430c3649e86755f9576b54eca72435`
- Build: `Build completed successfully (8925 jobs).`
- Job conclusion: `success`
- Named declarations:
  - `CRALP.NativeCoordinateEnclosure.transform_error_le`
  - `CRALP.NativeCoordinateEnclosure.transform_interval`
- Both named axioms audits: `[propext, Classical.choice, Quot.sound]`. No `sorryAx`.

## What was proved

For any index permutation `perm`, real matrix `L`, physical coordinates `x`, rational candidate coordinates `xhat`, and per-coordinate radii `eps`, if `|x[p]-xhat[p]| ≤ eps[p]` for all source indices `p`, then each transformed column has error at most

`∑ k, eps[perm[k]] * |L[k,j]|`.

The companion theorem proves the two directed interval inequalities.

The result is conditional on raw-entry error enclosures supplied as explicit theorem hypotheses. It is **not** a proof that original CR-ALP-049 rational trial V equals `Short.Frame.projEl` or any actual physical coordinate.

## Earlier failure resolution

Run https://github.com/monocap-tech/canonical-return/actions/runs/51162544917 successfully compiled and printed permitted axiom reports but the workflow returned failure due to an incorrect grep format. Commit `6b214c3050891f3c91caae287e82dd89db703dc9` repaired the verifier; the above native run is the first successful end-to-end CI pass for this *independent abstract enclosure module*.

## Next gate — not discharged

Identify the exact physical interpretation of CR-ALP-049 `V` (which is described by the original producer history as a rational Galerkin trial matrix), build real source-to-physical entrywise enclosures, and resolve `Short.lean`'s actual import closure. Only then can the generic Lean transport theorem be instantiated with the authenticated AP3/AQ2 data. No `Checks` values, PSD admission, fixed-collar theorem, or RH proof is implied.
