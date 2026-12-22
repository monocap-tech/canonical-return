# AP3/AQ2 → Short.Frame coordinate bridge: kernel boundary (2026-12-22)

Status: **IMPLEMENTED_CONDITIONAL_BRIDGE / BLOCKED_NATIVE_IMPORT / RAW_ENTRY_ATTACHMENT_OPEN**.

## Source and frozen scope

- Repository: `monocap-tech/canonical-return`; branch `formalization/cr-alp-native-checks-closure`.
- Producer: `src/audits/cr_alp_123aq2_frozen_response_audit.py`, particularly `Vt[i,j] = ∑_l VV[i][perm[l]]*LT[l][j]`, with original `cr_alp_049/result_{k}.json` V data.
- Actual receiver: `formalization/cr-alp/Short.lean`, `Frame`, `projEl`; `Checks.lean` contains `Emat`, `Gp`, `resid`, `E0`.
- New additive source: `formalization/cr-alp/NativeCoordinateBridge.lean`. It defines `physicalColumn`, proves formal linear transfer conditional on `raw_entry_attachment`, and makes **no** concrete AP3/AQ2 `Checks` or PSD claim.
- No dimensional or index agreement is substituted for mathematical coordinate equality.

## Exact first missing source-to-physical equality

For each sector, fixed source entry `V^{049}[i,p]`, and each low-column index `p`, first establish

```
row i (Short.projEl F p) = V049[i,p]
```

for a **specified physical row functional** `row i` matching the source 049 convention. Only after identifying the 049 row functionals and their norm/mass/phase conventions may the already-proved generic linear transfer be instantiated:

```
row i (physicalColumn F perm LDL j)
  = ∑ k, V049[i,perm k] * LDL[k,j].
```

This is a *proposed* equality requiring exact original 049 row semantics. The source 049 V matrix has been verified as point-rational by AQ2; that alone does **not** show it equals a literal L² pairing against `Short.projEl`. If the historical V data are approximations, use rational interval enclosure rather than equality, with error propagated through the transformation and whitening.

## Source clarification (subsequent audit)

The original CR-ALP-049 GitHub research record explicitly calls `V` a **rational finite trial inverse**, with `X = F Y` and a finite energy congruence accuracy bound. Therefore `V049[i,p]` cannot be unconditionally equated to `row_i(Short.projEl F p)`: it belongs to a Galerkin trial/normalization construction, and a physical-row functional of matching type has not been identified.

The formula `row_i(projEl F p) = V049[i,p]` above is a **candidate hypothesis only**, not an adopted mathematical requirement or a proved equality. The correct initial source-to-native obligation is a *typed* dictionary specifying which 049 matrix object, if any, represents the physical `projEl` column. For any rational approximation, the first admissible proof is an entrywise enclosure, propagated using `NativeCoordinateEnclosure.transform_error_le`. That standalone lemma does not assert source physical attachment.

The standalone enclosure kernel CI is `cr-alp-coordinate-enclosure-kernel.yml`, run [51162544917](https://github.com/monocap-tech/canonical-return/actions/runs/51162544917). Do not claim PASS without inspecting its terminal job and named axiom output.

## Kernel execution and failures

- Commit `9dfff439616158a0e4dfd5ed1e6289773b24d2c6`; run [51108790073](https://github.com/monocap-tech/canonical-return/actions/runs/51108790073) failed **before compilation**: invalid generated `lakefile.toml` Lake DSL.
- Repaired bootstrap to `lakefile.lean` at commit `268e5694152c8f558c508ab6cbff13ca55cedf64`.
- Run [51108983056](https://github.com/monocap-tech/canonical-return/actions/runs/51108983056) downloaded the pinned Lean 4.34.0 / Mathlib cache, then failed during compilation: `unknown module prefix 'Short'`. The generated one-target Lake build did not compile the prerequisite `Short.olean`.
- `Short.lean` imports `TailWire`; `TailWire` imports `TailCore` and `Attachment`; `Attachment` imports `ReturnBridge`; `ReturnBridge` imports `WeilDefect.MasterReturn.LogCarrierSignedRadical`, `WeilDefect.MasterReturn.LogCarrierBridge`, and `WeilDefect.Arithmetic.ActualZetaArchimedeanCoordinates`. A source-faithful native project build must pin an original checkout providing these declarations and compile the full import closure; the temporary single-module Lake project is insufficient.
- **No kernel PASS is claimed.** Compiler failures are execution blockers, not counterexamples to the mathematical equality.

## Stop / handoff

1. Resolve genuine `Short.lean` transitive import closure against an exact native Weil-Lab source commit; do not replace missing theorems with axioms, placeholder modules, or synthetic `Frame`.
2. Re-run actual Lean kernel and inspect both named axiom reports, with no `sorryAx`, `admit`, or `native_decide` bypass.
3. Identify `cr_alp_049` physical row semantics, then prove exact raw-column attachment or a one-sided enclosure.
4. Keep `Emat/Gp/resid/E0` attachment, `Checks` construction, and all downstream PSD obligations **HALTED** until these gates are closed.

This document is an execution-local handoff, not an admitted theorem or global Weil-positivity claim.
