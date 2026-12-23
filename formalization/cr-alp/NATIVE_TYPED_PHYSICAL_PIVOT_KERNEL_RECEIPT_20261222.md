# CR-ALP AQ2 typed physical pivot — Lean kernel receipt

**PASS_TYPED_PHYSICAL_MOMENT_TRANSFER_ONLY. NATIVE_SHORT_ATTACHMENT_UNVERIFIED. PSD_HALTED.**

- Kernel run: https://github.com/monocap-tech/canonical-return/actions/runs/51228104455
- Verified source commit: `6064f2f32065755fed51745c35fd6346169f246c`
- Source: `formalization/cr-alp/NativePivotCoordinate.lean`
- Build: `Build completed successfully (8925 jobs)`, workflow conclusion `success`.
- Axioms on each named theorem: `[propext, Classical.choice, Quot.sound]`; no `sorryAx`.
- Newly proven `CRALP.NativePivotCoordinate.physicalColumn_moment_null`.

## Proven typed interface

Let `E` be a real module, `basis : Fin n → E`, `pole : E`, `moment : E →ₗ[ℝ] ℝ`. Given exact basis moment values `moment (basis i)=c_i` and `moment pole=B`, and nonzero pivot `c_k` and `B`, the AQ2-adjusted physical column

```
physicalColumn = ∑_i adjusted(x,c,k)_i • basis_i
               + sourcePole(x,c,k,B) • pole
```

obeys `moment physicalColumn = 0`. The theorem is source-form algebra, conditional on basis moments.

## Actual Short.Frame instantiation

A source-level proposed native instantiation now exists at `formalization/cr-alp/NativePhysicalPivot.lean`. Its intended substitutions are `basis = Short.lowEl F`, `pole = Short.poleEl F`, `moment = Short.m F`, `c_i = Short.c F (F.idx i)`, `B=Short.Bp F`. Existing Short.lean supplies `m_low`, `m_pole`, and `Bp_pos`.

**Do not claim kernel verification of this native module.** Its import `Short` is unresolved under the current independent sandbox; `Short` transitively imports `TailWire`, `Attachment`, `ReturnBridge`, and pinned WeilDefect sources not yet authenticated as a buildable combined checkout.

No rational `CR-ALP-049 V` entry has been equated with a physical pairing. Concrete producer-to-physical entry enclosures, full native build, `Checks` objects, PSD and fixed-collar theorem remain open.
