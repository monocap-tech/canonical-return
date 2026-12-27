# CR-INT Lean: negative index at most 202 (conditional)

Lean 4 package for steps 5 and 6 of the CR-INT plan (Dec 27, 2026). Pinned to
Lean v4.34.0 and Mathlib v4.34.0, like weil-lab, and independent of weil-lab's
lanes. Standing stays **conditional, index <= 202**.

## What is proved

- `CrInt.negativeRank_add_finrank_le` (`CrInt/IndexBound.lean`): the R4.32 sec. 3
  codimension argument. If `F : V -> D` has `d = finrank D`, `W : Z -> V` has
  `n = finrank Z` columns, `F ∘ W` is injective and `q (W z + h) >= l z >= 0`
  for all `z` and all `h` in `ker F`, then every negative witness of `q` has
  rank `k <= d - n`. Pure linear algebra; `V` may be infinite dimensional.
- `CrInt.coercive_of_comparison`: the R4.32 sec. 2 step, lower comparison plus
  BK's comparator with `beta <= 1 - 2 mu` gives `q >= mu Dfull` on `C`.
- `CrInt.Leven_posDef`, `CrInt.Lodd_posDef` (`CrInt/Main.lean`): the exact
  rational terminal matrices (5x5 even, 33x33 odd) are positive definite.
  The generated files `CrInt/Terminal/{Even,Odd}Data.lean` hold the exact `L`,
  the integer comparison `A = floor(L S) - n I`, and an exact `LDL^T` of
  `A - lower S I` with 5 + 33 = 38 positive pivots; `cert_check` re-checks all
  of it by kernel evaluation (`decide +kernel`), and `CrInt/Cert/Sound.lean`
  proves that a passing certificate gives `z^T L z >= lower |z|^2`.
- `CrInt.crInt_negativeIndex_le_202`: assembled over the reflection parities,
  `(121 - 5) + (119 - 33) = 202`.

Axioms: `propext`, `Classical.choice`, `Quot.sound` only (`scripts/PrintAxioms.lean`).
No `sorry`, no project axioms, no `native_decide`.

## What stays assumed

The analytic inputs are named hypotheses, fields of `ParityInputs` and
`ParitySplit`, not axioms: the signed Weil identity on the pole-null core, the
AP/AQ/AW/AY lower comparison, BK's beta, the BO/BQ lift construction (`lift_rank`),
the continuous inverse and the FFT/shift transport enclosures behind
`terminal_transport`, and reflection parity (`ParitySplit`). The Python CRT
products that produced the terminal matrices remain the computational
boundary. Nothing here bears on positivity or RH.

## Build

```
lake exe cache get   # where the Mathlib cache is reachable
lake build CrInt
lake env lean scripts/PrintAxioms.lean
```

Regenerate the terminal data from the repository root with
`python3 custody/w02-int/r57a-lean-terminal/export_terminal_lean.py lean/cr-int/CrInt/Terminal`
(needs the two source commits fetched; see the workflow
`.github/workflows/cr-int-w02-r57-lean.yml`, manual dispatch only).
