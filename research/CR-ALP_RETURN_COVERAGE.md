# Do the RETURN theorems cover CR-ALP's full-domain attachment?

2026-11-29 PT. Step 2 of the agreed order. Owner: "go" (08:01 PT).

**Verdict: yes for the function space and the formula on it. No for positivity and for the
even/odd split.** With a bridge compiled in Lean, the full-domain statement now follows from
strict positivity of the literal form on the nonzero real functions of the domain.

## What was compiled
`formalization/cr-alp/ReturnBridge.lean`, against weil-lab at
5a9e4d5752d7a16b60380d68a5901e7b3c01f719 (read only), assembled by RETURN's own scripts.
Actions run 46286067338, attempt 1: seven declarations, axioms propext, Classical.choice,
Quot.sound only. The same run rebuilt the closure and repeated the RETURN109-L named audit
(23 of 23). Log: custody/cr-alp-return-bridge/T001-run-46286067338-attempt-1/audit.txt.
Read back by the producing session only.

| Theorem (`CRALP.ReturnBridge.`) | Says |
|---|---|
| `real_embed` | every f in `Dom` is a vector of RETURN's carrier at a = 11/10 |
| `decompose` | every carrier vector is u + i v with u, v in `Dom` |
| `formula` | RETURN's `arithmeticForm` of u + i v equals `Wlit u + Wlit v` |
| `coercive_of_strict` | any a > 0: strict positivity on nonzero carrier vectors gives δ‖g‖² ≤ form |
| `carrier_coercive_of_real_positivity` | strict positivity of `Wlit` on nonzero real f gives coercivity for all complex vectors |
| `coercive_of_real_positivity` | the same hypothesis gives ε(‖f‖² + Elog f) ≤ `Wlit f` on `Dom` |
| `coercive_of_l2_bound` | an L² bound ‖f‖² ≤ K · `Wlit f` on `Dom` is enough |

RETURN supplies the closed-domain identity, the form as identity plus compact, the abstract
radical/gap equivalence, injectivity of the physical map, and Gamma bracket facts. The
bridge supplies the translation between the two sets of definitions.

## Consequences for the conditional theorem
- The Garding field of `CRALP.Assembly.Unproven` is not needed: coercivity comes from strict
  positivity. `Assembly.lean` is unchanged and still lists it.
- Complex functions and the match of `Wlit` with weil-lab `literatureRHS` are no longer gaps.
- The full-domain pole term needs no separate estimate for this purpose.

## Not covered
- Positivity. Nothing here bounds `Wlit` from below on any function.
- The even/odd split `Wlit (g + h) = Wlit g + Wlit h`. No reflection theorem was seen in the
  RETURN modules read, and the bridge proves none.
- `Dom` as a submodule, and the bilinear form B on it with B f f = `Wlit f`. Expected to be
  routine from RETURN's bounded operator; not written.
- The comparator and sector inequalities (`even`, `odd`), which are the substance.
- The two bridges between `Assembly.lean` and this file: no theorem yet feeds the sector
  coercivity into `coercive_of_l2_bound`.

## Dependence
The result holds relative to the pinned weil-lab commit. If CR-ALP is cited with it, cite
that commit. Nothing here uses or concerns GRH, and nothing here is progress on RH.

## Update: the split, D, B and the join are now proved
`formalization/cr-alp/Attachment.lean`, run 46287035661. The "Not covered" items on the
even/odd split, D, B and the join to `Assembly.lean` are closed there. None of these needed
RETURN beyond facts already used. Positivity and the sector inequalities remain open.
