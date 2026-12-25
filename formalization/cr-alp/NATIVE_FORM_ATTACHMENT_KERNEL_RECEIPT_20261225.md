# CR-ALP-046 energy matrix H attached to the literal form — kernel receipt (2026-12-25)

**PASS_EXACT_H_ATTACHMENT_ON_046_BASIS_AND_049_COLUMNS. NUMERIC_ENCLOSURE_OF_ENTRIES_OPEN. CHECKS_AND_PSD_HALTED.**

- Kernel run: https://github.com/monocap-tech/canonical-return/actions/runs/51845447318 (attempt 1, success; pinned Short closure, 31 modules PASS, NATIVE_SHORT_IMPORT_PASS).
- Verified source commit: `3dffac2` (branch `formalization/cr-alp-native-checks-closure`); pinned weil-lab checkout as in `NATIVE_SHORT_IMPORT_KERNEL_RECEIPT_20261225.md`.
- New source: `formalization/cr-alp/NativeFormAttachment.lean`. Named theorems `proj_gram`, `basis_gram`, `column_gram`, `column_gram_even`, `column_gram_odd`: each `[propext, Classical.choice, Quot.sound]`; no `sorryAx` in the log.
- Failed runs on the way (proof-script errors, not counterexamples): 51840050598, 51842104074, 51843984801.

## Source reading

`src/audits/cr_alp_046_full_finite.py` (`Hss`, `build`) builds `H = convert(Hss - c_i/B Hb_j - c_j/B Hb_i + c_i c_j/B² Hbb)`. Its entries use the same named ingredients as Lean's literal entries in `Assemble.lean` (`gammaBracket` = 046 `G`, `R2s/E2s` = `R2`, `AI`, `Lam`, `EsP` = `Es`, `Kh` = `kk`, `jtail`, the same prime sums; `Assemble.B_entry` proves these equal the form `Wb`). The one structural difference: every Lean entry carries an extra pole rank-one term `2 sg e · m(f) · m(g)` (`cm` on modes, `Bm` on the pole) that 046 omits. `hss046`, `hb046`, `hbb046` are Lean's entries with that term removed; `hproj046` is 046's projected Gram; `conv046` is `convert`.

## Kernel-checked statements

- `proj_gram`: `Bs F (projEl F i) (projEl F j) = hproj046 F.even (F.idx i) (F.idx j)`. The omitted rank-one term cancels exactly on pole-null vectors, so 046 dropping it is correct there.
- `basis_gram`: the literal form on the 046 basis `basis049` equals `conv046 hproj046` with `lam = c_a/c_p`.
- `column_gram`: the literal form on two AQ2/049 columns is `∑ᵢ∑ⱼ xᵢ yⱼ · Bs(basisᵢ, basisⱼ)`.
- `column_gram_even/odd`: with no hypothesis, in both literal frames, the form on two 049/AQ2 columns is `xᵀ H y` with `H = conv046 hproj046`. So 049's `VᵀHV ≈ I` and AQ2's matrix tests are statements about the literal form, provided 046's numbers enclose these exact entries.

## Still open

1. Numeric enclosure: that 046's 100-digit interval values enclose `hss046`, `hb046`, `hbb046` (digamma, resolvent series, prime sums). These remain inherited analytic premises; no Lean interval proof of them is claimed here.
2. Ordering for saved matrices: `H_saved[q][r] = conv046 … (finRotate q) (finRotate r)` follows from `NativeRowAttachment.source_index`; no saved matrix was read by Lean.
3. `Emat/Gp/resid/E0`, `Checks` objects and every PSD field stay **HALTED** until (1).

This is an execution-local receipt, not an admitted theorem or global Weil-positivity claim.
