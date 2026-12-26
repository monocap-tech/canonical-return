# CR-ALP frequency boxes v_j and Es/E2s at every frequency — kernel receipt (2026-12-26)

**PASS_FREQUENCY_BOXES_AND_RESOLVENT_AT_FREQUENCIES. DIGAMMA_AND_PRIME_BOXES_OPEN. CHECKS_AND_PSD_HALTED.**

- Kernel run: https://github.com/monocap-tech/canonical-return/actions/runs/51895677032 (attempt 1, success on the first try; NATIVE_SHORT_IMPORT_PASS).
- Verified source commit: `fd887c9` (branch `formalization/cr-alp-native-checks-closure`).
- Source: `formalization/cr-alp/FrequencyBoxes.lean`. The π box is the accepted `CRALP.ConstPi.actual` (Machin), compiled here from `custody/cr-alp-lean-03b2b1-constant-traces/run-46099447047-attempt-1/` (`ConstAtan5`, `ConstAtan239`, `ConstPi`), each checked against that directory's SHA256SUMS by the driver before compiling.
- Named theorems `piBox_encl`, `vBox_encl`, `vBox_lo_nonneg`, `es_at`, `e2s_at`: `[propext, Classical.choice, Quot.sound]`; `vBox_one_ordered` (kernel evaluation of the j = 1 box): `[propext]`. No `sorryAx` in the log.

## Statements

- `vBox_encl`: for every natural `j`, `vBox j` encloses `GammaSine.v j = π j/(2a)`.
- `vBox_lo_nonneg`: its lower end is nonnegative.
- `es_at`, `e2s_at`: for every `j`, `esBox (vBox j)` and `e2sBox (vBox j)` enclose `Es (v j)` and `E2s (v j)`.

## Still open

1. Digamma boxes (`Rs`, `R2s`, `gammaBracket`) at j = 1..85: the accepted Nov 28–29 enclosures depend on generated modules that are not in git; either regenerate them or build a generic digamma box from `Digamma.digamma_shift`.
2. Prime-phase and prime-weight boxes (`th`, the prime sums in `bD`, `bN`).
3. Assembly of `hss046`, `hb046`, `hbb046`; mode–pole and pole–pole series. `Checks` and PSD stay **HALTED**.

Execution-local receipt; no admission.
