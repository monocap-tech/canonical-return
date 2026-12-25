# CR-ALP resolvent series Es, E2s — kernel receipt (2026-12-25)

**PASS_GENERIC_ENCLOSURE_ES_E2S. FREQUENCY_BOXES_AND_ENTRY_ASSEMBLY_OPEN. CHECKS_AND_PSD_HALTED.**

First milestone of the numeric enclosure of 046's H entries (owner asked 2026-12-25 21:04 UTC). The CHECKLIST lists the E and E2 series as never enclosed (only `Coefficients.resolvent_tail` existed); this closes them.

- Kernel run: https://github.com/monocap-tech/canonical-return/actions/runs/51852235475 (attempt 1, success; NATIVE_SHORT_IMPORT_PASS, pinned Short closure plus the GridTrace chain).
- Verified source commit: `de0f3bd` (branch `formalization/cr-alp-native-checks-closure`).
- Source: `formalization/cr-alp/ResolventEnclosure.lean`. Named theorems `eBox_encl`, `qBox_encl`, `qp_encl`, `split`, `es_split`, `e2s_split`, `es_encl`, `e2s_encl`: each `[propext, Classical.choice, Quot.sound]`; no `sorryAx` in the log.
- Failed runs on the way (proof-script errors): 51848590560, 51850329242 (the second found a wrong factor, `bm² = (4m+1)²/16`; corrected to `/4` before any claim).

## Statements

- `qBox_encl`: a 10^340-grid box encloses `q = exp(-11/10)`, built from the 400-term exponential series with outward rounding (`RationalTrace.expTrace`), no witness lists.
- `es_split`, `e2s_split`: for every real `u`, `GammaEntries.Es u = ∑_{m<256} q^(4m+1)/(bm m² + u²) + t` and `E2s u = ∑_{m<256} q^(4m+1)/(bm m² + u²)² + t'`, with `|t|, |t'| ≤ 10^-340`.
- `es_encl`, `e2s_encl`: for any grid box `U` with `0 ≤ U.lo` that encloses `u`, the computable boxes `esBox U`, `e2sBox U` enclose `Es u`, `E2s u`.

## Outside-Lean replay (not proof)

`formalization/cr-alp/resolvent_box_replay.py` rebuilds the same boxes in Python integers at `u = v_j`, j = 1, 43, 85, and compares with a 420-digit Decimal value: every box contains the value; widths are about 3·10^-338.

## Still open

1. Frequency boxes `v_j` (needs the π box), and the digamma (`Rs`, `R2s`, `gammaBracket`), prime phase and prime weight boxes at j = 1..85 as Lean terms. The Nov 28–29 enclosures of these exist as accepted theorems, but their generated modules are not in git and must be regenerated.
2. Assembly of `hss046`, `hb046`, `hbb046` boxes for every pair, then the mode–pole series (`EsP`, `ec`, `gpp`, `Kh`, `jtail`).
3. `Checks` and every PSD field stay **HALTED**.

Execution-local receipt; no admission.
