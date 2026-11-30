# CR-ALP: pre-launch checks 1 and 2 (2026-11-30 PT)

Owner: "Per your plan. 1 and 2 next, then 6 in parallel, but after updating your briefing." (11:26 PT).
No Lean run was made. Done by the session that holds CR-ALP; not independently reviewed.

## Check 1: does the planned computation fit `CRALP.Checks.Checks`?

**Yes in outline. The block and chunk tests did not have these shapes.** From reading `Checks.lean`
and the definitions it uses, and from the dry run below, which computes along these lines:

1. **Rows.** Every frequency of the parity up to 2048 needs a row (1024 per sector), including the
   low modes, which `cc(my, my)` uses. There is also one row for the pole function. The earlier
   estimate counted 981 and 982.
2. **Columns.** The exact integer data in a row contraction are the bank part of `Q` and `q`
   (44 columns even, 43 odd). The other coefficients (`kap`, the pole coefficient) are
   transcendental and enter through one extra number per row, in range arithmetic.
3. **Diagonal.** Rows whose frequency is in the bank (382 even, 383 odd) need the diagonal
   correction entry. The tests used only rows 851 and above, so they had no diagonal slot.
4. **Pole function.** Its entries come from the per-frequency pole ranges and the pole-pole
   ranges; the tests did not include them.
5. **Response entries.** Contraction of the response form against the bank is needed only for the
   low-mode rows and the pole row. The other rows need only the entries against the low modes.
   So an ordinary row has 16,808 multiply-adds (even) against 36,550 in the block. The effect on
   time is **not measured**.
6. **Missing range.** The pole coefficient `cm j` is not an output of the per-frequency check. It
   needs a short lemma.
7. **Far tail.** The series moments are about 1.8 million range multiply-adds per sector, on powers
   scaled by `1214^2l`. Not part of any timing so far.
8. `inv` needs no supplied inverse: `psd_basis` with `kappa > 0` implies that `W` is invertible
   (a lemma still to be written).
9. `psd_residual` is about 1e-90 in size, below the grid. It has to be certified after multiplying
   by 10^80 (exact products).

## Check 2: every condition on the real data, outside Lean

`CR-ALP_checks_dryrun_export.py` rounds the recorded data to 80 decimals;
`CR-ALP_checks_dryrun.py` then computes with the integer replicas of the Lean range computations,
the contraction error bound of `contract_sound`, outward-rounded range arithmetic, and certificates
tested with the inequality of `psd_of_cert`. About 35 s per sector. Outputs:
`CR-ALP_checks_dryrun_sector1.json`, `..._sector2.json`.

**All eleven fields of `Checks` pass in both sectors.**

| quantity | even | odd | limit even / odd |
|---|---|---|---|
| E0 | 1.885132e-38 | 3.104057e-33 | > 0 |
| p needed (p used = needed + .001) | .155068 | .130683 | |
| tau/dc (kappa 1.001 x needed) | .335346 | .287844 | |
| cross ratio | .491414 | .419527 | .51 / .45 |
| U/E0 | .217817 | .199376 | .43 / .39 |
| beta needed / allowed | 1.6e-11 | 1.7e-11 | <= 1 |
| widest entry used / allowed width | 5.9e8 / 1e12 units | 7.1e8 / 1e12 | |

The tightest margin is the even cross ratio, about 0.019 below its limit (.4914 against .51).

**Agreement.** E0, p, Sbar, Pbar and U/E0 agree with `CR-ALP_checks_eval.py` (point arithmetic,
written separately) to the printed digits; tau/dc differs by the factor 1.001 in `kappa`. The
`E0` strings in the earlier JSON files are right to only about 16 digits (they were printed through
a floating-point number). A direct comparison at 130 digits puts the earlier values inside the dry
run's ranges.

**Can it fail?** Two deliberate faults, even sector: without the diagonal slot, E0 comes out
negative; with one entry of `Q` moved by 1e-12, `psd_prefix` and `cross_ratio` fail (ratio about
950). So the data must be carried to high precision.

**Inputs.** Records under `custody/` and the frozen package files `cr_alp_049/result_1.json`
(sha256 47c63e3a...), `result_2.json` (9632a259...), `cr_alp_046` intervals (d877bf95...), the
hashes pinned in the record audit programs. Exported data (1.5 MB per sector, not committed):
sha256 c92babc07824d677dcf24a4f197a47b73c19ea6b4d07f80ad95a6f7e9b558a48 (even),
ab36ab03de908f4b873107bc600fc39d0484aab866842bba7fffef1cbd4e5d92 (odd).

## What this does not show

That the check can be done in the kernel. The replicas of the entry ranges match computations whose
soundness is proved in Lean; every assembly step after them exists only in this Python script, and
none of it has a Lean proof yet. Time and memory in the kernel are not measured for those steps.
