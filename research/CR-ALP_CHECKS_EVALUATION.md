# CR-ALP: the Lean checks evaluated on the recorded data (2026-11-29 PT)

**What this is.** The conditions of `CRALP.Checks.Checks` (and the numbers they need) computed here
on the recorded frozen data, by `CR-ALP_checks_eval.py`. The definitions in the script were written
from the Lean files, not from the record programs.

**What this is not.** Not a proof and not a custody run. High-precision point arithmetic (130 digits;
eigenvalues in double precision after whitening), no interval bounds, run once, checked only by me.

## Results

| quantity | even | odd | limit (even / odd) |
|---|---|---|---|
| E0 (trial energy) | 1.885132e-38 | 3.104057e-33 | > 0 |
| kappa x smallest whitened eigenvalue | 1.000001 | 1.000001 | >= 1 |
| p (prefix) | .155068 | .130683 | |
| tau/dc (far tail) | .335012 | .287557 | |
| cross ratio p + tau/dc | .490080 | .418240 | .51 / .45 |
| U/E0 | .217817 | .199376 | .43 / .39 |
| beta / ((1 - rho) 1e-20 E0) | 1.6e-11 | 1.7e-11 | <= 1 |

All pass in both parities. `psd_corrected` and `psd_prefix` hold by construction here (H is the
symmetric part of `Emat`, p is the top generalized eigenvalue), so they were not tests. The rounded
certificates of `psd_of_cert` were not built.

## Agreement with the records

- E0 matches the recorded joint energy (all 14-15 printed digits).
- The whitened corrected energy agrees with the record's lower matrix to about 1e-9 relative on the
  six entries compared (even parity).
- p matches `prefix_relative_upper` to within 2e-6.
- The three series parts and their total match (.376879 / .341753).

## One real difference: the pole part of the far tail

Record: sqrtlead .412885 / .389613 plus remainder .006506 / .011884. Lean definitions:
Pbar .404598 / .382263 (lead .404454 / .381940).

- **Lead.** With the record's kernel and my coefficient vectors, I get .412885 / .389613, so the
  coefficients agree and only the kernel differs. On the cosine diagonal the record charges
  (3 + 1/|sin 2t|)/J^2 where the Lean `kern` charges 1/(2 J^2 |sin 2t|). It matters because
  sin 2t is .0040 for n = 3 and .0079 for n = 9. The record also uses J = 2047 in both parities;
  Lean uses 2048 for the odd one.
- **Remainder.** The record bounds per original column and then passes the bounds through the
  absolute values of the whitening matrix. Lean applies the bound to the whitened columns directly.

Both make the Lean bound smaller. `kern` and `pair` are proved in `FarOsc.lean`.

## Coordinates (how the data enter)

Lean column = adjusted low sine coefficients. **The rows of the record's `V` are in the record's
mode order, `[3, 5, ..., 85, 1]` / `[4, 6, ..., 84, 2]` (block `ids`), not increasing order.** My
first two runs missed this and failed positive definiteness (the first also had the LDL factor
transposed). Any later export of data into Lean has to carry the same permutation.

## Inputs

Records under `custody/` of this repository (123Z `joint-repaired.json`, 123AC, 123AK, 123AL) and
the frozen package (`cr_alp_046` intervals, `cr_alp_049/result_k.json`).
