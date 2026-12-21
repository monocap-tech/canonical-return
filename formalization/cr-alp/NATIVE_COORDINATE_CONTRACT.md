# CR-ALP native certificate coordinate contract (stage 1)

Status: SOURCE-LEVEL INDEX MATCH VERIFIED; numeric coordinate equality and Lean proof still open.

Source: `formalization/cr-alp/Short.lean`, `Frame`, `evenFrame`, `oddFrame` on the dedicated closure branch.

| Sector | Lean frame | low dimension | low mode formula | bank dimension | bank mode formula |
|---|---|---:|---|---:|---|
| even | `evenFrame` | 43 | `2*i+1`, i=0..42 | 382 | `2*(j+43)+1`, j=0..381 |
| odd | `oddFrame` | 42 | `2*i+2`, i=0..41 | 383 | `2*(j+42)+2`, j=0..382 |

Therefore the bank ends at 849 for even, 850 for odd. The full finite prefix is `range 2049` in `Checks.Gp`, with parity filtered by `Tl`.

These dimensions match AP3/AQ2 reported low dimensions (43 and 42), but a dimension match alone **does not establish** coordinate identity. AP3/AQ2 use transformed coordinates, frozen permutation, LDL factor and whitening. The exact transformation from the original 046 low-index ordering to Lean `Frame.idx` and from bank rows to `Frame.bank` must be proved before any certificate may inhabit `Checks`.

## Native binding gates

1. Authenticate AP3 blob `87af65fd9bb57ef6ecc2ad2276635a6ab4ad9508` and AQ2 blob `beb5ae38d812634ca4deab6cbb5210719e3bde53`.
2. Validate each sector's `coordinate_order`, `bank_indices`, response-column dimensions, and transformed basis orientation against the definitions above.
3. Distinguish AP3's scalar trial loss bounds and AQ2's matrix tests from proofs of the ten fields of `Checks`. Neither output is itself a Lean `Checks` object.
4. Produce exact rational witnesses and formal interval enclosures for `Emat`, `Gp`, `resid`, `E0`, and far-tail terms. The `psd_of_cert` theorem can then discharge each PSD field.
5. Build and axiom-audit the resulting Lean modules.

**Stop condition:** No synthetic proof, no assumption masquerading as a certificate, and no claim of native theorem closure before both concrete `Checks` structures compile and the final theorem passes the axiom audit.
