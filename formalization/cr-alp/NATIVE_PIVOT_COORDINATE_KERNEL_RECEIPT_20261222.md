# CR-ALP AQ2 pivot-coordinate normalization — native Lean receipt

**PASS_PIVOT_MOMENT_IDENTITY_ONLY. No AP3/AQ2 physical attachment or downstream PSD.**

- Source: `src/audits/cr_alp_123aq2_frozen_response_audit.py`, section `for col in range(n)`: `d={j:Vt[i][col] ...}`, pivot adjustment `d[k]-=sum(d[j]*c[j]/c[k] for j in low if j!=k)`, and `fb=-Vt[low.index(k)][col]*c[k]/B`.
- Native module: `formalization/cr-alp/NativePivotCoordinate.lean`.
- Commit: `012f6bf01daa22745db6fb267818cc5b2b18b565`.
- Actions: https://github.com/monocap-tech/canonical-return/actions/runs/51214208371
- Conclusion: `success`; `Build completed successfully (8925 jobs).`
- Theorems: `CRALP.NativePivotCoordinate.weighted_adjusted` and `CRALP.NativePivotCoordinate.aq2_pivot_moment_null`.
- Axioms of both: `[propext, Classical.choice, Quot.sound]`. `sorryAx` absent.

## Exact proved identity

For an index pivot `k`, coefficients `x_i`, source pole covectors `c_i`, scalar `B`, with `c_k != 0` and `B != 0`, let

```
d_i = x_i                                      (i ≠ k)
d_k = x_k - (∑_{i≠k} x_i c_i)/c_k
fb  = -x_k c_k/B.
```

Lean proves

```
∑_i d_i c_i = x_k c_k
∑_i d_i c_i + fb*B = 0.
```

Thus the actual source AQ2 pivot/pole recipe is algebraically pole-null.

## Correct first physical attachment

The raw CR-ALP-049 `V` is **not** the matrix of physical pairings `row(projEl)`. It gives trial coefficients in a pivoted basis. The next genuine physical lemma is to identify the source `d_i` with `Short.lowEl` coefficients, `fb` with `Short.poleEl` coefficient, and the source `c_i`, `B` with `Short.c`, `Short.Bp` (with exact mode-index convention), then establish literal equality of the resulting physical column to the corresponding basis combination. Original numeric enclosures and `Short`'s full import closure remain open; no concrete `Checks` or PSD proof.
