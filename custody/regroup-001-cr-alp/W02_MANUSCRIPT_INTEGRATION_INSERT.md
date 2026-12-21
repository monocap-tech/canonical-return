# CR-ALP W02 — Manuscript integration insert

## Scope

This result concerns the fixed collar I = (-11/10, 11/10), with the literal signed original form, the full Gamma factor, both poles, and the finite paired-prime translations retained in the source construction. The ambient domain is D, equipped with the L2 logarithmic Fourier norm used by the construction.

## Trusted CAA fixed-collar claim

Under the explicit trusted premises recorded in the W02 trusted CAA admission matrix, the completed fixed-collar verification supports the claim that there exists epsilon > 0 such that

W(f,f) >= epsilon ||f||_D^2

for every f in D. No numerical value of epsilon is asserted by this insertion.

The trusted premises are:

- the classical Fourier, digamma, resolvent, Euler–Maclaurin, density, parity, Riesz, and Schur identities used by the assembly;
- the exact Fraction/BigInt interval implementation and directed-arithmetic procedures;
- the runtime and compiler environment in which the verification was executed;
- authenticated source identity and Git custody for the frozen evidence.

## Verification chain

1. Literal source, sign, normalization, logarithmic-domain, parity, density, and pole decomposition checks.
2. Exact frozen finite-response and corrected-energy reconstruction.
3. Gamma-band, prime-norm, and elementary-remainder checks.
4. Infinite-tail and direct-inverse-receiver verification.
5. Two-pole Schur/Riesz completion.
6. Exact mode coverage of 981/981 and 982/982, with no missing, extra, or duplicate receipts.

The normalized pole-Schur margins exceed 2.69e-39 and 1.03e-33 in the two recorded sectors. These margins are verification margins only; they are not the final coercivity constant epsilon.

## Admission status

The result is admitted as a trusted computer-assisted fixed-collar theorem candidate under an explicit trust boundary. It is not a native Lean theorem, and the trusted boundary does not include formal correctness of the interval program or hardware, arbitrary-support extension, global Weil positivity, the Riemann Hypothesis, or Phase IV adoption.

Accordingly, the publication label should be:

> Conditional fixed-collar coercivity result under an explicit trusted computer-assisted verification boundary.

All numerical coverage waves are complete; the scheduled tail-verification task remains halted. Further work is manuscript integration and independent external review, not additional numerical waves.

## Custody references

- Admission matrix: custody/regroup-001-cr-alp/W02_TRUSTED_CAA_ADMISSION_MATRIX.md
- Terminal coverage: custody/cr-alp-driver/DR006A22-terminal-coverage/receipts.json
- Terminal checkpoint: 69859dcbc001c24f559e5a9a0020db67f4d314141d7ad295b715c0bc82831cbe