# W02-ALP-01 — Trusted computer-assisted admission matrix

Status: **TRUSTED_CAA_FIXED_COLLAR_CANDIDATE**  
Disposition: **CAA_ACCEPTED_WITH_EXPLICIT_TRUST_BOUNDARY**  
Branch: `research/cr-alp-122-fixed-collar-transfer-staged`  
Scope: fixed collar (a=11/10) only.

## Admitted claim form

The project may treat the following as a trusted computer-assisted theorem candidate:

> For the literal original signed form (W) on the fixed interval (I=(-11/10,11/10)), extended to the logarithmic Fourier domain (D), there exists an (epsilon>0) such that
> [
> W(f,f)ge epsilonlVert fVert_D^2
> ]
> for every (fin D).

No explicit value of (epsilon) is claimed.

## Evidence accepted into the CAA package

| Obligation | Standing |
|---|---|
| Exact DR006-A2.2 mode coverage | **PASS** — sector 1: 981/981; sector 2: 982/982 |
| Missing, extra, duplicate modes | **PASS** — none |
| Independent receipt inventory | **PASS** — equals frozen plans |
| Literal source/sign/normalization readback | **PASS** |
| Log-domain, parity, density and pole decomposition | **PASS as classical analysis** |
| Original coefficient identities and finite-frame reconstruction | **PASS as classical/exact-arithmetic analysis** |
| Exact AP3/AQ2 numerical regeneration | **PASS** |
| Gamma-band and prime-norm bounds | **PASS** |
| Elementary remainder guards | **PASS** — 15/15 |
| Infinite-tail and direct inverse receiver | **PASS conditionally** |
| Two-pole Schur/Riesz completion | **PASS conditionally** |
| Native Lean positivity theorem | **NOT PROVIDED** |

## Explicit trusted premises

The CAA result trusts:

1. The classical Fourier, digamma, resolvent, Euler–Maclaurin, density, parity, Riesz and Schur identities used in the written derivation.
2. The correctness of the exact Fraction/BigInt interval implementations and their directed-rounding logic.
3. The ordinary runtime and compiler/execution environment used to produce the authenticated artifacts.
4. The previously authenticated native source-identity runs, which certify source attachment but not positivity.
5. The remote Git custody, hashes, manifests and independent replay records listed in the W02 handoff.

These are explicit premises, not silently promoted facts.

## Excluded claims

This matrix does **not** admit:

- a native Lean proof of positivity;
- formal correctness of the interval program or hardware model;
- arbitrary-support positivity;
- global Weil positivity;
- the Riemann Hypothesis;
- Phase IV adoption;
- any change to the central claim ledger;
- any alteration of the frozen mathematics or historical stop records.

## Final CAA disposition

The fixed-collar result is accepted for project use as a **conditional trusted computer-assisted theorem candidate** with the above premises and scope. It is not represented as an unconditional, natively formalized theorem.

Further numerical waves are unnecessary for this admission path. The next work is presentation/manuscript integration and, if desired, independent external review of the stated trusted premises.
