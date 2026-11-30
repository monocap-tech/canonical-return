# **CR-ALP — Independent review II**

**Review date:** November 30, 2026\
**Scope:** Fixed-collar coercivity at \\(a=11/10\\).\
**Review mode:** Read-only; independent of certificate construction.\
**Admission status:** Unproved.

The review will distinguish mathematical validity, formal statement fidelity, certificate satisfiability and execution integrity. None substitutes for the others.

The repository branch specified in the brief is accessible:

[`research/cr-alp-122-fixed-collar-transfer-staged`](https://github.com/monocap-tech/canonical-return/tree/research/cr-alp-122-fixed-collar-transfer-staged?utm_source=chatgpt.com)

## **1. Preliminary architectural finding**

The abstract coercivity argument in `Assembly.lean` has a recognizable and mathematically legitimate structure:

- Decomposition into a normalized pole direction, finite-dimensional frame and infinite-dimensional tail.
- Comparator coercivity on the tail.
- Corrected finite-dimensional lower bound.
- Cross-coupling control through a Schur-type inequality.
- Residual control for the normalized pole trial.
- Recovery of coercivity over the complete sector.

In particular, the scalar minimization underlying the pole correction is consistent with the inverse of the positive-definite matrix

\\[ \begin{pmatrix} 1&-\sqrt{\rho}\\\ -\sqrt{\rho}&1 \end{pmatrix}, \qquad 0\leq\rho<1. \\]

The resulting loss is

\\[ L=\frac{U+\beta+2\sqrt{\rho U\beta}}{1-\rho}. \\]

This is the correct algebraic expression for the stated two-variable minimization problem.

There is also an explicit three-dimensional toy model in `Assembly.lean` intended to demonstrate consistency of the abstract `Facts` structure. That is useful, but does **not** demonstrate satisfiability of the physical certificates.

[Source: Assembly.lean](https://github.com/monocap-tech/canonical-return/blob/research/cr-alp-122-fixed-collar-transfer-staged/formalization/cr-alp/Assembly.lean?utm_source=chatgpt.com)

## **2. Gate 1 — Literal signed Weil form**

Analytical definition check passes

The actual definitions were retrieved from `Assembly.lean`, lines 528–556.

The Fourier convention is

\\[ F(z)=\int\_{\mathbb R}f(u)e^{izu}\\,du, \\]

and the correlation is

\\[ k(u)=\int\_{\mathbb R}f(x)f(x-u)\\,dx. \\]

The implemented form is

\\[ \begin{aligned} W\_{\rm lit}(f) ={}&2\Re\left(F(i/2)\overline{F(-i/2)}\right)\\\ &-2\sum\_{n\geq1}\frac{\Lambda(n)}{\sqrt n}  k(\log n)\\\ &+\frac1{2\pi}\int\_{\mathbb R}|F(r)|^2  G(r)\\,dr, \end{aligned} \\]

where

\\[ G(r)=\Re\psi\left(\frac14+\frac{ir}{2}\right)-\log\pi. \\]

### **Sign and normalization**

These definitions agree with the conventional signed Weil explicit formula for the Riemann zeta function under the specified Fourier convention.

| Component                            | Finding                          |
| ------------------------------------ | -------------------------------- |
| Pole evaluations                     | Correct                          |
| Negative von Mangoldt contribution   | Correct                          |
| Factor of two in prime contribution  | Correct for real autocorrelation |
| Digamma argument                     | Correct                          |
| Archimedean constant                 | Correct                          |
| Fourier normalization \\(1/(2\pi)\\) | Correct                          |

### **Totalized integration and summation**

The potential Lean totalization problem is analytically avoidable on the declared domain.

**Fourier transform:** Compact support and square integrability imply integrability. For any fixed complex argument, the exponential multiplier is bounded on the support.

**Correlation:** Cauchy–Schwarz guarantees integrability of \\(f(x)f(x-u)\\) for every real \\(u\\).

**Arithmetic contribution:** The correlation vanishes outside \\([-2a,2a]\\). Consequently,

\\[ n\leq e^{2a}=e^{2.2}\approx9.025. \\]

Only the following nonzero von Mangoldt contributions can survive:

\\[ n\in\\{2,3,4,5,7,8,9\\}. \\]

The infinite sum therefore reduces to a genuinely finite sum.

**Archimedean contribution:** The digamma bracket is continuous along the specified vertical line and grows logarithmically. Its absolute value admits a bound of the form

\\[ |G(r)|\leq C\bigl(1+\log(1+|r|)\bigr). \\]

Plancherel and the declared logarithmic-energy condition consequently ensure absolute integrability.

**Domain:** The pointwise support condition is slightly stronger than an almost-everywhere support condition when working with raw functions, but it does not remove any intended \\(L^2\\) equivalence class: a representative can be chosen to vanish outside the interval.

**Finding:** I find no mathematical sign, normalization or domain defect in the literal definitions. This is an analytical review of the definitions, not yet a verification that every corresponding integrability lemma has been compiled.

[Source: Assembly.lean, lines 528–556](https://github.com/monocap-tech/canonical-return/blob/research/cr-alp-122-fixed-collar-transfer-staged/formalization/cr-alp/Assembly.lean?utm_source=chatgpt.com#L528-L556)

The repository also contains the corresponding formal integrability and summability lemmas. Their declarations are present in the following locations:

| Obligation                      | Source                  |
| ------------------------------- | ----------------------- |
| Domain implies integrability    | `ReturnBridge.lean:438` |
| Fourier square integrability    | `ReturnBridge.lean:452` |
| Gamma integral integrability    | `ReturnBridge.lean:474` |
| Arithmetic sum summability      | `ReturnBridge.lean:530` |
| Bilinear arithmetic summability | `Attachment.lean:179`   |
| Bilinear Gamma integrability    | `Attachment.lean:195`   |

This is important: the project has not simply relied on Lean's totalized definitions without addressing the associated analytical obligations.

## **3. Gate 4 — Certificate architecture and circularity**

Preliminary structural check passes

The actual `Checks` structure, beginning at line 382 of `Checks.lean`, contains eleven proof obligations.

| Field           | Mathematical purpose                          |
| --------------- | --------------------------------------------- |
| `inv`           | Invertibility of the whitening transformation |
| `kappa_pos`     | Positive whitening constant                   |
| `beta_nonneg`   | Nonnegative residual budget                   |
| `psd_corrected` | Corrected matrix lower bound                  |
| `psd_basis`     | Strict finite-dimensional coercivity          |
| `psd_prefix`    | Finite-prefix coupling control                |
| `psd_residual`  | Rank-one residual domination                  |
| `cross_ratio`   | Combined prefix and tail coupling budget      |
| `value_pos`     | Positive corrected pole energy                |
| `U_le`          | High-frequency residual budget                |
| `beta_le`       | Low-frequency residual budget                 |

The four positive-semidefinite matrix conditions are consistent with the abstract coercivity mechanism. The whitening condition, in particular, prevents the lower matrix from being merely semidefinite: invertibility of \\(W\\), together with

\\[ \kappa W^\top H W\succeq I,\qquad \kappa>0, \\]

forces \\(H\\) to be positive definite.

I find no direct assumption of the desired infinite-dimensional conclusion inside `Checks` itself. The obligations are expressed through matrices, scalar budgets and entry/tail functions.

However, the definitions of those entry and tail functions still require a complete dependency audit before circularity can be definitively excluded.

[Source: Checks.lean, lines 382–446](https://github.com/monocap-tech/canonical-return/blob/research/cr-alp-122-fixed-collar-transfer-staged/formalization/cr-alp/Checks.lean?utm_source=chatgpt.com#L382-L446)

## **4. Gate 2 — Complex transfer and parity**

Statement-level check passes

The architecture contains two distinct decompositions, which must not be conflated:

- **Reflection parity:** Even and odd components of a real function.
- **Complexification:** Real and imaginary components of a complex function.

`Attachment.parity` establishes the first decomposition, including additivity of the signed form.

`ReturnBridge.carrier_coercive_of_real_positivity`, at line 870, addresses the second decomposition on the imported `NeutralLogHilbertCarrier`.

The bridge then recovers logarithmic-energy coercivity through the sequence

Real-sector \\(L^2\\) coercivity

Strict positivity on nonzero real functions

Strict positivity on the complex carrier

Uniform complex carrier coercivity

Literal logarithmic-domain coercivity

### **Important imported dependency**

The transition from strict positivity to uniform coercivity is **not a generic consequence of strict positivity in infinite-dimensional spaces**.

Here it is delegated to `ReturnBridge.coercive_of_strict`. That theorem and its imported Weil-Lab dependencies require particular scrutiny. A failure there would affect the entire final transfer, independently of whether the finite certificates pass.

The downstream bridge statements are appropriately structured. Full approval remains contingent on auditing the imported coercivity mechanism and carrier equivalence.

[Source: ReturnBridge.lean, lines 870–955](https://github.com/monocap-tech/canonical-return/blob/research/cr-alp-122-fixed-collar-transfer-staged/formalization/cr-alp/ReturnBridge.lean?utm_source=chatgpt.com#L870-L955)

## **5. Gate 5 — Numerical satisfiability**

Not independently reproduced

The repository's pre-launch report gives the following numerical results:

Even cross ratio

# **0.491414**

Limit: 0.51 · 96.36% utilized

Odd cross ratio

# **0.419527**

Limit: 0.45 · 93.23% utilized

Even high residual budget

# **0.217817**

Limit: 0.43

Odd high residual budget

# **0.199376**

Limit: 0.39

The cross-ratio margins are positive but relatively narrow. More importantly, the corrected pole energies are extremely small:

| Sector | Reported \\(E_0\\)           |
| ------ | ---------------------------- |
| Even   | \\(1.885132\times10^{-38}\\) |
| Odd    | \\(3.104057\times10^{-33}\\) |

These values are not mathematical defects. They do, however, make cancellation, precision management and outward rounding central verification obligations.

The report also records a deliberate \\(10^{-12}\\) perturbation of one response-matrix entry causing the cross ratio to rise to approximately 950. This indicates severe sensitivity of the selected numerical certificate to coefficient perturbations.

The reported 80-decimal export is therefore a substantive part of the certificate construction, not gratuitous precision.

**Custody finding:** The pre-launch report explicitly states that the exported certificate data, approximately 1.5 MB per sector, were not committed. Hashes are recorded, but hashes alone do not establish availability of the corresponding bytes.

I would require either durable custody of those exact exports or an independently reproducible generation process with verified output hashes before admitting the numerical evidence.

[Source: CR-ALP_LAUNCH_CHECKS_1_2.md](https://github.com/monocap-tech/canonical-return/blob/research/cr-alp-122-fixed-collar-transfer-staged/research/CR-ALP_LAUNCH_CHECKS_1_2.md?utm_source=chatgpt.com)

## **6. Gate 6 — Remaining formalization**

Incomplete

The pre-launch report identifies several genuine outstanding obligations beyond bulk execution.

| Obligation                          | Reported state          |
| ----------------------------------- | ----------------------- |
| Per-frequency range certification   | Supplier theorem exists |
| Off-diagonal entry certification    | Supplier theorem exists |
| Pole-pole certification             | Supplier theorem exists |
| Far-tail constants                  | Supplier theorem exists |
| Row contraction                     | Supplier theorem exists |
| Pole coefficient `cm j` range lemma | Missing                 |
| Full physical row assembly          | Pending                 |
| Far-tail moment assembly            | Pending                 |
| Whitening invertibility derivation  | Pending                 |
| Scaled residual PSD certification   | Pending                 |
| Even `Checks` construction          | Pending                 |
| Odd `Checks` construction           | Pending                 |

The supplier theorem statuses above are reported by the owner; I have not independently inspected every supplier proof.

There is an important distinction here: **CR-ALP is not merely awaiting execution of a completed proof program.** Some of the assembly machinery required to convert the verified numerical components into the final certificate terms remains unwritten.

The owner correctly acknowledges this in the second brief.&#x20;

CR-ALP_REVIEW_BRIEF_2.md



## **7. Gates 3 and 7 — Compilation and trust boundary**

Independent verification outstanding

The chunked execution strategy is legitimate in principle. Lean routinely imports compiled modules rather than reconstructing every dependency during every invocation.

However, the chunked test report explicitly acknowledges that the joining job does not recheck imported chunk theorems. It verifies hashes, sources and the Lean version instead.

This establishes artifact consistency, but is not equivalent to independent kernel verification.

The final admission procedure should require:

1. An immutable source commit and complete dependency manifest.
2. Independent regeneration of the numerical certificate inputs.
3. Clean reconstruction of all project-specific compiled proof modules, potentially distributed across multiple workers.
4. Verification of the correspondence between reconstructed modules and the modules consumed by the final join.
5. A final named-theorem axiom audit, including transitive dependencies.
6. Durable repository custody of the reconstruction materials and verification receipts.

A monolithic compilation is not necessary. Independent reconstruction of the entire proof dependency closure is.

The chunked test also explicitly excludes the actual certificate data, Gram matrices, positivity certificates, odd sector and production contraction shapes. Its successful execution should not be interpreted as a successful production-scale feasibility test.

[Source: CR-ALP_CHUNKED_TEST.md](https://github.com/monocap-tech/canonical-return/blob/research/cr-alp-122-fixed-collar-transfer-staged/research/CR-ALP_CHUNKED_TEST.md?utm_source=chatgpt.com)

## **8. Consolidated independent review ledger**

| Gate                                | Disposition                          |
| ----------------------------------- | ------------------------------------ |
| 1. Literal statement and domain     | Holds analytically                   |
| 2. Complex transfer and parity      | Partial approval                     |
| 3. Independent compilation          | Could not check                      |
| 4. Hypotheses and circularity       | Partial approval                     |
| 5. Numerical satisfiability         | Could not independently reproduce    |
| 6. Supplier-to-certificate assembly | Incomplete                           |
| 7. Chunked verification integrity   | Method acceptable; admission pending |

## **9. Disposition for the CR-ALP owner**

**No fatal mathematical defect identified in the inspected material. Independent admission is withheld.**

The strongest positive finding is that the literal signed form appears correctly specified, and the abstract certificate mechanism is mathematically coherent. The investigation has progressed beyond a purely heuristic numerical argument.

The most consequential outstanding audit target is the imported strict-positivity-to-coercivity mechanism. The most consequential operational target is the construction of the two actual `Checks` terms.

I would not suspend certificate construction on the basis of these preliminary findings. I would continue the independent audit alongside it, without treating the owner's numerical results as independently certified.

### **Review limitations**

I accessed the repository through its read-only connector and inspected selected source definitions, theorem statements, proof sections and research reports. I did not independently compile Lean, reproduce the numerical dry run, evaluate sample literal Weil forms, exhaustively inspect the supplier dependency closure, or verify an immutable branch-head commit.

No repository files were modified. This review has not been deposited into repository custody and remains provisional.

**Overall assessment:** CR-ALP appears to have a credible conditional proof architecture with an explicit, bounded certificate-completion problem. It does not yet have an independently verified unconditional fixed-collar coercivity theorem.