# W02 INT R4.32 — analytic contract and inherited complement reconciliation

Status: analytical derivation and archive-replay candidate; no unconditional rank admission, Lean theorem, global positivity, or RH claim. R4.31 standing conditional bound <=203; combined candidate <=202. Do not substitute byte authentication for original numerical or analytical verification.

## Immutable source contracts

Historical report tree 47a37df96e649fb76339debeefb8e9354c7f2eed, research/CR-INT-T1D-*.md:
AM daaeaf9a436ac60b878b45a9e23c32d767662e97 (physical translation norm);
AP f661692ac91cf11bbf6f1248624cf1aac706ff6d (parity circle and Gamma comparison);
AQ 66a668751b90e0bf6a35883db8ba75abaabf5f2a (deficit census);
AW 7eb88236248ed2d381ee784af1876b2894a18230 (surplus restoration);
AY 239d0b24f43fb601125a6aa3f94ea589ea4d0fc3 (physical D+B);
BJ 96e09189330f9745e5007054b368a18cdec2b206 (pole compression and constant);
BK 6737f95b3d3adc38c4441cc21c9a2e1123ae1427 (actual TN complement, coercivity and Schur);
BN 629453a135554bf0b36a48b8b9964a5614abc764 (constraint-isomorphic lifts);
BO abb3080a4396984701d2d5687238ca0a17102fd0 (normalization and tails);
BQ 3f4c7255bc972cbdeaaa1cc92221e38f9f26acb1 (exact corrector constraints);
BS 5e526c9c00e04140e33d44d9462323e6259b7fc5 and BV 9200ba03b21aab8039c26df5528df7cef0b41449 (inverse comparison).
Bilateral candidate receipt a7fa9d6c70942306d109cd42caf36799407a5f05, custody/w02-int/r431-rank-reconciliation/result.json.

## 1. Form/core argument (analytical, not formal verification)

On I=(-2,2) define the pole-null smooth core by both Mellin moments M_+,M_-=0. Reflection separates these into g_even=cosh(x/2), g_odd=sinh(x/2). Work in the physical L2 parity spaces and their g-perp subspaces. Assume the original signed Weil identity on this core, q0=Gamma-A, with complete real digamma multiplier m_Gamma and the 24 signed prime-power translations. The positive-series expression and standard digamma growth imply m_Gamma is bounded below and grows as log(2+|xi|) up to bounded additive terms. Define the form domain by zero-extension Fourier integrability with weight w=1+log(2+|xi|); the compressed multiplier form plus bounded A is closed and semibounded. The Mellin constraints are bounded L2 functionals and their common kernel is closed in form norm.

Density on this domain: for f supported in [-2,2], contract support by f_r(x)=f(x/r), 0<r<1. In Fourier variables r*fhat(r xi) converges strongly in weighted L2 as r tends to 1: the dilation operators are uniformly bounded for r in [1/2,1] by comparability of w(xi/r) and w(xi), and convergence holds first on compactly supported continuous Fourier functions, then by density. Mollify with an even smooth approximate identity of radius less than the distance of the contracted support to the endpoints. Fourier multiplication converges in weighted L2 by dominated convergence. Preserve parity throughout; restore the one remaining moment by subtracting a fixed compact-smooth function of that parity with nonzero g pairing, scaled by the moment error. That correction tends to zero in form norm. Therefore the pole-null smooth core is dense in the parity form domain. This is a proposed direct source-core proof under the original multiplier identity, not a proof of the identity or completed-domain equivalence to any other model.

Every finite Neumann/trigonometric/pole combination on I, extended by zero, has O(1/|xi|) Fourier decay (integration by parts including endpoint terms). Multiplication by log(2+|xi|) is L2 on such functions. Thus these lifts belong to the operator domain of the compressed form, with bounded A; the moment correction in the lift is exact, not a sampled subtraction. No assertion about arbitrary non-pole-null source or larger supports.

## 2. Complement theorem and exact constraint interface

In each parity let T synthesize all BK weighted deficit representers, N be BK's rational exceptional coefficient matrix, Pi be projection off g and F=Pi T N. On g-perp C=ker F*. Let Dfull be the physical retained positive metric of BK/BJ. Assume the inherited AP/AQ/AW/AY lower comparison q0[f]>=1/2(<Dfull f,f>-||T*f||^2), and BK's inverse comparator bound beta on N-perp. For w=T*f with f in C, Cauchy-Schwarz in the positive Dfull metric compressed to g-perp gives ||w||^4 <= <Dfull f,f> beta ||w||^2. If w=0 the result holds immediately; otherwise divide. Thus q0[f]>= (1-beta)/2 <Dfull f,f>. The archived BK strict margins to be replayed are 17/10000 even and 53/10000 odd. BK physical Gram G=F*F positive definite implies exactly d=121/119 independent exceptional functionals.

BO/BQ exact lift contract: W0 is a d-column normalized lift with invertible F*W0, and corrector Uc satisfies F*Uc=0 and pole nullness. For frozen coordinate matrices Q and X, W=W0 Q+Uc X. Injectivity of Q certified by its Gram defect <1 implies F*W has rank n. This depends on the actual BL/BN/BO normalization and BQ exact constraint construction, not on the rounded center alone. These original directed enclosures and their hypotheses must be independently attached; no numerical nullspace tolerance is accepted.

A receiver may subtract TN times any coefficients and g times any coefficients because TN=F+g(g*TN)/||g||^2; both vanish as functionals on C. This is valid for exact span, no approximate projection inverse or orthogonality of the truncated action.

## 3. Continuous inverse and transport argument

Let D=I+B+R diag(1-alpha)^(-1) R*, B=(6/5)(399/50 I-A), with R the retained subset of historical surplus modes. By AM, B>=0 on physical support; by the inherited positive surplus lower comparison Dfull>=D>=I. No positivity of the unrestricted circle multiplier is needed. The receiver's V is the directed center for LW modulo span(F,g), with error map e. Its norm square satisfies e*e<=Derr by weighted Cauchy-Schwarz: for each block allowance a_i and frozen coefficient map Z_i, sum weights w_i=1, w_i>0, hence ||e z||^2 <= sum a_i^2||Z_i z||^2/w_i = z*Derr z (including the representation term). The error budgets must apply to the actual source action and tails, not just archived centers.

For any physical response U, residual R0=V-DU, D>=I implies
V*D^-1 V = 2 sym(U*V)-U*DU + R0*D^-1 R0 <= Fup+Gr,
(D^-1 V)*(D^-1 V) <= (1+t)Gu+(1+1/t)Gr,
where Gu=U*U and Fup,Gr are the directed continuous enclosures. For any e, Young gives the cross term 2 Re <D^-1 V z,e z> <= delta||D^-1 V z||^2+delta^-1||e z||^2; e*D^-1 e<=Derr. Thus the full inverse energy <= H+(1+1/delta)Derr with H=Fup+[1+delta(1+1/t)]Gr+delta(1+t)Gu. The variational inverse on C is bounded above by mu^-1 times the unrestricted D inverse because q0|C>=mu D|C. This is valid for any positive delta,t, justifying the R4.29 scalar retuning without changing D or its residual.

Consequently exact signed energy lower E-epsilon_E I minus this penalty divided by mu gives the terminal L. For every z and h in C intersect form domain, complete the coercive square (or use its variational definition), q0[Wz+h]>=z*Lz. For z=0, coercivity holds on C. Hence q0 is nonnegative on C+ran W. The codimension of this space in the pole-null form domain is d-n, since F* has rank d on that domain (F itself lies in it) and F*W has rank n. An arbitrary negative-definite subspace of dimension >d-n intersects it nontrivially by the finite-dimensional rank argument, contradiction. Reflection parity is orthogonal for Gamma, A and the original pole-null constraints. Thus the direct sum has codimension (119-33)+(121-5)=202. This is a conditional upper bound on negative index on the fixed pole-null source, not an observed negative eigenvalue count, nor a proof of positivity or RH.

## 4. Acceptance boundary

R4.32 native gate authenticates BK archive, both exact dictionaries, stored beta and physical Gram thresholds, and inherited report bytes. It does not recompute BI/BJ large spectral comparator, AQ/AW full frequency census, BL/BN/BO/BQ exact original lift/action enclosures, or independently formalize the source identity or above density/Schur proof. Verify actual retained surplus identities and weights against original census before admission. Review original analytical identities and integer-dot model separately. No promotion until these distinctions are reconciled. R4.31 remains immutable; new audit should never overwrite its receipts.
