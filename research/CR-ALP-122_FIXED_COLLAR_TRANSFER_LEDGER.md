# CR-ALP-122 — Fixed-collar transfer obligation ledger (staged)

Research-only, nonpromoting. CR-ALP-120 durable result e05001d451199352f02c83f1a97b50ef2cc9053d gives conditional rank 85 and index cap zero. CR-ALP-121 independent frozen audit is a prerequisite for final custody, not a substitute for the analytic source identities. No arbitrary-support or RH conclusion.

## 1. Scope and source pins

Reopen CR-ALP-024_FIXED_COLLAR_WEIL_LOG_SPECTRAL_FINITE_NEGATIVE_INDEX.md, CR-ALP-046_COMPLETE_SIGNED_E85.md, CR-ALP-057_GLOBAL_PHYSICAL_RESIDUAL_PROXY.md, CR-ALP-068_ALL_RESOLVENT_POLE_CENTERING.md and CR-ALP-070_ORIGINAL_COMPLETED_SQUARE_RECEIVER.md. CR-ALP-024 pins the original IV010/IV011 explicit-formula source; the pole-null collar has radius 11/10 and precisely seven prime-power terms. CR-ALP-046 defines projected sine vectors v_j=e_j-c_j b/B in each parity and records dimensions 43/42; the source is restricted to both original pole constraints. CR-ALP-068 proves a lower tail comparator conditional on the inherited Gamma identity, not a global-support inequality. CR-ALP-070 gives the corrected completed-square identity.

## 2. Exact finite receiver implication (generic)

Let K>0 be the rational lower corrected-energy matrix, B>=0 the actual capped inverse-response Gram, and U_l^* B U_l <= A_l with A_l>0 be simultaneous bounds. For each l, write F=B^(1/2) U_l A_l^(-1/2). Then F^* F<=I, so F F^*<=I. For nonnegative weights summing to one and T=sum_l w_l U_l A_l^-1 U_l^*, we obtain B^(1/2) T B^(1/2)<=I. The terminal lower-grid positive certificate implies K T K-K>0, hence T>K^-1>0. Using the same norm argument with B^(1/2) T^(1/2) yields T^(1/2) B T^(1/2)<=I and B<=T^-1<K. No invertibility of B is needed. This proves K-B>0, not just positivity of each sampled source.

## 3. Conditional collar transfer

Let H0 be the two-pole-null physical space on I=(-11/10,11/10); D0 its logarithmic form domain. Require the projected E85 bank to be in D0 and to span the stated 85-dimensional subspace; Q85 is its physical orthogonal complement in H0. For f=p+q in D0 require the actual signed form decomposition W(f)=H[p]+2 Re<Rp,q>+W_Q[q], with W_Q>=C>0 on D0 intersect Q85, and the same bounded coercive C as in the physical interval receiver. Here R is the original coupling and X the frozen correction, not the response trial. Put K_C=H-R^*X-X^*R+X^*CX and r_C=R-CX. Then the lower comparator expression equals

K_C[p]+2 Re<r_C p,q+Xp>+<q+Xp,C(q+Xp)>
= (K_C-B)[p]+||C^(1/2)(q+Xp+C^-1 r_C p)||^2,

where B=r_C^* C^-1 r_C. If the reconstructed K<=K_C and every received compression bound truly bounds this B on the same coordinates, section 2 proves W(f)>0 for p!=0; if p=0 and q!=0 the tail floor proves strict positivity. This gives the entire fixed pole-null collar under the listed premises, not merely E85. The square completion can be taken in the physical Hilbert space because C is bounded and coercive; it does not require C^-1 r_C p to belong to D0.

## 4. Remaining checks (not certified by this note)

- Literal original signed EF to W, including Fourier normalization, paired prime multiplicities, parity, and the pole-null restriction; recheck IV010/IV011 source against current receiving definitions.
- Logarithmic domain and E85/Q85 decomposition: zero-extension projected sine and complete pole functions in D0; preservation of the form domain by finite projection; density with exact pole constraints.
- Common-coordinate attachment: check the energy-conditioned coordinates, frozen correction X, r_C, K lower grid, all compression majorants and physical enclosures against a single actual B. Historical notes provide partial source evidence, not a replacement for this full cross-stage check.
- Tail form order W_Q>=C on the entire constrained form domain, including infinite Gamma sums and signed prime shifts. CR-ALP-068 is an inherited classical derivation and exact constants audit.
- If the preceding checks close, state precisely fixed-radius pole-null positivity, then address non-pole-null directions if required by the intended criterion and arbitrary support extension or a valid globalization theorem. Nothing here proves either.

Do not promote the global Weil/RH ledger. No new numerical integration or solver needed for this generic algebraic transfer. CR-ALP-121 completion remains pending at staging.

## Addendum 2026-11-28 (PT): later records (text above is kept as written)

- "CR-ALP-121 completion remains pending" is superseded: the 121 frozen audit ran (run 45904940416; see custody/regroup-001-cr-alp/FINAL_HEAD.md).
- The section 4 checks were taken up in 123AT, 123AU and 123AV. 123AV reports the local classical assembly complete; 123AW (custody/regroup-001-cr-alp/W02_TERMINAL_ADMISSION_HANDOFF.md) requests terminal review. This is same-investigation review, not independent admission.
- Lean formalization status, including the 595 sine/cosine pairs: formalization/cr-alp/CHECKLIST.md.
- Arbitrary-support extension, global Weil positivity and RH remain open.
