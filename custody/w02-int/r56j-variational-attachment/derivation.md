# R5.6j — Conditional variational comparator attachment

Parent: R5.6i native run 50092184072, evidence 0d01bb71abcbb7feebd5159c42afff6f895864ae. Scope: AY/AZ → BA/BB → BD/BI → BJ → BK finite upper comparator; not source-form admission or exceptional-sector closure. Standing conditional index <=202 is unchanged. The local BK complement has codimensions 121 and 119, not 202.

## 1. Mathematical premises and orientation

On one physical parity Hilbert space let T and R be the finite deficit/surplus syntheses of AY; D0=diag(1-alpha)>0, D=I+R D0^-1 R*, H=D0+R*R, C=T*R, M=T*T. Inherit the physical source lower comparison q0[f]>= ( <(D+B)f,f>-||T*f||² )/2 on the pole-null source, with the even constant included as in BJ. The positive Gamma image is unused. Let B=(24/5)J0>=0, J0=(lambda I-A)/4, lambda=399/50. These are hypotheses of this attachment; they are not proved by the terminal matrix computation.

For a closed physical subspace g-perp, denote its orthogonal projection by Pi and the inverse of the compressed D+B by A_g^-1. For arbitrary trials v,z and r, completing squares in the dual expression gives

    <Pi r,A_g^-1 Pi r>
      = sup_{f in g-perp} (2 Re <r,f>-<(D+B)f,f>)
      <= ||Pi(r-Rv-B^(1/2)z)||²+<D0 v,v>+||z||².

Indeed the difference between the trial expression and the dual expression at f equals the sum of the nonnegative squares ||Pi(r-Rv-B^(1/2)z)-f||², ||D0^(1/2)v-D0^(-1/2)R*f||², ||z-B^(1/2)f||². This is valid without B invertibility or any numerical solve correctness. For Pi=I this gives AY; the same proof gives BJ.

## 2. Exact unprojected comparator and BA reoptimization

Let x be a deficit-coordinate vector, r=Tx, v=(V-cYZ)x, z=B^(1/2)PZx/21, c=8/35. Here P is carrier synthesis, V,Y,Z arbitrary trial matrices. Define

    E_V=HV-C*; B_V=M-CV-V*C*+V*HV;
    F=P*J0T; G=P*J0R; K=P*(B+B²)P/(441 c).
    L=F-GV+Y*E_V; Q_Y=GY+Y*G*-Y*HY; D_eff=K-c Q_Y.

Since B/21=c J0, direct expansion of the unprojected squares yields exactly

    U=B_V-c(L*Z+Z*L-Z*D_eff Z).

For the expansion, the surplus-only change V -> V-cYZ contributes -c(Z*Y*E_V+E_V*YZ)+c²Z*Y*HYZ. The arithmetic cross changes F-GV -> F-GV+cGYZ, contributing -c² Z*(GY+Y*G*)Z. The quadratic metric contributes +c Z*K Z. These are the complete mixed and quadratic terms. No variational minimum or equality with the inverse is claimed. BB supplies K=D1/21+c D2; R5.6i reviewed its local integration identities.

AZ's base expression B_V=M-sym(CV)+sym(V*E_V) follows by expansion. Its enclosure via Mhat-sym(Chat V) has operator error eta_M+eta_C||V||+||V||||E_V|| plus directed product rounding. BI forms E_Y=HY-G*, L=F-Y*C*+E_Y*V, Q_Y=sym(GY)-sym(Y*E_Y); these identities use H=H*. For symmetric norm, sym is contraction. Thus with exact trial matrices and input errors eh,rho,ef,eg, and grid S,

    errE=eh ny+eg+ceil(sqrt(nr))/S;
    el=ef+ny rho+errE nv+2 ceil(sqrt(rm))/S;
    eq=eg ny+ny errE+4r/S;
    ed=etaK+c eq+r/S.

The last term covers the directed floor in D_eff. The separate BA/AZ residual norm bounds are for the surplus trial only; they are not used as bounds on the full original inverse.

## 3. Ridge and directed rounding

For any x and y=Zx, the difference from the exact grid trial with Dhat+r0 I, excluding base and product rounding, is at most c(2 el ||x|| ||y||-(r0-ed)||y||²). Since r0>ed, completing the square gives c el²/(r0-ed)||x||². This is an upper bound on the original unregularized trial, not an equality, and no global norm penalty for L,D is paid again. The same trial Z is used for the subsequent pole correction. The audited fixed error is

    eta_fixed=eta_base+c(eprod+el²/(r0-ed))+m/S,
    eprod=4m/S+nz ceil(sqrt(rm))/S.

Here the two L*Z directed products, D*Z rounding propagated through Z*, final product rounding and symmetrization are covered by the stated Frobenius allowances; the final c-grid floor contributes m/S separately. nz is the inherited verified trial norm. Exact scalar reconciliation can recover the implied nz from eta_fixed; that alone does not independently certify its norm bound.

## 4. Pole projection and even constant

The unprojected residual operator Rcal=T-R(V-cYZ)-c J0 PZ loses precisely (Rcal*g)(Rcal*g)*/||g||² when the residual norm is replaced by its Pi-projection. The other trial costs do not change. In even parity add T0=sqrt(b0/8)*1 with zero columns in V,YZ,Z. Its unprojected diagonal is b0/2 and offdiagonal is Rcal*T0; the full pole vector includes <g,T0>. The old ridge correction acts only on the old-coordinate block. The cross-column error has operator norm equal to the Euclidean norm of the error vector (the symmetric offdiagonal block has eigenvalues ± that norm). For true pole vector p+e_vec, ||e_vec||<=e, and coefficient k<=1/||g||² with g_lo<=||g||², the projection error is bounded by

    k(2||p||e+e²)+(1/g_lo-k)(||p||+e)².

Two fixed-grid floor steps give at most 2N/S when 0<=k<=1, as in these g norms. This is the BJ allowance, not a justification of the archived physical pole pairing intervals themselves. Those intervals and the even constant floor remain inherited. The resulting grid Mhat_BJ plus eta_total I upper bounds the compressed inverse comparator under the stated premises.

## 5. BK subspace and physical return

Write normalized Q and E for the retained proposed/frozen bases with k+e=N. Let delta>=||Q*Q-I||<1, dE>=||E*E-I||<1, cross>=||Q*E||, eps>=||Mhat_BJ Q-Q Lambda||, ell>=||Lambda||, mn>=||Mhat_BJ||. The column spans have full rank. On ran Q, using v=Qa, the Rayleigh upper bound (1+delta)(ell+eps)/(1-delta) follows from Q*Q and residual bounds. For unit x perpendicular to ran E, split x=y+z into ran Q and its orthogonal complement. Complementary dimensions and the principal-angle identity give ||z||<=||P_Q P_E||<=cross/sqrt((1-delta)(1-dE))<=rho=cross/((1-delta)(1-dE)). One elementary proof is to use orthonormal bases of ran Q and ran E and their orthogonal complements; the squared norms of the two complementary overlap blocks coincide by the identity for the squared singular values of the associated orthogonal block matrix. This uses k+e=N and cannot be inferred from small cross alone without that dimension condition.

For y=Qa, ||a||<=||y||/sqrt(1-delta). Since z is perpendicular to ran Q, <z,Mhat_BJ y>=<z,(Mhat_BJ Q-Q Lambda)a>. Consequently

    beta=max(0,(1+delta)(ell+eps)/(1-delta))
          +2 rho eps/(1-delta)+mn rho²+eta_total

is an upper bound on the comparator on E-perp. R5.6h recomposed this formula exactly for both parity witnesses. For physical f in g-perp satisfying T*f in E-perp, let x=T*f. Energy Cauchy gives ||x||^4=|<Tx,f>|² <= <Pi Tx,A_g^-1 Pi Tx><A_g f,f> <= beta ||x||² <A_g f,f>. If x=0 the conclusion is immediate; otherwise divide by ||x||². Thus q0[f]>= (1-beta)||f||²/2 since A_g>=I. The two replay thresholds are beta<1-2mu, mu=17/10000 even, 53/10000 odd, on the stated physical complement. These give conditional complement codimensions <=121+119=240; the later 202 result requires the separate exceptional-sector and action-chain attachment.

## 6. Native discrimination and non-admission

The audit pins historical notes and both R5.6g receipt commits, recomputes noncommuting algebraic identities in a free word algebra, reconciles exact scalar allowances from committed logs, independently checks etaK from the literal archived BB metric endpoints, and checks the final ridge margin and terminal beta. It does not recompute dense contractions or rederive the source lower comparison, original pole pairing enclosures, original AQ/AS input semantics, or the later 202 reduction. Reconstructed scalar nz is a ledger consistency check only. No Lean or unconditional mathematical promotion.
