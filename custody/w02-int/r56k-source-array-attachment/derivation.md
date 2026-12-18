# R5.6k — Source lower comparison and AQ/AS/AW semantic replay

Parent: R5.6j evidence 6c8bd9d35383b5cd5c5ec211c54a9080ffc380f8, native run 50093370490. Scope: conditional source lower comparison from the stated physical Gamma-minus-arithmetic form, and regeneration of its literal finite arrays. Standing conditional index <=202 unchanged; the local BK complement still has codimension <=240.

## 1. Source and parity premises

On I=(-2,2), take smooth compactly supported tests subject to the two Mellin pole moments, and extend them by zero to the line. The proposed source normalization is

    q0[f] = <f,m_Gamma(D)f> - <f,Af>,
    m_Gamma(xi) = Re psi(1/4+i xi/2)-log pi,
    A = sum_(n=p^a<=54) kappa_n (T_(log n)+T_(-log n)),
    kappa_n=log(p)/sqrt(n),

where T is restricted zero-extended translation. This is the source expression used by AW/AY; identification with the actual signed Weil form and all outer transfer hypotheses is NOT admitted by this record. In particular AP's original source note was not located in the previously extracted BB/AS note collection; the present argument states the normalization explicitly, rather than treating a missing note as inspected.

Embed by zero extension in (-4,4), with period-eight boundary in even reflection parity and antiperiod-eight boundary in odd reflection parity. The parity basis is the normalized cosine with j positive even, or sine with j positive odd, at frequency j*pi/8; the even constant is 1/sqrt(8). Parseval gives sum_j |<u_j,f>|²=||f||² for the restricted modes u_j, including the constant. The extension must be the indicated twisted parity embedding, not an arbitrary periodic extension for odd j.

All prime shift lengths are <4. For x,y in I, a wrapped translation would have displacement at least 8-log(n)>4. Thus the twisted circle and line arithmetic pairings agree exactly, with multiplier a_j=2 sum kappa_n cos(j*pi*log(n)/8).

## 2. Gamma image

Write x=xi/2, a=l+1/4, b=2a. The digamma series gives the constant m0= -gamma-pi/2-3 log 2-log pi and summands

    x²/[a(a²+x²)] = 1/a - 2b/(b²+xi²).

With the standard Fourier multiplier convention the kernel of 2b/(b²+xi²) is exp(-b|s|). The twisted circle resolvent is obtained by summing images exp(-b|x-y+8k|) sigma^k, sigma=+1 even or -1 odd. On I the nonzero-image kernel equals

    [sigma exp(-8b)/(1-sigma exp(-8b))]
       (exp(b(x-y))+exp(-b(x-y))).

Subtracting the circle Gamma expression from the line Gamma expression therefore adds this image quadratic form. For reflection parity sigma the two exponential moments satisfy m_-=sigma m_+; their product changes sign in odd parity, cancelling the leading sigma. Thus the correction is

    G_sigma[f]=sum_(l>=0) 2 exp(-8b)/(1-sigma exp(-8b)) |<v_b,f>|² >=0,

where v_b=cosh(bx) or sinh(bx). The l=0 moment vanishes on the stated pole-null source. Absolute convergence of image pairings follows from support |x-y|<4: the image factor is O(exp(-4b)), uniformly summable over l. The diagonal symbol itself can be evaluated on smooth compact tests by the digamma series and Fourier decay. This gives the AW positive image formula under the stated source normalization.

## 3. AM norm and hybrid split

AM uses 16384 equal physical cells with positive weights h_i, extended by zero outside I. Each signed shift of a cell meets at most two target cells, given by floor(M log(n)/4) and its successor (negative shift uses the opposite floor). The exact directed upper coefficients and cellwise maximum bound ensure Ah <= lambda h almost everywhere for lambda=399/50. Since the kernel is symmetric and nonnegative, weighted Schur/Cauchy gives |<Af,f>|<=lambda ||f||²; equivalently use 2|f(x)f(y)| <= |f(x)|² h(y)/h(x)+|f(y)|² h(x)/h(y) in each shift pairing. The step-weight generation is a proposal; the Python-integer terminal cell inequalities certify the bound.

Then q0 equals the hybrid circle diagonal d_j=m_Gamma(j*pi/8)-(2/5)a_j-(3/5)lambda plus the nonnegative image correction and (3/5)(lambda I-A). Put t=1/2, B=(6/5)(lambda I-A). This explains the sign and factor B without consuming the same arithmetic energy twice.

## 4. Scalar Gamma lower bounds and array semantics

For x=j*pi/16, f_x(a)=x²/[a(a²+x²)] is nonnegative, decreasing and convex for a>0. For convexity, f''=2/a³-2a(a²-3x²)/(a²+x²)^3>=0 (clear after multiplying positive denominators). The tail l>=32 is at least the integral from t0=129/4 to infinity, namely (1/2)log(1+(x/t0)²); by the trapezoidal inequality it is also at least that integral plus f_x(t0)/2. For j>=1024 and x0=1024*pi_lo/16, x>=x0>t0. The first 32 terms are bounded below by sum 1/a - sum a/x0²; f_x(t0)/2>=1/(2t0)-t0/(2x0²), and the integral is >=log(x/t0). Hence

    m_Gamma(j*pi/8) >= log(j)+constant

with the downward constant in aq_scan.py. Monotone rational logarithm brackets give the dyadic log-table lower bound. The low-index AW floor instead uses the 32 exact positive rational terms at x=j*pi_lo/16 and the integral lower bound, with directed rounding of its log argument. The Euler constant upper bound in am_high.py is the classical harmonic-log integral bound H_n-log n-1/(2(n+1)) (n=1024); it is used with downward log n. The rational log and pi brackets are as in R5.6f. These elementary analytic inequalities are part of this written derivation, not Lean theorems.

AQ approximates the 24 signed prime cosine terms at D=10^9. The two-digit phase error is <1/4000; directed weights use ceil( kappa_n D) and factor two; the signed weight discrepancy plus floor error is bounded by 3/D per term. With sum weights<25D the total error is <1/150. The resulting a_upper and Gamma lower bound imply d_j>=d_lower. AQ checks every j>=1024 up to N-1=55,999,999 and uses the log-tail inequality at N to prove d_j>t for j>=N. The finite deficit weight is b_j=ceil(W*(t-d_lower)/t)/W on positive deficits, W=10^8. AS reuses the exact AQ prelude and takes alpha_j=floor(W*(d_lower-t)/d_lower)/W on selected strictly positive surpluses. AW uses downward low d_j, with b=(W-2d_grid)/W or alpha=floor(W*(2d_grid-W)/(2d_grid))/W. BJ's even constant is the j=0 deficit with its own basis normalization.

For each selected surplus alpha<1 and alpha<= (d_lower-t)/d_lower, so t/(1-alpha)<=d_lower. Unselected nondeficit coordinates are bounded below by t. For each deficit d_j>=t(1-b_j). Summation in the Parseval frame gives

    q0[f] >= t ( <(D+B)f,f> - ||T*f||² ) + G_sigma[f],
    D=I+R diag(1-alpha)^(-1) R*,

where T and R have columns sqrt(b_j)u_j and sqrt(alpha_j)u_j. No surplus or deficit coordinate is counted twice; zero weight or equality at baseline need not be selected. This is the conditional source premise of R5.6j.

## 5. Native acceptance and remaining limits

The native intervention authenticates exact source bytes and archived literal NPZs, executes the complete AQ finite scan (not merely selected frequencies), AS and AW, and verifies equality of every regenerated array entry with the admitted comparator input. It independently checks the normalized low/high partition, constant deficit, exact positive surplus weights, and the source dimensions against R5.6b. Fixed-width pre-arithmetic bounds for AQ's phase/weight products follow from the original table bounds and independently verified scalar caps; no dense Gram or inverse is rebuilt.

This is a bounded local source attachment, conditional on the explicit source expression and classical Fourier/digamma identities. It does not establish equivalence of that expression to the original Weil form or later source/form/lift obligations, independent pole pairing intervals, every dynamic path, the 240-to-202 exceptional-sector reduction, or Lean. A source replay failure must remain localized; no mathematical promotion by byte equality alone.
