# R5.6i — AX/BB analytic identity and directed-grid range review

**Jurisdiction:** local arithmetic identities and conditional scalar range contracts for the pinned AX and BB evaluators. Parent: R5.6h evidence commit `497a04e591f269e3a48170fc63ba1f8f9b7d1a08`. The R5.6g replacement proposal witnesses are admitted only within the replay model. No promotion of the original Weil form, source/form or lift/action chain is made.

## 1. Source model and identities

Let I=(-2,2); extend functions by zero outside I. For positive same-parity j,k put omega_j=j*pi/8, u_j=cos(omega_j x)/2 in even parity, and u_j=sin(omega_j x)/2 in odd parity. They are restrictions of unit-norm circular modes on the length-eight circle; in particular their I-norms are at most one. Let

    A = sum_{n=p^a<=54} kappa_n (T_{log n}+T_{-log n}),
    kappa_n = log p / sqrt n,
    lambda = 399/50,
    J0 = (lambda I - A)/4.

Here T_s f(x) means the restricted, zero-extended f(x+s). The operator definition and the AM premise ||A||<=lambda are inherited hypotheses, not consequences of the scalar checker. T_s^*=T_{-s}; hence A is self-adjoint and 0<=J0<=lambda/2.

### AX: shifted overlap

Write s=log n, Delta=omega_j-omega_k, Sigma=omega_j+omega_k, sigma=(-1)^p. By reflection in x=0 the two equal-parity shift inner products are equal. Using symmetry of their sum, their total is

    (1/4) integral_{-2}^{2-s}
       [ cos(Delta*x+omega_j*s) + sigma*cos(Sigma*x+omega_j*s) ] dx.

For j!=k the difference term is

    (2/pi)/(j-k) *
       [sin(2*Delta+omega_k*s)-sin(-2*Delta+omega_j*s)].

For j=k it is (4-s)*cos(omega_j*s)/4. The sum term is

    sigma*(2/pi)/(j+k) *
       [sin(2*Sigma-omega_k*s)-sin(-2*Sigma+omega_j*s)].

Because j,k have the same parity, sin and cos of 2*Delta and 2*Sigma are exact exclusive selectors in {-1,0,1}. In particular the AX numerator radius of eight G-grid ticks accounts for two phase coordinates with radius four each, not four simultaneous contributions. The code's sign correction for negative j-k exchanges directed endpoints before dividing by a positive denominator. The unshifted overlap has the corresponding difference/sum sine terms and diagonal 1/2. Thus its subtraction of the weighted shift sum and division by four yields J0 entries, conditional on the source model.

AX uses directed root weights on the W-grid and two-stage radix splitting. BB's cross-check uses unit weights, so each root bracket is [G,G+1] on the G-grid. R5.6i treats this unit-weight path separately; it does not silently generalize its tighter bounds to arbitrary weights.

### BB: cellwise integration

The endpoints for each shift are x_+=2-s and x_-=-x_+. The positive shift is active to the left of x_+, the negative shift to the right of x_-. Together with -2 and 2, 24 shifts give 50 endpoints and 49 cells. The rational log brackets determine their strict ordering. On every cell, J0 u_j is a linear combination a_j cos(omega_j x)+b_j sin(omega_j x). The base coefficient is lambda/8=399/400, and the contribution from each active shift is -kappa_n/8 times the addition-formula coefficient of that shift. In even parity these coefficients are (cos theta, -sin theta) for +s and (cos theta,+sin theta) for -s; in odd parity they are (sin theta,cos theta) and (-sin theta,cos theta), respectively. These match the signed updates in the pinned bb_metric.py.

For each nonzero even frequency m, endpoint angle is sign*(m*pi/4-m*pi*s/8). The code's ep() uses exclusive exact selectors for sin and cos of m*pi/4, and the R5.6f phase brackets. The antiderivatives are sin(omega_m x)/omega_m and -cos(omega_m x)/omega_m; for m=0 the cosine integral is the cell length and the sine integral is zero. Negative m keeps the cosine integral and negates the sine integral. If C_d,S_d,C_s,S_s denote cosine/sine integrals at the difference and sum frequencies, the product integrals are

    cos_j cos_k: (C_d+C_s)/2
    sin_j sin_k: (C_d-C_s)/2
    sin_j cos_k: (S_d+S_s)/2
    cos_j sin_k: (S_s-S_d)/2.

Each exact elementary product integral has absolute value at most the cell length. The four cellwise coefficient products therefore enclose D2_{jk}=<J0 u_j,J0 u_k>. Multiplying the appropriate cell coefficient by u_j's factor 1/2 encloses D1_{jk}=<u_j,J0 u_k>. Both matrices are symmetric. The sym operation takes the hull of two interval enclosures of the same real entry, so cannot destroy containment.

For the normalized BB quadratic metric, with B=(24/5)J0, c=8/35, and synthesis P (distinct from the scalar phase cap), one has the identity

    P*(B+B^2)P/(441*c) = D1/21 + (8/35) D2.

Indeed B/(441*c)=J0/21 and B^2/(441*c)=c J0^2. This is only the stated quadratic metric normalization, not an admission of the subsequent variational comparator or the full source/operator chain.

## 2. Scalar range propagation

On a G-grid represent an interval by an absolute endpoint cap a and a width cap w. Addition adds both caps; division by a positive integer k gives caps ceil(a/k), ceil(w/k)+2. For the directed product of two intervals with caps (a,w),(b,v), the caps are ceil(ab/G), ceil((av+bw)/G)+2. The second follows by writing xy-x'y'=x(y-y')+y'(x-x'). All rounded bounds use mathematical integers. The checker does not test a fixed-width implementation by doing the same fixed-width computation.

For BB endpoint lengths, R5.6f brackets for 4-log n yield exact integer-grid outer endpoints for 2-log n. Sorting and subtracting endpoints gives 49 positive disjoint cell-length brackets whose upper lengths sum to at most 4G+48. A true endpoint integral is enclosed by directed antiderivatives; its width follows from the two endpoint phase errors, the 8/pi bracket contained in [4kl,4ku], directed division and product-to-sum. The absolute cap for each elementary product integral can then be sharpened to its cell upper length plus its enclosing width. This sharpening depends on the analytic identity and containment just established; it is not an inference from post-overflow values.

The BB coefficient cap is the base cap plus twice the sum of the 24 directed kappa/8 product caps. The checker bounds the complete raw D1,D2 accumulation cell by cell before using the source-model norm bounds |D1_jk|<=lambda/2, |D2_jk|<=(lambda/2)^2. Since the original intervals contain the exact entries, their absolute endpoints are bounded by these true caps plus their widths. This supplies preconditions for the final normalized metric products. The row/column errors in the BB-AX overlap test use the tighter AX unit-weight interval widths rather than the generic int64 endpoint cap.

BB's radix product splits a=G*q_a+r_a and b=G*q_b+r_b, 0<=r<G. For |a|,|b|<64G the partial sum is bounded by (4096+128+1)G, while the largest undivided remainder product is (G-1)^2. AX's analogous guard at 100G has partial-sum bound 10201G. The checker treats strict signed int64 range as a sufficient condition; every bound applies before the arithmetic being justified.

## 3. Evidentiary limits

The native checker authenticates the four pinned sources, uses R5.6f's exact scalar premises, computes all range bounds in arbitrary-precision integers, and checks the two scaled sides of BB's AX overlap test separately. It does not rerun the 960-carrier metric or infer equality of historical arrays from overlap of their intervals. No proof of the AM source norm, domain identification, global comparator, variational theorem, remaining dynamic paths, or Lean theorem is supplied here.

The earlier guarded replay's retained proposal arrays are evidence for the replacement reconstruction, not recovery of missing original proposals. R5.6h independently authenticated them. This review is a bounded next intervention on the analytical prerequisites; its successful native execution would authorize only the named conditional scalar contracts.

Standing conditional negative-index bound: N_- <= 202, unchanged.
