# R5.6p — Source normalization against the Weil explicit formula

Parent R5.6o 2af71a11 (native run 51831373796). R5.6k stated the source form

    q0[f] = <f, m_Gamma(D) f> - <f, A f>,  m_Gamma(xi) = Re psi(1/4 + i xi/2) - log pi,
    A = sum_{n=p^a<=54} kappa_n (T_{log n} + T_{-log n}),  kappa_n = log(p)/sqrt(n),

and recorded that its identification with the signed Weil form was not admitted (AP's source note not located). This intervention writes the identification and tests it.

## 1. Identification

Take f smooth and real on I=(-2,2), zero outside, with fhat(r)=int f(x) e^{irx} dx, and g=f*f~, g(u)=int f(x+u) f(x) dx, so h(r)=int g(u)e^{iru}du=|fhat(r)|^2 on the real line and supp g in (-4,4). The explicit formula for zeta (Weil; cf. Iwaniec–Kowalski, Analytic Number Theory, ch. 5), with rho=1/2+i gamma over nontrivial zeros, reads

    sum_rho h(gamma) = h(i/2) + h(-i/2) - g(0) log pi + (1/2 pi) int h(r) Re psi(1/4 + i r/2) dr
                       - sum_n Lambda(n)/sqrt(n) (g(log n) + g(-log n)).

Plancherel gives (1/2 pi) int m_Gamma |fhat|^2 = <f, m_Gamma(D) f> including the -g(0) log pi term. Since g is supported in (-4,4), only n<e^4, i.e. the 24 prime powers n<=54, contribute, with Lambda(n)/sqrt(n)=kappa_n; g(+-log n) are the two translation pairings, so the prime sum is <f,Af>. The pole terms factor as h(+-i/2)=m_+ m_- with m_+-=int f e^{+-x/2}; both vanish on the pole-null source (even: cosh(x/2) moment; odd: sinh(x/2) moment). Hence q0[f] = sum_rho h(gamma) on the stated source, i.e. q0 is the signed Weil functional with exactly the lane's constants. This identification is classical and is stated here as a written derivation, not a Lean theorem.

## 2. Executable falsification test

For four pole-null test functions (bump exp(-1/(1-(x/a)^2)) times 1+c x^2 even or x+c x^3 odd, a=2 and 1.7, c fixed by the pole moment), compute in float64/mpmath:

- q0 on the line: Gauss–Legendre Plancherel integral of Re psi to height 700 minus log pi ||f||^2 minus the 24 translation pairings;
- q0 on the lane's twisted parity circle: sum_j (m_Gamma(j pi/8) - a_j)|<u_j,f>|^2 plus the positive image correction G_sigma of R5.6k section 2;
- the zero side: 2 sum_{0<gamma<=700} |fhat(gamma)|^2 over the first 414 zeros (mpmath zetazero); |fhat(700)| < 1e-14.

Acceptance: all three agree within 1e-9; changing any one normalization constant (prime factor, log 2pi for log pi, psi shift 1/2 for 1/4) moves the line value by more than 1e-4 from the zero side; for a=2 the image correction exceeds 1e-7, so the circle form without it would fail.

## 3. Literal source-array semantics

With the same constants compute the true diagonal d_j = m_Gamma(j pi/8) - (2/5) a_j - (3/5) 399/50 in float64 and check the literal arrays authenticated by the R4.34 manifest (BD archive, sha256 pinned by R5.4d.4c1): every AW low floor (j<1024) and every AQ deficit bound t(1-b_j) and AS surplus bound t/(1-alpha_j) lies below the true d_j by less than 0.05; every unlisted j in [1024, 5.6e7) has d_j > 1/2; a sample above 5.6e7 has d_j > 1/2. A normalization error of size log 2 or a misplaced factor would break these gaps.

## Scope

Floating-point evidence only, no directed enclosure. It discharges nothing by itself; it is a falsification test of the source-form normalization premise A1 of R5.5, plus a semantic check that the arrays encode that normalization. The outer lift/action chain (BO lifts and normalization, correctors, action, tails, terminal transport), the 240-to-202 exceptional reduction and Lean stay open. No GRH or zero-location input enters any bound; zeros are used only on the test side. No promotion; standing conditional index <=202.
