# R5.7b — Closed form of every finite-head action row, and an independent Arb check of all of them

Parents: R5.6s (BQ signed action equals the Weil line form on 2 tiles per parity, floating), R4.45b (directed
replay of the frozen finite action with the archived evaluator), R5.7a (Lean, 240 to 202 on named hypotheses).
Plan: weil/cr-int/enclosure-lean-plan-2026-12-27.md, steps 1 and 2. Standing stays conditional index <=202.

## 1. Setting

Window [-2,2], written y = x+2 in [0,4]. Neumann modes e_n(y) = cos(w_n y), w_n = n pi/4, mass
M_n = int_0^4 e_n^2 = 4 (n=0) or 2. Fourier convention f^(r) = int f(x) e^{irx} dx. The Weil line form of R5.6p/R5.6s is

    q0(f,g) = A(f,g) - P(f,g),
    A(f,g) = (1/2pi) int_R (Re psi(1/4+ir/2) - log pi) f^(r) conj g^(r) dr,
    P(f,g) = sum over the 24 prime powers k = q^j <= 53 of (log q / sqrt k) [<f(.+s),g> + <f,g(.+s)>],  s = log k.

All shifts satisfy s <= log 53 < 4, so every translate overlaps the window. Pole-null lifts in parity p (p = 0 even,
1 odd): v_i = e_{n_i} - r_i e_p with r_i = (1/4 + w_p^2)/(1/4 + w_{n_i}^2), which makes v_i^(+-i/2) = 0 (both
int_0^4 cos(w y) e^{-+y/2} dy are proportional to (1 - (-1)^n e^{-2})/(1/4 + w^2)). Every lift index has n_i = p mod 2
and n_i > p, so 0 < r_i < 1. The row entry is q0(e_m / sqrt(M_m), v_i) for m = p, p+2, ..., up to the cutoff.

## 2. Archimedean part

Series: Re psi(1/4 + ir/2) = -gamma + sum_{k>=0} [1/(k+1) - 2a_k/(a_k^2 + r^2)], a_k = (4k+1)/2, because
(k+1/4)/((k+1/4)^2 + r^2/4) = 2a_k/(a_k^2 + r^2).

Exchange of sum and integral. Write the k-th term as [1/(k+1) - 2/a_k] + 2r^2/(a_k(a_k^2+r^2)). The first brackets
are all negative with sum psi(1/4)+gamma = -(pi/2 + 3 log 2). The second are nonnegative, and their partial sums are at
most sum_{a_k<=|r|} 2/a_k + sum_{a_k>|r|} 2r^2/a_k^3 <= C(1 + log(1+|r|)). So every partial sum is bounded by
C'(1 + log(1+|r|)) uniformly. For window functions |f^(r) g^(r)| <= C''/(1+r^2), so the product is integrable and
dominated convergence lets the series be integrated term by term.

Each term: (1/2pi) int 2a/(a^2+r^2) f^ conj g^ dr = int int f(x) g(y) e^{-a|x-y|} dx dy, and the constants give
c<f,g>. For cosines on [0,4], u(x) = int_0^4 e^{-a|x-y|} cos(w_n y) dy = [2a cos(w_n x) - a e^{-ax} - a(-1)^n e^{-a(4-x)}]/(a^2+w_n^2),
and with int_0^4 cos(w_m x) e^{-ax} dx = a(1 - (-1)^m e^{-4a})/(a^2+w_m^2) (and its mirror image),

    J_a(m,n) = int int cos(w_m x) cos(w_n y) e^{-a|x-y|} = 2a M_m d_mn/(a^2+w_n^2) - a^2 (1-(-1)^m e^{-4a}) (1+(-1)^{m+n}) / ((a^2+w_m^2)(a^2+w_n^2)).

Opposite parities give 0 off the diagonal, so the parities decouple. For m != n of the same parity,

    A(e_m,e_n) = sum_k 2a_k^2 (1 - (-1)^m E_k)/((a_k^2+w_m^2)(a_k^2+w_n^2)),   E_k = e^{-4a_k} = e^{-2(4k+1)}.

The E-free part is a divided difference: a^2/((a^2+M)(a^2+N)) = [M/(a^2+M) - N/(a^2+N)]/(M-N), and
sum_k 2w/(a_k^2+w^2) = Im psi(1/4 + iw/2). Hence sum_k 2a_k^2/(...) = 2(D0(w_m) - D0(w_n))/(w_m^2 - w_n^2) with
D0(w) = w Im psi(1/4+iw/2)/2. On the diagonal, sum_k [M/(k+1) - 2a_k M/(a_k^2+w^2)] = M(Re psi + gamma), so

    A(e_n,e_n) = M_n (Re psi(1/4+iw_n/2) - log pi) + [Im psi/(2w_n) + Re psi'/4] - (-1)^n sum_k 2a_k^2 E_k/(a_k^2+w_n^2)^2,

with the bracket replaced by Re psi'(1/4)/2 at n = 0 (the limit of the divided difference).

## 3. Prime part

Same parity, m != n: 2 int_0^{4-s} cos(w_m(y+s)) cos(w_n y) dy = 2(w_n sin(w_n s) - w_m sin(w_m s))/(w_m^2 - w_n^2),
using sin(4(w_m -+ w_n) +- w_n s) = +-sin(w_n s) for m = n mod 2. The second translation equals the first by the
reflection y -> 4-s-y (and cancels it for opposite parity). Diagonal: (4-s) cos(w_n s) - sin(w_n s)/w_n, or 2(4-s) at n = 0.
With D(w) = D0(w) + w sum_k (log q/sqrt k) sin(w log k), the non-image part of q0(e_m,e_n), m != n, is
2(D(w_m) - D(w_n))/(w_m^2 - w_n^2) = 32 (D_m - D_n)/(pi^2 (m^2 - n^2)).

## 4. The row, and the image series

    q0(e_m/sqrt M_m, v_i) = [Q(m,n_i) - r_i Q(m,p) + I(m,i)] / sqrt M_m,
    I(m,i) = -(-1)^p sum_{k>=0} 2a_k^2 E_k/(a_k^2+w_m^2) [1/(a_k^2+w_{n_i}^2) - r_i/(a_k^2+w_p^2)],

where Q is the non-image closed form above (divided difference off the diagonal, the diagonal formula when m = n).
The k = 0 bracket is exactly 0 because a_0^2 = 1/4 and r_i is the pole-null ratio. For k >= 1 each summand is at most
2E_k * 2/a_k^2 <= 4E_k, so stopping after k = K leaves at most 4 e^{-2(4K+5)}/(1 - e^{-8}): 5.8e-140 for the archived
K = 39 (bq_action.py's `tail`), 4.2e-53 for K = 14 used here.

This is, term by term, what bq_action.py evaluates (entry(), d, bd, ad, mG, ex, tr), so the archived rows are this
closed form, for every m at once. Proof status: written here on paper; not in Lean.

## 5. Independent Arb check of every row (script custody/w02-int/audits/w02_r57b_arb_rows.py)

Inputs are rebuilt exactly as R4.45b with the same pins (frozen action sha256 527108dc... even, 1f651dc8... odd; union
lift support 269 even, 507 odd; exact coefficient matrix). Every row is evaluated from sections 2-4 in Arb at 192 bits
(acb digamma and trigamma, arb sin, cos, log, exp, pi; nothing from bn_energy.py or bq_action.py), multiplied by the
exact coefficients in Arb, and compared with the frozen centers. Test per column block: upper bound of the Frobenius
distance, plus ||action||_F times the coefficient error, below the block's original finite_error budget.

| Parity | Rows (m) | Entries | Max |Arb - frozen| | Max ball radius | Worst block ratio | Time |
|---|---|---:|---:|---:|---:|---:|
| even | 8,193 (0 to 16,384) | 2,040,057 | 1.0e-12 | 4.6e-25 | 0.0016 | 19 s |
| odd | 32,768 (1 to 65,535) | 16,482,304 | 1.0e-12 | 2.0e-24 | 0.0008 | 172 s |

The largest deviation is the frozen 10^-12 output grid itself. Negative controls (must fail) all fail where they can
discriminate: halved primes and dropping the image series fail on low and on the last 64 rows of both parities;
log 2pi in place of log pi fails on rows 0-63 of both parities and, as in R5.6s, cannot discriminate on the last rows,
where no row index meets a lift index (lift indices stop at 5,160 even and 5,185 odd) and the Gram block is zero.

Result: every frozen finite-head action entry used downstream equals q0(e_m/sqrt M_m, v_i) times the coefficients
within 1.2e-9 in Frobenius norm per block, under 0.2% of each budget, checked by an evaluator that shares no code with
the archived one. Runs were local (python-flint 0.9.0, Python 3), no CI.

## What this does not cover

- Rows beyond the cutoff (the tail lemma, R5.6t) and the scalar constants of R5.6p/r/t/w (plan step 3).
- The analytic hypotheses named in the Lean structure (R5.7a).
- The derivation is not formalized. Independent audit pending. No promotion.
