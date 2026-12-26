# R5.6v — Terminal transport: receiver and surplus cell averages and the smooth variance Gs from first principles

Parent R5.6u. The terminal certificate (R4.29 even / R3.3b odd, reconciled by R4.46c, admitted conditionally by R4.47 at index <=202) encloses the receiver residual r = V - S - z through the rounded cell averages PV (receiver V), PS (surplus action S on the cell-step U), the surplus coefficients SC, and the smooth within-cell variance bound Gs = (h/3)^2 young(Gd, Gp) for s = V - S. R4.46c/R4.47 reuse these; R5.1/R5.2 only regenerated them with the producers' own integer FFT. R5.6u checked the shift part (Zbar, Gz).

Semantics (receiver.npz at the receiver evidence commit, sha256 pinned): on I=[-2,2),
- Neumann rows: coefficient times cos(n pi (x+2)/4)/sqrt2, constant 1/2 for n=0;
- parity-circle rows: coefficient times cos(j pi x/8)/2 (even, constant 1/sqrt8) or sin(j pi x/8)/2 (odd);
- pole: coefficient times cosh(x/2) (even) or sinh(x/2) (odd);
- surplus: S u = sum_j alpha_j/(1-alpha_j) <psi_j,u>_I psi_j with psi_j the parity-circle modes, i.e. R D0^-1 R* with D0 = diag(1-alpha) (COMPARATOR-PROOF.md). alpha = surplus_weights/1e8 are taken as given (AS producer).

Every term is amp * cos(J pi x/8 + Q pi/2) with integers J, Q (Neumann: J=2n, Q=n). Its exact mean over cell i is cos(2 pi K/(16 nc)) * sinc(J pi/(4 nc)) with K = J(4i+2-2nc) + 4 nc Q reduced exactly mod 16 nc in int64; the pole means are (4/h) sinh(h/4) cosh or sinh of (x_mid/2). The check sums these directly (no FFT, no aliasing step). The surplus projection <psi_j,u>_I is h sum_i U_i times the same cell means.

Closed forms on I for the Grams: int cos(Kx'+Q pi/2) over I = 16 cos(Q pi/2) sin(K pi/4)/(K pi) (4 cos(Q pi/2) at K=0), products by the sum formula, pole cross terms from int e^{ax} cos(...) with exact angle tables. Then Var = int_I s s^T - h sum_i avg_i^T avg_i (exact within-cell variance Gram of s) and Der = int_I s' s'^T.

Acceptance, per parity: SC agrees to float precision and alpha instead of alpha/(1-alpha) is far off; PV and PS errors are at most ePV and ePS in operator norm sqrt(lambda_max(h D^T D)), and pointwise at most ePV/sqrt(4n), ePS/sqrt(4n) up to 1e-13 float slack; a wrong pole function (sinh for cosh) or wrong weight misses by more than 100 times the claimed error; Gs - Var and Gs - (h/3)^2 Der are positive semidefinite; Var is PSD and (h/pi)^2 Der - Var is PSD (Poincare sanity).

Scope: float evaluation of exact closed forms, not a directed enclosure. Receiver coefficients and the surplus weights are inputs (their producers are separate lane obligations). The terminal Sylvester comparison (exact in R4.46c) and the 240-to-202 bookkeeping (R4.47) are not redone. No promotion; standing conditional index <=202.
