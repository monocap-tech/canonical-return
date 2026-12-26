# R5.6w — Terminal receiver inputs: surplus weights, deficit dictionary and coefficient assembly

Parent R5.6v, which took the surplus weights alpha and the receiver coefficients as given.

Weil circle symbol. For the parity-circle mode of label j (frequency omega=j pi/8), the hybrid lower symbol of AP/AQ/AS is
d_j = Re psi(1/4 + i j pi/16) - log pi - (2/5) sum_n 2 kappa_n cos(j pi log n/8) - (3/5)(399/50), kappa_n = log p/sqrt n over the 24 prime powers n<=54, with t=1/2 (CR-INT-T1D-AS section 1, RESIDUAL-PRODUCER-IDENTITIES section 1). The comparator needs:
- deficit synthesis T e_j = sqrt(b_j) u_j with b_j >= (t-d_j)/t on every label of the dictionary;
- completeness: every label with d_j < t is in the dictionary (otherwise the inequality q0 >= t(...) fails on it);
- surplus: d_j > t and 0 < alpha_j <= s_j/(t+s_j) = 1 - t/d_j, so alpha/(1-alpha) <= (d_j-t)/t (R D0^-1 R* in COMPARATOR-PROOF).

Evaluation: Re psi by 40-digit mpmath digamma below j=4096 and the Stirling series (to z^-8) above, checked against mpmath at 4096, 1e5, 7485764 and 55999999; the arithmetic phases frac(j log n/16) are reduced exactly by a 26-bit integer split of log n/16, checked against mpmath. The census sweeps every label of the parity below 56,000,000; beyond, d_j >= Re psi(1/4+iN pi/16) - log pi - (2/5) sum 2 kappa_n - (3/5)(399/50) > t since Re psi increases. Replacing -(2/5)A by +(2/5)A must break the dictionary bound (teeth).

Assembly. The stored Neumann coefficients equal Y Z (Y the authenticated action: even r421 expanded action, odd the R3.3a 32768 x 503 inventory with its pinned digest; Z the frozen coordinates), the trig centers equal sqrt(b) E h on the authenticated BK dictionary and exceptional basis, and the pole coefficients equal the frozen pole shift exactly. Column permutation must break the Neumann match.

Scope: float evaluation (symbol margins are about 1e-4 and larger, float error about 1e-12), not a directed enclosure. The meaning of the action rows Y rests on R5.6s/R5.6t; E and the coordinates are trial choices. No promotion; standing conditional index <=202.
