# R5.6u — Terminal transport: the continuous shift-action enclosures from first principles

Parents R5.6p-R5.6t. The terminal certificate (R4.29 even / R3.3b odd, reconciled by R4.46c and admitted conditionally by R4.47 at index <=202) represents the receiver residual r = V - S - z on 262144 (even) or 131072 (odd) cells of width h, with z=(I+B)U, B=(6/5)(399/50 I - A), A=sum kappa_n (T_{log n}+T_{-log n}), and U the frozen cell-step proposal. It uses the rounded cell means Zbar (error eZbar) and the within-cell variance enclosure Gz. R4.46c and R4.47 state that Gz/Gs and the continuous integration premises are reused, not regenerated; R5.1/R5.2 regenerated the producers literally with the same code.

Closed forms: for a signed shift a with a/h = k + theta, the translated step on cell i equals U[i-k-1] on the first fraction theta and U[i-k] on the rest (zero extension). Hence the exact cell mean of z is (1+(6/5)(399/50))U[i] - (6/5) sum_a kappa_a (theta_a U[i-k_a-1] + (1-theta_a) U[i-k_a]), and the exact within-cell variance Gram is

    h sum_{a,b} (6/5)^2 kappa_a kappa_b (min(theta_a,theta_b) - theta_a theta_b) D_a^T D_b,   D_a[i] = U[i-k_a-1]-U[i-k_a],

since the deviation of each translate inside a cell is (U[i-k-1]-U[i-k])(1_{t<theta}-theta), and the integral of two such indicators over a unit cell is min(theta_a,theta_b)-theta_a theta_b. Thetas use 40-digit logarithms; the sums are float64.

Acceptance: the operator norm of the exact-minus-archived mean, sqrt(lambda_max(h Delta^T Delta)), is at most eZbar; Gz minus the exact within-cell Gram is positive semidefinite; and replacing 6/5 by 1 moves the mean by more than 100 eZbar. Inputs are authenticated by the sha256 values recorded in the terminal result.json, as R4.46c does.

Scope: float evaluation of exact closed forms, not a directed enclosure. It does not test Gs (receiver and surplus smooth parts) or the PV/PS cell averages, and does not redo the terminal Sylvester comparison (exact in R4.46c) or the 240-to-202 bookkeeping. No promotion; standing conditional index <=202.
