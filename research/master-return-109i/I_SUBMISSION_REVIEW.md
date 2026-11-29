# RETURN109-I pre-submission review

Source: `LogCarrierFirstCrossing.lean`, blob `4dd7af0b1c03aa174d424ef2d1a4b5e075959d00`, 28 theorems, all named in the axiom audit. Not yet compiled.

## Route

For a fixed bound A and one prime cutoff N > exp(2A), the arithmetic form of every aperture a <= A is the restriction to the aperture-a carrier of one functional on the common spectral coordinate space,

    phi(v) = ||v||^2 + b(j v),

with j the physical map and b continuous on physical L2 (`arithmeticForm_eq_phi`). Compactness of j at aperture A, an a.e. subsequence of spectral coordinates and Fatou give a realization of every physical limit with norm at most one (`limit_realization`). No weak topology is used.

- Seed (`positivity_seed`): unit negative vectors at apertures 1/(n+1) would give a limit supported at the origin, hence zero, while b of the limit is at most -1.
- First crossing (`first_crossing`): the largest nonnegative aperture is attained (dilation compression gives left closure); unit negative vectors above it give a unit vector with phi = 0.
- Neutral mode (`first_crossing_neutral_mode`): a zero of a nonnegative symmetric form is in the kernel of 1 + K.

## Scope checks

- `nonneg_of_neutral_exclusion` is conditional: its hypothesis (no nonzero kernel at any positive aperture) is not proved anywhere.
- The seed is existential. No explicit aperture is given.
- Strict aperture monotonicity (109-J), the signed radical analysis (109-K) and any passage to the Weil criterion or RH (109-L) are not claimed.
- The existence of some aperture with a negative value is a hypothesis, not a result.
