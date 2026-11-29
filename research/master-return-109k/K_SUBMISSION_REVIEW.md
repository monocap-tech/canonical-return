# RETURN 109-K submission review (self)

Source: `LogCarrierSignedRadical.lean`, blob `d3d947e31c24742f41b3f04f96867b4f7c9717fb`, 16 theorems, all named in the axiom audit. Not yet compiled.

Gate K contents:
- finite-dimensional signed radical (kernel of signedGram, equal to 1 + compactPart a N);
- at an aperture with nonnegative form: the positive coordinate channel has closed range and a contraction of norm at most 1 maps it to the negative channel;
- essential gap: a uniform positive gap on the orthogonal complement of the radical, and a strict contraction factor there;
- characterization: a vector is in the radical iff its two channels have equal norm; the radical is trivial iff there is a uniform factor q < 1, iff there is a uniform positive gap for the arithmetic form;
- at the first crossing the radical is nontrivial and no factor q < 1 exists.

Distinction preserved: radical vectors have nonzero full sample coordinates (radical_not_sample_kernel, from 109-H).

Departure from the analytic interface note: the essential gap is proved directly on the carrier from compactness of compactPart, not through the quotient operator D on the positive range; orthogonality is taken in the carrier metric. No essential-norm statement is made.

Not included: the optional derivative and translation rigidity interfaces. Not proved: exclusion of a nonzero signed neutral vector, global positivity, RH.

Checks: theorem set equals print set; no sorry or axiom declaration.
