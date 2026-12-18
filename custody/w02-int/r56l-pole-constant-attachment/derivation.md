# R5.6l — Independent pole-pairing and constant attachment

Parent R5.6k: 76bfe663eec8d6ab468859aa510c7ce68741a2d9; native run 50226280598. Jurisdiction: the literal pole/constant input vectors used by the guarded BK replay, not an unconditional identification of the Weil form. The standing conditional index <=202 is unchanged.

Let g(x)=cosh(x/2) in the even parity and sinh(x/2) in the odd parity on I=(-2,2). Let u_j be the normalized restricted parity-circle modes (cos or sin at omega=j*pi/8, divided by 2). The independent checker constructs the following pairings on a 10^18 directed integer grid, without importing AX or pole_vectors.py.

For a real parameter a and y=x+s, primitives of exp(ax) cos(omega y) and exp(ax) sin(omega y) are respectively

    exp(ax)(a cos(omega y)+omega sin(omega y))/(a²+omega²),
    exp(ax)(a sin(omega y)-omega cos(omega y))/(a²+omega²).

For g, combine the primitives at a=+1/2 and a=-1/2 by their half-sum (even cosine) or half-difference (odd sine). For the constant use sin(omega y)/omega. By reflection parity, the full unshifted integral with the factor 1/2 equals the resulting primitive at x=2: the primitive is odd in x for the unshifted even integrand. For the arithmetic translation sum, the two shift pairings coincide by reflection; their factor two cancels the mode normalization 1/2. Integrate the +s shift over x in [-2,2-s], y=x+s, then multiply by the original kappa_n. Thus the carrier pairing is lambda/4 times the unshifted pairing minus one quarter of the sum of these 24 primitive differences weighted by kappa_n. Deficit and surplus pairings use the square roots of the exact normalized weights from R5.6k, not fresh floating weights.

Independent enclosures use rational atanh log series (45 terms with geometric tail), unrounded Machin pi bounds, rational Taylor seeds (24 cosine/sine terms and remainder), radix-8192 phase recurrence at 10^18 scale, and exp series through degree 40 with geometric remainder for |x|<=2. For the complex recurrence each seed has Euclidean error <2/D, floor rounding adds <2/D, and e_k<=8k/D for k<=8192 follows by induction. The product of the low/high phases has error <=16R/D+(8R/D)^2+2/D <131075/D. A componentwise radius of 131075 grid ticks encloses each computed phase. Endpoint sign changes use exact octant values and directed sqrt(1/2). Products, divisions, and squared-error sums use arbitrary precision integers, not fixed-width arithmetic.

For a retained vector v on scale S=2^26 with claimed error e, and independently computed coordinate brackets [lo_i,hi_i]/D, define d_i=max(|S lo_i-D v_i|,|S hi_i-D v_i|). The sufficient test is sum d_i² <= (S D e)², checked exactly. This verifies the entire vector enclosure rather than demanding that every archived rounded midpoint equal a new midpoint.

The scalar norm is 2+sinh(2) even or sinh(2)-2 odd. The even constant deficit b0 comes directly from the regenerated AW low floor; T0=sqrt(b0/8)*1 has squared norm b0/2 and <g,T0>=4 sqrt(b0/8) sinh(1). Independently generated scalar intervals must fit the archived gnorm, a0 and s0 intervals. The retained guarded pole correction is then checked against the exact coefficient floor, squared norm of its stored pg vector, the BJ projection-error formula and the constant diagonal/last pole entry. This latter test reconciles the actual stored pg and eg; it does not independently regenerate the dense V/Y/Z action or prove the residual eg from first principles. R5.6j addresses the inherited variational model; R5.6g/h retain guarded witness acceptance.

A successful native test will close the literal pole/constant vector-enclosure attachment under the stipulated physical model. Original source normalization, remaining dynamic/metric lineage, trial-action norm attachment, later exceptional-sector reduction and Lean remain open. No new spectral solve, dense Gram replay or unconditional promotion.
