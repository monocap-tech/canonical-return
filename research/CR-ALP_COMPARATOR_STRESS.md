# CR-ALP comparison inequality: numerical stress test (2026-11-29 PT)

Numerics only. Not a proof, not custody, finite sections only.

Claim tested: on pole-null combinations of tail sine modes (j >= 86), the true form is at least
the comparison form (Dcap + compressed prime translations), and that is at least 51/200.

Method: direct Fourier quadrature of the true form on sine modes, pole-null per parity.
Gram-matrix error at most 7e-7.

| Window of modes | min eig (Gamma - Dcap) | note |
|---|---|---|
| 86..285 and 86..485 | 0.0487 to 0.0602 | |
| 2040..2139 | 1.696 | above the cap |

Also: min eig(Gamma + P - 51/200) >= 0.949 in the tested windows; finite-section norm of P at
most 2.184. Without the pole constraint min eig(Gamma - Dcap) goes negative (down to -0.0136),
so the test can detect a failure. The inequality survived.

The full prime-operator norm, by power iteration, is about 2.31. The bound 21/8 = 2.625 is now
proved in Lean (formalization/cr-alp/PrimeNorm.lean).

## Not proved in Lean (Gamma half)

1. DONE 2026-11-29 (formalization/cr-alp/GammaSine.lean, run 46291059800): the resolvent
   sine identity for the Gamma term on finite sine combinations, with its boundary form.
2. DONE 2026-11-29 (formalization/cr-alp/BoundaryBound.lean, run 46292450306): the
   pole-centred weighted Cauchy-Schwarz bound for that boundary form. Numerics (not proof),
   modes 86..4085 per parity: on pole-null vectors the boundary form is at most 0.30 times the
   penalty; without the pole condition it reaches 6.1 times the penalty, so the condition is
   needed.
3. DONE 2026-11-29 (formalization/cr-alp/Comparator.lean, run 46300814769; finite
   combinations only): the symbol lower bounds that give the Dcap bands (digamma real part), including the large-r
   estimate.
4. DONE 2026-11-29 (TailCore.lean, run 46302067579; TailWire.lean, run 46303017385):
   passage from finite combinations to the whole tail in the log domain.
