# RETURN109-H pre-submission review (self, not independent)

Candidate (6): receiver_comp, literal_kernel_zero, literal_injective, bounded_below_of_compact_factor, closed_range_of_bounded_below, actual_closed_range.

Statement checks.
- literal_injective is injectivity of the full coordinate map (all normalized pairs). It uses the factorisation at a larger aperture a+1 and the translation bank result MellinKernelCore.actual_fullKernel_zero_of_factor. It says nothing about the kernel of the signed Gram operator: a nonzero g with vanishing signed form is not excluded.
- bounded_below gives a constant by compactness; no explicit value.
- No positivity, no neutral exclusion, no claim about the global Weil criterion or RH.

Dependencies: 109-G (pending its own admission in the same run) and, through it, stage F (formal admission pending). Suppliers KernelCompleteness (5) and MellinKernelCore (11) are replayed from the RECON pin d3067677; they are not new results.

Not compiled locally.
