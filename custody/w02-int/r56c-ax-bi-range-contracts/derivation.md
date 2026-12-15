# CR-INT R5.6c — AX/BI non-dot range contracts, first bounded derivation

Status: DERIVED_CONDITIONAL_RANGE_CONTRACTS_WITH_OPEN_ATTACHMENT
Parent: c799bd297232d691418928dc1e892fc5a62b1ec7 (R5.6b native run 49498991572, PASS_EXECUTED_SOURCE_AND_AZ_RANGE_AUDIT).
Standing conditional negative index <=202, unchanged.

Gate 0: Direct derivation on authenticated/located AX and BI source operations. Target: isolate and bound non-dot fixed-width intermediates without a Gram replay. Terminal classes: derived range contract with named premises, localized missing data/lineage, or counterexample. No promotion to whole-runtime or mathematical acceptance. Stop at the first unowned data-dependent edge.

## Sources and premises

AX ax_arithmetic.py blob 1fe4d33b9cb4664ea9908363727170dd6bbd323c (static inventory; actual transitive runtime attachment still open); AQ aq_scan.py and AM am_prime.py source prefixes read. Actual adapted r435_cross.py even receipt a1c316f3a57487cb5ebbc9c583cf4b1a0667beab read. BI schur/prebuild/finish both parity sources read at parent; source identities match R5.6b receipt. Checked product blob c2bd5ad1d7dc992de7bc7b7aa4d8964345c20619 and adapted ar_signed.py even read. BB metric builder blob b58835f18539837edc2e4928b5f309da63e5360b read; scale attachment to exact input remains open.

Use G=10^9, S=2^26, SA=2^25, U=2^21, T=2^63. Assume the AX phase approximation contract |c|,|s| <= G+4 (P), 24 prime powers, 0 <= directed arithmetic weights <= G, 0 <= overlap length endpoints <= 4G, positive same-parity mode IDs < 56,000,000, and literal weight bounds of R5.6b. These phase/weight facts must attach to the actual transitive helper lineage; this record is not independent verification of that analytic contract. AX local assertions are retained, not replaced.

## AX derived ranges

Absolute nd/ns <= 4P, expanded endpoints <= 4P+8; their product with ku=636619773 <= 2546479107278874552 < T. The diagonal product <= (P+4)*4G = 4000000032000000000 < T. Dividing (including directed ceil) gives t=ceil((4P+8)*ku/G), d=ceil(ceil((P+4)*4G/G)/4). A single weighted prime contribution is <= a=t+max(t,d), its predivision product <= aG=5092958216000000000 < T. The complete 24-term lo/hi accumulation has absolute bound 24a=122230997184. The overlap diagonal is nonzero only for equal indices; using denominator >=1 is deliberately conservative. Label sums/differences fit int64.

Unweighted slack bound before the lambda factor is 2ku+G/2; multiplication by 399 <=707522578854. Combining the resulting directed endpoints with the arithmetic sum and division by 4 yields absolute bound 34095362191 before weighting.

For scl, the asserted |a|,|b|<100G imply |qa|,|qb|<=100 and 0<=ra,rb<G. Every partial sum of the quotient/remainder expression is bounded by 10201G; remainder product <= (G-1)^2 < T. All root construction uses Python integers; with weights <50*10^8, roots are <8G. The last scale guard |l|*SA,|h|*SA<T implies grid endpoints and midpoint abs <= B=ceil((T-1)/G)=9223372037. Midpoint sum and error difference <=2B. Across all chunks in a parity, row-error totals <=2B*12811=236321238332014, including four G blocks and cross-checkpoint accumulation, conditional on the same endpoint contract on every chunk. Nonnegative error sums cannot overflow under this bound.

## BI derived ranges

For successful checked-dot/split calls, returned entries have |entry|<T (strict split reconstruction guard, direct checked-dot bound <2^53). The original sym guard is retained. After //U, absolute bound F=2^42. AX Fm/G matrices have absolute bound B above. Hence:
- bi_schur: 2*G safe; E = split(H,Y)//U - 2*G^T has abs <= F+2B = 4416493255178. Four-block rs total covered above.
- bi_prebuild: L starts at 2*Fm; both sequential corrections are bounded by F each. Abs L and every intermediate <= 2B+2F = 8814539766282. Q is difference of two symmetrized divided products; each sym input <= F, sum <=2F; abs Q <= 2F = 8796093022208.
- bi_finish: conditional on the authenticated BB input scale den=G and original pre-multiplication guard applied to true int64 inputs (exclude INT64_MIN before abs), converted endpoints <= B; midpoint sum and interval error <=2B; row error sum <=2B*960=17708874311040. 8*Q < T; abs D <= B+ceil(8*(2F)/35)=2019758919971. All listed bounds are far below T. Fraction/root operations with explicit int casts use unbounded integers.

The native even and odd receipt dimensions used here are (n,m,r)=(12619,5080,960) and (12811,5143,960). Arithmetic bound calculations were checked with arbitrary-precision BigInt; no dense matrix execution.

## Open, not admitted

1. Exact transitive AX/AQ/AM helper and phase cache attachment (including odd adapted cross and executed prefix identities); verify phase/weight analytic premises independently. Metric builder's actual BB input scale and endpoint ownership must be tied to R54d lineage. Exclude INT64_MIN before any abs-based guard where not already proved.
2. Inspect proposal float-to-int casts for finite/in-range preconditions and runtime/model assumptions. In BI Y is proposal-only; range after conversion is not itself proof of valid conversion. Check every downstream non-dot site of adapted r435_frozen_basis.py and pole_update.py (ridge, sym, gain, M update, residual products/subtractions, int32 storage), and remaining AZ and helper reachability as applicable. Source values/data-dependent range owners must not be inferred from post-overflow assertions.
3. Independent mathematical/runtime verification and Lean remain open.

Next: attach exact helper/BB input lineage and bound frozen-basis/pole residual operations using archived scalar bounds or a bounded instrumented audit. No spectral solve or dense Gram replay authorized by this record.
