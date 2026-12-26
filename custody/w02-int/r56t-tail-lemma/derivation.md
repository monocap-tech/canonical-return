# R5.6t — Structured tail lemma against the actual action past the cutoff

Parents R5.6q-R5.6s: BN energy and the BQ rectangular action rows equal the Weil line form (R5.6s on rows to m=4511).

R4.45a/b replay the finite head and the structured tail budgets exactly, but on the inherited BO/BQ tail lemma: for a normalized Neumann row m past the head cutoff, with x=w_m >= 2W, W=4096, and corrected lifts whose four moment rows M0,H0,M1,H1 vanish,

    ||row_m(L W_hat)|| <= sum_{l=2}^{15} (36 m_l W^{2l}/x^{2l+1} + 2 h_l W^{2l+1}/x^{2l+2}) + 74 W^{32} A/x^{33},

with m_l, h_l the norms of the signed moment rows applied to the corrector coefficients and A the full coefficient l1 bound (bq_tail.py). R4.45 records it as "inherited signed source and tail lemma, not independent analytic identity verification".

Test: with the pinned bq_action.py row evaluator (BU archive even, BQ odd; authenticated through custody/ce/evidence/archive-sha256.tsv), evaluate the actual action rows at m past the cutoff and at much larger m, apply the archived corrector coefficients exactly at 120 digits, and compare each row's Euclidean norm with the lemma bound, whose moment rows and A are recomputed here at 120 digits from bq_tail.py's definitions (mpmath digamma, logarithms, sines, exponentials). Also confirm that the four constraint rows vanish for these coefficients, and record the raw (uncancelled) entry scale to show the bound depends on the cancellation. Accept if every tested row satisfies the bound.

Scope: high-precision falsification test at sampled rows, not every row, not a directed enclosure and not a proof of the lemma or of the squared-tail integration N B_N^2/18. Terminal transport (R4.46c), the 240-to-202 reduction and Lean remain open. No promotion; standing conditional index <=202.
