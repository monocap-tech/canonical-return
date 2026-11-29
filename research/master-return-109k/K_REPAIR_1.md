# RETURN 109-K repair 1

Run 46231244679 (job 141247301996, activation f6d017d) failed with errors at the two uses of inner_re_symm (lines 335 and 395): the library statement is phrased with the generic real part and did not elaborate against Complex.re with its arguments left implicit. Repair: add the local lemma re_inner_swap (proved from inner_conj_symm and conj_re) and use it at both places. No existing statement or definition changed; the module now has 17 theorems. Source blob d3d947e31c24742f41b3f04f96867b4f7c9717fb -> f0fbee033dc6139e670498953f6391610e760c75.
