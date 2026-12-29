# R5.7d — Auditor pass on CR-INT R5.7a, R5.7b and R5.7c (plan step 7)

Auditor record. Not a repair, not an admission, no promotion. Standing stays conditional index <=202.
Plan: project file weil/cr-int/enclosure-lean-plan-2026-12-27.md, step 7. Packet: handoffs/agent/2026-12-29-auditor-cr-int-r57.md.
All runs local on the auditor's cloud machine, 2026-12-29 (Python 3.13.18, numpy 2.5.3, mpmath 1.4.1, python-flint 0.9.0). No CI.

## What was tried, and what came out

| Target | Refutation attempt | Result |
|---|---|---|
| R5.7a Lean | Re-read run 52185819542 (attempt 1, job 161373749023, every step success) and its log; `git diff 25bfe77c..dfa05ea -- lean/` is empty; grep for sorry/admit/axiom/native_decide/implemented_by/extern/unsafe finds none; read every theorem statement | Axioms propext, Classical.choice, Quot.sound only (log lines 411-414). Codimension theorem and parity sum are correct as stated; d = 121/119, n = 5/33 match the R4.32 analytic contract and the R4.47 closure. |
| R5.7a terminal data | `scripts/term_check.py`: authenticate both comparison.npz files, parse L from the Lean data files, exact Fraction elimination of L - lower*I | Both npz sha256 match the Lean headers; L symmetric; Lean L equals npz L entry for entry; L - lower*I positive definite (even min pivot 3.7e-4, odd 5.3e-6). |
| R5.7b closed form | `scripts/xspace_lib.py`: q0 from its definition in x-space (Gauss integral psi(s) = int (e^-u/u - e^-su/(1-e^-u)) du, convolution k_fg), sharing no formula with derivation.md or bq_action.py; compared with derivation.md reimplemented in mpmath (`closed_vs_def_lib.py`) | 9 small pairs at 45 digits: agree to <= 9.4e-45. 224 same-parity pairs up to m = 65535, diagonals included (float quadrature): agree to <= 2.3e-11. Opposite-parity pairs vanish (<= 1.7e-15). Pole-null ratio r_i checked numerically. |
| R5.7b frozen rows | `scripts/hp_and_rows.py`: derivation.md closed form at 80 digits times the exact coefficient matrix vs frozen rows (inputs by the worker's hash-pinned assembly only, `make_loader.py`) | 12 even rows (m 0 to 16384, incl. 254/256/258, lift end 5160/5162, last row) and 14 odd rows (m 1 to 65535): max deviation <= 1.0e-12, the frozen output grid. |
| R5.7b sweep | Rerun of audits/w02_r57b_arb_rows.py, both parities | PASS, same figures as the packet (max dev 1.0e-12; worst block ratio 0.0016 even, 0.0008 odd). Control no_image FAILS. |
| R5.7c BN energy | Rerun; plus 8 entries q0(v_i, v_j) from the x-space definition at 50 digits (`bn_hp.py`) | Rerun PASS 10,011 / 9,730. Definition values within 2.7e-49 of the archived interval centres. Control log2pi FAILS. |
| R5.7c symbol census | Rerun (Arb); plus an independent float64 census of all 55,998,976 labels with an asymptotic digamma validated against mpmath (`census_float.py`) | Rerun PASS. Float census: no unlisted label with d_j <= 1/2; unlisted minimum d_j - 1/2 = 0.0158 at j = 70,795; beyond-N bound 0.527. Same as the packet. Monotonicity step checked by hand (each series term of Re psi(1/4+iy) increases in y; |a_j| <= 2 sum kappa_n). |
| R5.7c receiver symbols, tail constants | Rerun | PASS both parities, figures as the packet. |

Paper checks of derivation.md: prime-part integrals (off-diagonal and diagonal), the pole-null ratio, the image-series
truncation bound (summand <= 2E_k/a_k^2 <= 4E_k, tail 4e^{-2(4K+5)}/(1-e^{-8})), and the decoupling of parities.
No error found.

## Observations (not defects)

- The Lean main theorem uses the terminal matrices only through quadForm L >= 0; the 38 strict pivots are more than it needs.
- The frozen action is stored on a 1e-12 grid; every deviation found sits at that grid, inside the block budgets.

## Not covered by this audit

- Rows beyond the cutoff: the tail lemma R5.6t itself (expansion constants 36, 2, 74 and the N/18 integration). Only its inputs (R5.7c) were rechecked.
- The analytic hypotheses that the Lean structures name (signed Weil identity on the pole-null core, AP/AQ/AW/AY lower comparison, BK beta, BO/BQ lift construction, continuous inverse and FFT/shift transport, reflection parity), and whether the archived objects meet them.
- The explicit-formula identification of q0 (R5.6p secs. 1-2) beyond the definition used here, and R5.6w part B (receiver coefficient assembly).
- The Python CRT products that produced L. python-flint/Arb, mpmath, numpy and Python integers are trusted.
- Actions artifacts were not downloaded. This auditor is a separate Claude session, not an independent human review.

Scripts were written for the auditor's machine: they read the clone at /home/claude/canonical-return and write under
/tmp/aud (inputs from `make_loader.py`'s loader, run from the repository root). Adjust those paths to rerun elsewhere.
