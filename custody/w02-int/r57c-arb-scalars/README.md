# R5.7c — Arb re-dos of the CR-INT scalar inputs (plan step 3)

Parents: R5.6p (source arrays vs the Weil diagonal), R5.6r (BN energy at 140 digits), R5.6w (receiver symbol inputs),
R5.6t / R4.45 (structured tail constants), all floating checks; R5.7b (closed form and Arb check of every head row).
Plan: weil/cr-int/enclosure-lean-plan-2026-12-27.md step 3. All runs local (python-flint 0.9.0, Python 3.13), no CI.
Standing stays conditional index <=202. No promotion.

Every value below is an Arb ball. Inputs are authenticated with the same hashes as the parent scripts. Nothing reuses
bn_energy.py, bq_action.py, bq_tail.py or bo_tail.py code; their definitions are re-implemented.

| Part | Script | What is checked | Result |
|---|---|---|---|
| BN energy (R5.6r) | audits/w02_r57c_arb_bn_energy.py | every lower-triangle entry of BN's signed energy on the pole-null lifts, from the R5.7b closed form at 640 bits with 60 image terms (tail < 7e-213), lies inside its archived 10^-110 directed interval | PASS: 10,011 even, 9,730 odd; ball radius < 3e-184; every ball sits near the interval centre (margin fraction >= 0.498) |
| Symbol census (R5.6p sec. 3, R5.6w census) | audits/w02_r57c_arb_symbol_census.py | d_j = Re psi(1/4+i j pi/16) - log pi - (2/5) a_j - (3/5)(399/50) against the literal BD arrays: AW floor <= d_j (j < 1024); t(1-b_j) <= d_j on AQ labels; d_j > t and t/(1-alpha_j) <= d_j on AS labels; d_j > t on every unlisted label 1024 <= j < 5.6e7; beyond 5.6e7 by monotonicity of Re psi | PASS: 1,024 AW, 9,319 AQ, 25,311 AS, 55,964,346 unlisted labels; smallest unlisted d_j - t >= 0.0158 (odd j = 70,795); bound beyond 5.6e7 is d_j >= 0.527 |
| Receiver symbols (R5.6w part A) | audits/w02_r57c_arb_receiver_symbols.py | the terminal receiver's BK dictionary weights b_j >= 1 - 2 d_j; surplus labels d_j > t and alpha_j <= 1 - t/d_j; every label below 5.6e7 with d_j < t is in the dictionary (from the census plus a direct check of labels < 1024 and the AQ labels) | PASS: 5,081 / 5,143 dictionary labels (margin >= 0.0053), 1,890 / 1,882 surplus labels (alpha margin >= 0.00022), no label missing |
| Tail constants (R5.6t, R4.45) | audits/w02_r57c_arb_tail_constants.py | for all 34 R4.45 tail records (9 even, 25 odd; BO head order 40, corrector blocks order 16): Arb upper bounds of the moment-row norms m_l, h_l, the coefficient bound A and the squared tail tau at the cutoff are each at most the archived value | PASS: every record; Arb tau matches the archived tau to 1.6e-8 relative or closer and never exceeds it |

Negative controls, all failing as required: BN energy with log 2pi or without the image terms (0 of every entry
inside); symbol census and receiver weights with +(2/5)a_j in place of -(2/5)a_j (19,447 and 312/344 failures).

## Not covered

- The explicit-formula identification of q0 (R5.6p sections 1-2) is a classical derivation tested with zeros; it is
  not a constant and was not redone.
- The tail lemma itself (expansion constants 36, 2, 74 and the N/18 integration): only its inputs are re-checked.
- R5.6w part B (receiver coefficient assembly, float).
- The analytic hypotheses named in the Lean structure (R5.7a). Independent audit pending.
