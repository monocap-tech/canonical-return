# CR-ALP: brief for an independent reviewer, second version (2026-11-30 PT)

For a reviewer who has not worked on CR-ALP. Written by the session that holds CR-ALP, which is
therefore not independent. Treat every "PASS", "proved" and number here as a claim to test.

## The claim

Let a = 11/10. There is eps > 0 with eps (normSq f + elog f) <= Wlit f for every real f in `Dom`:
square-integrable, supported in [-a, a], with finite logarithmic Fourier energy. Complex f follows
through a separate bridge. Nothing is claimed about other radii, global Weil positivity or RH.

**Status: not proved.** Lean has the theorem *conditional* on two finite certificates
(`Checks evenFrame ...`, `Checks oddFrame ...`). Neither has been constructed in Lean.

## Access

    git clone https://github.com/monocap-tech/canonical-return
    git checkout research/cr-alp-122-fixed-collar-transfer-staged

Lean sources are in `formalization/cr-alp/`. Lean v4.34.0, mathlib
5ed2965256430c3649e86755f9576b54eca72435, built against github.com/monocap-tech/weil-lab at
5a9e4d5752d7a16b60380d68a5901e7b3c01f719 (see `.github/workflows/cr-alp-tail-wire.yml`).

The final theorem is `CRALP.Checks.fixed_collar_from_checks` in `Checks.lean`. Recorded compile:
Actions run 46350052150, custody `custody/cr-alp-tail-wire/T032-run-46350052150-attempt-1/`; its 25
source files are identical to the branch at the time of writing.

## What changed since the first brief

The older record programs (046, 123*) are no longer premises of the argument. Their output is used
only as a *choice* of the numbers inside the two certificates, which Lean then has to check. The
entry formulas, tail bounds and receiver inequalities that the first brief asked to be checked by
hand are now Lean theorems.

## Questions, in the order a flaw would matter most

1. **Does the statement say what is intended?** Read `Assembly.lean`, section "Part 2": `a`, `FT`,
   `corr`, `gammaBracket`, `Wlit`, `normSq`, `elog`, `Dom`. Is `Wlit` the Weil explicit-formula
   quadratic form for this support, with the right signs and normalisation? Lean's sums and
   integrals return 0 when not summable or integrable: does each term of `Wlit`, `normSq` and
   `elog` have its intended value on all of `Dom`? Is `Dom` the intended form domain? Lean checks
   proofs, not this.
2. **Complex functions and parity.** Check the statements in `ReturnBridge.lean` (summary in
   `research/CR-ALP_RETURN_COVERAGE.md`) and `Attachment.lean`: do they give the full complex
   domain from the real statement?
3. **Is the compile real?** Build the chain yourself. Check that the printed axioms of the final
   theorem are only propext, Classical.choice, Quot.sound, and that no source uses `sorry`,
   `admit`, `axiom` or `native_decide`.
4. **The hypotheses.** Read the structure `Checks` and the definitions it uses. Is any field
   stronger than it looks, circular, or impossible? Would a false conclusion be consistent with
   them (that is, check that the theorem is not vacuous in a misleading way)?
5. **Are they satisfiable?** `research/CR-ALP_LAUNCH_CHECKS_1_2.md` reports that all eleven fields
   pass on the recorded data in a Python dry run. Reproduce it, or better, evaluate some of the
   quantities with your own code from the Lean definitions. The even cross ratio has the smallest
   margin (.4914 against .51). As a sanity test of question 1, compute `Wlit` directly from its
   definition on a few functions and compare with the entry formulas `bE`.
6. **The computation to come.** Proved so far, as separate pieces: the per-frequency ranges
   (`freq/FreqAllSound.lean`, `all_sound`), off-diagonal pairs (`pilot/PilotSound.lean`), the
   pole-pole entries (`freq/FreqPPSound.lean`), far-tail constants (`freq/FreqFarSound.lean`), and
   the row contraction (`block/BlockSound.lean`, `contract_sound`). Check that their statements are
   about the same objects as `Checks`. **Not written:** the remaining assembly, the certificates,
   and the construction of the two `Checks` terms.
7. **Trust in the chunked build.** The planned run compiles chunks in separate jobs; the joining
   job imports their compiled output and does not recheck it (`research/CR-ALP_CHUNKED_TEST.md`).
   Say what independent recheck the final claim should have.

## What to report

For each question: holds / flaw / could not check, with file and line, and what was read or rerun.
Say plainly what was not covered. Do not edit this branch; return findings to the owner.

## Correction and addition (2026-11-30 PT, after review II)

- Complex f: no single compiled theorem yet states the complex inequality from the two `Checks`;
  the bridge step exists but is not composed with the final theorem.
- Data and dry run can be rebuilt from the repository alone:
  `bash research/CR-ALP_checks_dryrun_reproduce.sh WORKDIR`.
- The recorded compile restored a cache of weil-lab build outputs. For question 3, build without it.
- Review II and the holder's disposition: `custody/cr-alp-independent-review-II/`.
