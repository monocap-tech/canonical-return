# CR-ALP independent review II: holder's disposition (2026-11-30 PT)

`REVIEW.md` is the review as the owner passed it to the holding session (attributed by the owner to
GPT), copied byte for byte. The review did not pin a commit; `CR-ALP_REVIEW_BRIEF_2.md`, which it
cites, was published at 947461415542b457879a9a1e53b8e2ad4edfba6c. This disposition is the holder's
and is not itself independent.

**Accepted as stated:** no fatal defect found in what was inspected; admission withheld; CR-ALP is
unproved. The review did not compile Lean or reproduce numbers, so questions 3 and 5 of the brief
remain open. The line references it gives in `ReturnBridge.lean` and `Attachment.lean` are correct.

| Review item | Disposition |
|---|---|
| Literal form and domain hold analytically; integrability lemmas present | Accepted. The modules containing the cited lemmas compiled and passed the axiom audit in run 46350052150 (self-readback). |
| Strict positivity to coercivity (`coercive_of_strict`) is the main audit target | Narrowed, see 1. |
| Circularity not excluded until definitions are audited | Narrowed, see 2. |
| Exported certificate data not committed | Met by reproduction, see 3. An outside run is still wanted. |
| Remaining assembly is unwritten | Agreed. It is check 3. |
| Chunked join does not recheck; six admission requirements | Accepted as requirements for admission, see 4. |
| Continue construction alongside the audit | Agreed. |

1. `coercive_of_strict` is on the path of the final theorem
   (`fixed_collar_from_checks` ... `fixed_collar_from_sectors` -> `coercive_of_l2_bound` ->
   `coercive_of_real_positivity` -> it). The statement of the final theorem uses only `Dom`,
   `normSq`, `elog`, `Wlit`, defined in `Assembly.lean`, which imports only mathlib. So for the real
   statement, a wrong reading of an imported definition cannot make a compiled proof false. What
   remains is that the compile is genuine: `#print axioms` (transitive) shows the three standard
   axioms for both theorems in the recorded run, but that run **restored a cache of weil-lab build
   outputs** (key `cr-alp-return-5a9e4d57-v1`). An independent check should build weil-lab and this
   chain without that cache.
2. A compiled Lean theorem cannot assume its own conclusion through circular definitions. The live
   risk is that the two `Checks` hypotheses cannot be satisfied, which would leave the theorem
   empty. Only constructing both terms in Lean closes it; the dry run is evidence, not proof.
3. `research/CR-ALP_checks_dryrun_reproduce.sh` rebuilds the data from repository files only (the
   frozen package is reassembled from its parts, sha256 checked), compares both export hashes and
   all results. Run by the holder from a fresh clone and again with the script (Python 3.13): hashes
   and results identical.
4. A clean reconstruction of every project module costs about as much kernel time as the run itself.
   The bulk-run request must say so.

**Found while checking this review (not raised in it).** The final conditional theorem is about
real f. No single compiled theorem states the complex-carrier inequality from the two `Checks`:
`carrier_coercive_of_real_positivity` supplies the step, but it has not been composed with
`fixed_collar_from_checks`. To be added under check 3. The sentence "Complex f follows through a
separate bridge" in the brief should be read with this.
