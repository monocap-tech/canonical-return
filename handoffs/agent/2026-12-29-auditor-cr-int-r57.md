# Auditor packet: CR-INT R5.7a (Lean index bound), R5.7b (head rows), R5.7c (scalar constants) — plan step 7

Format: monocap-tech/provenance (private) protocols/PROVIDER_NEUTRAL_CONTINUATION_v0_1.md, plus verdict and unchecked fields. AUDIT-PASS is an audit label, not an admission. It changes no native ledger, gate or claim level.

```yaml
packet_id: CR-INT-R57-AUDIT-20261229-1
verdict: AUDIT-PASS (scoped to the three packets' own statements; see scope and unchecked)
observed_utc: 2026-12-29T16:20:47Z
role: auditor (owner-directed session; owner disposition Dec 29 15:42 UTC "CR-INT: Finish. Complete the outstanding audit."; local runs only, no CI)
repository: monocap-tech/canonical-return
branch: research/cr-int-w02-r56b-executed-source-range
branch_head_at_observation: dfa05eabb0ee908b4309901405cad9d605e4d53a
plan: project file weil/cr-int/enclosure-lean-plan-2026-12-27.md, step 7
standing: CONDITIONAL, promotion WITHHELD, standing conditional index <=202 (unchanged)
audited_packets:
  - handoffs/agent/2026-12-27-worker-cr-int-r57-lean.md (SUBMITTED; commits 5242f57, 25bfe77, a1429ac)
  - handoffs/agent/2026-12-28-worker-cr-int-r57b-arb-rows.md (SUBMITTED; commit 7a7d4fc)
  - handoffs/agent/2026-12-28-worker-cr-int-r57c-arb-scalars.md (SUBMITTED; commit dfa05ea)
records: custody/w02-int/r57d-audit/README.md (method and figures), scripts/, results/

r57a_lean:
  verdict: AUDIT-PASS
  run: https://github.com/monocap-tech/canonical-return/actions/runs/52185819542 (attempt 1, push, head 25bfe77c, success)
  job: 161373749023 build success; steps 1-8 success, none skipped
  axiom_report: crInt_negativeIndex_le_202, Leven_posDef, Lodd_posDef, coercive_of_comparison depend on propext, Classical.choice, Quot.sound (job log); no sorryAx
  checks: >
    lean/ unchanged between the run head and dfa05ea; no sorry, admit, axiom, native_decide, implemented_by, extern or unsafe;
    statements read: codimension bound k + finrank Z <= finrank D from F∘W injective and q(Wz+h) >= l(z) >= 0 on ker F (q(0) >= 0 is implied, so
    degenerate witnesses are excluded); parity sum (121-5)+(119-33) = 202 matches the R4.32 analytic contract and R4.47 closure;
    certificate checker uses decide +kernel; terminal npz sha256 423355f7.../4d79dc18... authenticated, Lean L equal to npz L,
    L - lower*I positive definite by an independent exact elimination.
  note: the main theorem uses L only through quadForm L >= 0.
r57b_rows:
  verdict: AUDIT-PASS
  checks: >
    q0 from its definition in x-space (Gauss integral for digamma, convolution k_fg), sharing no formula with derivation.md or
    bq_action.py: agrees with the derivation.md closed form to <= 9.4e-45 on 9 small pairs (45 digits) and <= 2.3e-11 on 224
    same-parity pairs up to m = 65535 including diagonals; opposite parity vanishes. Closed form at 80 digits times the exact
    coefficients reproduces 12 even and 14 odd frozen rows (first, digamma switch 254-258, lift ends, last) to <= 1.0e-12.
    Worker sweep rerun PASS both parities with the packet's figures; no_image control FAILS. Derivation re-read on paper
    (prime integrals, pole-null ratio, image truncation bound, parity decoupling): no error found.
r57c_scalars:
  verdict: AUDIT-PASS
  checks: >
    All four scripts rerun PASS with the packet's figures (BN energy 10,011/9,730; census 27,982,300/27,982,046 unlisted labels,
    min 0.5158 at odd j = 70,795, beyond-N 0.527; receiver both parities; 34 tail records). BN energy: 8 entries from the x-space
    definition at 50 digits within 2.7e-49 of the archived centres. Independent float64 census of all 55,998,976 labels: no
    unlisted label with d_j <= 1/2, same minimum. Monotonicity step beyond N checked by hand. BN log2pi control FAILS.
grh: INDEPENDENT (no use of GRH or its consequences found in the audited steps)
scope: >
  Accepted: (a) the Lean theorem crInt_negativeIndex_le_202 as stated, from its named hypotheses; (b) every frozen finite-head
  action entry (even 8,193 x 249, odd 32,768 x 503) equals the Weil line form q0(e_m/sqrt M_m, v_i) times the exact coefficients
  inside every block budget; (c) the BN energy intervals, symbol arrays, receiver weights and tail-lemma input constants hold
  against the true values.
unchecked:
  - rows beyond the cutoff: the tail lemma R5.6t itself (expansion constants 36, 2, 74 and the N/18 integration); only its inputs were rechecked
  - the analytic hypotheses the Lean structures name, and that the archived objects meet them (signed Weil identity on the pole-null core, AP/AQ/AW/AY lower comparison, BK beta, BO/BQ lift construction, continuous inverse and FFT/shift transport enclosures, reflection parity)
  - the explicit-formula identification of q0 (R5.6p secs. 1-2) beyond the definition used here; R5.6w part B (receiver coefficient assembly)
  - the Python CRT products that produced L; python-flint/Arb, mpmath, numpy and Python integers are trusted
  - Actions artifacts not downloaded; derivation.md not formalized; this auditor is a separate Claude session, not an independent human review
blockers: none for the audited statements
next_permitted_operation: >
  Owner: decide whether to promote or record the R5.7 results (no promotion here). The tail lemma's own constants and the named
  analytic hypotheses stay open; standing unchanged.
forbidden_inference: >
  This packet does not admit any CR-INT result, change a claim level, or establish CR->IV transfer, Weil positivity or RH.
```
