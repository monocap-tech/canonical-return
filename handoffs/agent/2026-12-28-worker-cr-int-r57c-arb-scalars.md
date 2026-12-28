# Worker packet: CR-INT R5.7c Arb re-dos of the scalar inputs (plan step 3)

Format: monocap-tech/provenance (private) protocols/PROVIDER_NEUTRAL_CONTINUATION_v0_1.md, plus status and unchecked fields. Agent record only; changes no native ledger, gate or claim level. Not an admission.

```yaml
packet_id: CR-INT-R57C-ARB-SCALARS-20261228-1
status: SUBMITTED
submitted_utc: 2026-12-28T21:10:00Z
claimed_utc: 2026-12-28T20:04:00Z
role: worker (owner-directed session; owner message Dec 28 20:03 UTC "Redo the constants"; local runs only, no CI)
repository: monocap-tech/canonical-return
branch: research/cr-int-w02-r56b-executed-source-range
branch_head_at_claim: 7a7d4fc
plan: project file weil/cr-int/enclosure-lean-plan-2026-12-27.md, step 3
standing: CONDITIONAL, promotion WITHHELD, standing conditional index <=202 (unchanged)
summary: custody/w02-int/r57c-arb-scalars/README.md
results:
  bn_energy: PASS, every BN signed-energy entry (10,011 even, 9,730 odd) as an Arb ball (640 bits) inside its archived 1e-110 interval
  symbol_census: PASS, AW/AQ/AS literal arrays below the true d_j and every unlisted label 1024 <= j < 5.6e7 has d_j > 1/2 (min margin 0.0158); beyond by monotonicity (d_j >= 0.527)
  receiver_symbols: PASS, receiver dictionary weights, surplus weights and dictionary completeness, both parities
  tail_constants: PASS, all 34 R4.45 tail records, Arb m_l, h_l, A and tau_N at or below the archived values
  controls: BN log 2pi / no image and symbol +(2/5)a_j controls all FAIL as required
where: local, python-flint 0.9.0, 2026-12-28; no CI, no workflow added
statement_obtained: >
  The scalar inputs that R5.6p, R5.6r, R5.6t and R5.6w checked in floating point now hold under rigorous ball
  arithmetic: BN energy intervals contain the true closed-form values, the source and receiver symbol arrays satisfy
  their inequalities against the true d_j on every label, and the archived tail constants dominate their true values.
grh: INDEPENDENT
unchecked:
  - The explicit-formula identification (R5.6p secs. 1-2) and the tail lemma's own expansion and integration constants.
  - R5.6w part B (receiver coefficient assembly) and the named analytic hypotheses of R5.7a.
  - python-flint/Arb and Python integers are trusted. Independent audit pending.
next: Auditor pass on R5.7a, R5.7b and R5.7c (plan step 7).
```
