# Worker packet: CR-INT R5.7 Lean index bound (plan steps 5 and 6)

Format: monocap-tech/provenance (private) protocols/PROVIDER_NEUTRAL_CONTINUATION_v0_1.md, plus status and unchecked fields. Agent record only; changes no native ledger, gate or claim level. Not an admission.

```yaml
packet_id: CR-INT-R57-LEAN-INDEX-20261227-1
status: SUBMITTED
submitted_utc: 2026-12-27T23:15:00Z
claimed_utc: 2026-12-27T22:06:00Z
role: worker (owner-directed session; owner message Dec 27 22:05 UTC "Start CR-INT's Lean work"; 22:11 UTC "Install and build" for a local Lean/Mathlib build)
repository: monocap-tech/canonical-return
branch: research/cr-int-w02-r56b-executed-source-range
branch_head_at_claim: 7cdc07f154e6a48683786cc9c9ca3649609412e5
plan: project file weil/cr-int/enclosure-lean-plan-2026-12-27.md, steps 5 (abstract theorem) and 6 (terminal certificate)
standing: CONDITIONAL, promotion WITHHELD, standing conditional index <=202 (unchanged)
location: >
  Own Lean package lean/cr-int on this branch (plan default; can be moved), Lean v4.34.0 and Mathlib v4.34.0
  (mathlib 5ed2965256430c3649e86755f9576b54eca72435 in lake-manifest.json), independent of weil-lab.
contents:
  abstract: >
    lean/cr-int/CrInt/IndexBound.lean: negativeRank_add_finrank_le (R4.32 sec. 3 codimension: F injective on
    ran W, q(Wz+h) >= l(z) >= 0 for h in ker F => witness rank k <= d - n; pure linear algebra, V arbitrary);
    coercive_of_comparison (R4.32 sec. 2: lower comparison + BK comparator, beta <= 1-2mu => q >= mu Dfull on C).
  assembly: >
    lean/cr-int/CrInt/Main.lean: ParityInputs (q, F, W, lift_rank, terminal_transport) and ParitySplit (reflection
    parity) structures carry the analytic inputs as named hypotheses; crInt_negativeIndex_le_202 gives
    (121-5)+(119-33)=202. No axioms beyond propext, Classical.choice, Quot.sound; no sorry; no native_decide.
  terminal: >
    custody/w02-int/r57a-lean-terminal/export_terminal_lean.py writes lean/cr-int/CrInt/Terminal/{Even,Odd}Data.lean
    from the files the R4.46c gate authenticated: even r429-even-refined-terminal/comparison.npz @8ee191f8
    sha256 423355f746f44458d583be923364a49087b4d0423909763bedb91c2c7e589847; odd r33b-continuous/comparison.npz
    @6de0f57e sha256 4d79dc18fb05b0075318687844a3c67c34366bb5930d50278b37119b6e6ed23d. Each Cert holds exact L,
    A = floor(L S) - n I, S = 1e14, lS = lower*S (even 37071953980, odd 525601678) and an exact LDL^T of A - lS I.
    cert_check (decide +kernel) re-checks floor relation, LDL^T identity, unit-triangular R and 5 + 33 = 38
    positive pivots; CrInt/Cert/Sound.lean proves a passing cert gives z^T L z >= lower |z|^2. Export is
    deterministic (rerun byte-identical).
local_build: >
  2026-12-27 on the session's cloud machine: Lean v4.34.0 (GitHub release zip), Mathlib built from source for
  the imported modules (cache host not reachable from the session). lake build CrInt: success, 1712 jobs.
  Kernel check times: even 0.4 s, odd 24 s (odd data file elaborates in about 70 s). PrintAxioms: propext,
  Classical.choice, Quot.sound for all four headline theorems.
ci: >
  .github/workflows/cr-int-w02-r57-lean.yml (push on its own path, or manual dispatch). One job: Mathlib cache,
  re-export + git diff of the terminal data, lake build CrInt, axiom print, sorry/axiom grep. Launched on owner
  yes (Dec 27 23:07 UTC "Launch CI").
run:
  run: https://github.com/monocap-tech/canonical-return/actions/runs/52185819542
  attempt: 1
  head_sha: 25bfe77c
  jobs: 161373749023 build success (about 5 min)
  result: >
    All steps PASS. Re-exported terminal data byte-identical to the committed files; lake build CrInt success
    (1712 jobs); crInt_negativeIndex_le_202, Leven_posDef, Lodd_posDef, coercive_of_comparison depend only on
    propext, Classical.choice, Quot.sound; no sorry, axiom or native_decide.
unchecked:
  - The named hypotheses themselves (signed Weil identity on the pole-null core, AP/AQ/AW/AY lower comparison,
    BK beta, BO/BQ lift construction, continuous inverse and FFT/shift transport enclosures, reflection parity).
  - That the Lean ParityInputs fields match the archived objects beyond their R4.32 description.
  - The Python CRT products that produced L (computational boundary, as before).
next: Auditor pass (plan step 7). The named analytic hypotheses stay open; standing unchanged.
```
