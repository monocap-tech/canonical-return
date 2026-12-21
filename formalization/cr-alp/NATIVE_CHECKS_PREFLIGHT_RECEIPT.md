# Native Checks closure — source packet preflight receipt

Status: PASS_SOURCE_PACKET_INDEX_PREFLIGHT_ONLY. Does not certify coordinate-transformed equality or instantiate Lean Checks.

Run: https://github.com/monocap-tech/canonical-return/actions/runs/50840108072
Head commit: aafa755c2623b68f4062a09fa6b1f5aac84a5bd5

The job ran `formalization/cr-alp/native_checks_preflight.py` on a GitHub-hosted runner using the repository-stored AP3/AQ2 result.json files, authenticating both Git blob SHA1 and SHA256 against pinned values. It checked the ordered mathematical sets of low-mode labels, corrected-tail bank labels, and prefix labels, verified full matrix and receipt dimensions, and compared exact rational E, U, rho and loss data across both packets.

Observed log lines:
- PASS source packet sector 1: low=43, bank=382, prefix=981, moment=4128, rho=251443/500000
- PASS source packet sector 2: low=42, bank=383, prefix=982, moment=4032, rho=108431/250000
- PASS_AP3_AQ2_SOURCE_INDEX_PREFLIGHT; NOT_LEAN_CHECKS_CLOSURE

The first job, run 50839913725, failed because a Python dictionary's key insertion order was incorrectly assumed to be numeric; the corrected preflight sorts numeric keys. The repair was exercised and passed in run 50840108072.

Still open: identify and prove the physical-coordinate transformation (permutation, LDL basis, bank response map, whitening) matching AP3/AQ2 to Lean's `Frame`, `Emat`, `Gp`, `resid`, `E0`; emit kernel-checked rational enclosures and instantiate both `Checks` values. There is no closed native Lean fixed-collar positivity theorem yet.
