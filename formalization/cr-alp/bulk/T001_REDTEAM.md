# T001: conditional assembly theorem — self-check (2026-11-29 PT)

Written by the session that wrote the Lean. Not an independent review.

## What is proved
`CRALP.Assembly.fixed_collar_conditional : Unproven -> exists eps > 0, forall f in Dom,
eps * (normSq f + elog f) <= Wlit f`.

Part 1 (no analytic content): from four inequalities per sector the programs' loss
expression follows, and plugs into `CRALP.coshTerminal` / `sinhTerminal` at the
recorded AQ2 ceilings; then coercivity of the sector and of the whole domain. It uses
no completeness, no Riesz representer and no operator inverse.

## What it does NOT do
- It is conditional. It does not meet gate item 5 and admits nothing.
- Real-valued functions only. The complex log domain is not covered.
- Hypotheses are the per-sector operator inequalities, one level above entry
  identities and interval enclosures. Response `M`, comparator `C`, lower matrix `Hm`
  and pole trial `f0, qhat` are unspecified witnesses. The six matrix tests and the
  046 formulas do not appear.
- `Wlit` is written to match weil-lab `literatureRHS` on a real diagonal correlation,
  by reading the source. No Lean proof of that match.
- Satisfiability is shown only for the abstract sector hypotheses (3-dimensional toy),
  not for `Unproven`.

## Fit points found
1. The records state `W >= Elog - 16 ||f||^2` on the pole-null domain (123AU) and use
   it for the full domain (123AV). The full-domain version also needs the odd pole term,
   bounded by 2 (sinh a - a) ||f||^2, about 0.48 ||f||^2; this fits inside 16.
   Hand estimate, not proved here.
2. The recorded ceilings for rho, U/E and bnew/E match `Receiver.lean` exactly, with
   beta = frob^2 * bf and bnew = beta / (1 - rho).

## Hypotheses by kind
Expected routine: `D, mem_D, B, Bsymm, B_diag, parity` (decomposition), `m, m_eq, V, V_eq,
T, T_eq, Vker, Mmem, split, frame`.
Substantive: `garding, Cfloor, comparator, Hfloor, corrected, cross, high_residual,
low_residual, value_pos, U_le, beta_le, moment_f0, qhat_mem`.
