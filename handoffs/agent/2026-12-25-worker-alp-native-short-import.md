# Worker packet: CR-ALP native checks, Short.Frame import gate

- item: CR-ALP native checks closure (owner asked for this lane on 2026-12-25 17:51 UTC, in parallel with IV106)
- branch: formalization/cr-alp-native-checks-closure
- status: OPEN (next step below)
- finished_utc: 2026-12-27T13:42:43Z (eleventh step; earlier steps 2026-12-25 18:38:22Z, 19:27:27Z, 20:58:40Z, 22:00:08Z, 2026-12-26 04:30:51Z, 13:40:58Z, 20:45:00Z, 2026-12-26 21:19:24Z, 2026-12-26 23:41:40Z, 2026-12-27 01:20:42Z)
- claimed_utc: 2026-12-25T17:56:58Z
- base head: e5ac62ed3552094fd21ee73ab9d0bf6a9cbd7c42 (2026-12-22 18:29 PST)

## Gate being closed

`formalization/cr-alp/NATIVE_COORDINATE_BRIDGE_KERNEL_BLOCKER_20261222.md`, stop item 1:
resolve the genuine `Short.lean` import closure (TailWire, TailCore, Attachment,
ReturnBridge, pinned WeilDefect modules) against an exact weil-lab commit, then
re-run the kernel with named axiom reports.

## Pinned checkout used

The recipe already proven by `.github/workflows/cr-alp-tail-wire.yml` T032,
run 46350052150 (success, source d9d9af433e2f04016682cc874b13d0ba44f8fa58,
receipt custody/cr-alp-tail-wire/T032-run-46350052150-attempt-1 status
NATIVE_TAIL_WIRE_PASS, Short PASS with 8 named axiom audits):
weil-lab 5a9e4d5752d7a16b60380d68a5901e7b3c01f719, RETURN closure assembled at
f2e8ec89ae4bf8687a652b299b730d6d1baa43f7, Lean v4.34.0, mathlib
5ed2965256430c3649e86755f9576b54eca72435.
All 25 closure sources on this branch have the same sha256 as in that receipt
(checked locally 2026-12-25 17:56 UTC).

## Step

New source-scoped workflow `cr-alp-native-short-import-kernel.yml` and driver
`native_short_import_ci.py`: recompile the 25-module closure in the T032 order,
then NativePivotCoordinate, NativeCoordinateBridge, NativePhysicalPivot, with the
named axiom audit (allowed: propext, Classical.choice, Quot.sound).
No weil-lab change; no placeholder modules.

## Result

Kernel run 51829122872 at source e809b8f: NATIVE_SHORT_IMPORT_PASS. 25-module
Short/Checks closure plus NativePivotCoordinate, NativeCoordinateBridge,
NativePhysicalPivot compiled; job log and named axiom report read; each named
declaration uses only [propext, Classical.choice, Quot.sound]; no sorryAx.
Checked in Lean (run 51829122872). Receipt:
formalization/cr-alp/NATIVE_SHORT_IMPORT_KERNEL_RECEIPT_20261225.md.

Exact statements obtained (all conditional, INDEPENDENT of GRH):
- NativePhysicalPivot.aq2Physical_moment_null: for every Short.Frame F, x : Fin F.n -> R,
  pivot with c F (F.idx pivot) /= 0, m F (aq2Physical F x pivot) = 0.
- NativeCoordinateBridge.producerColumn_eq_physical: for linear row functionals with
  row i (projEl F p) = raw i p for all i p, row i (physicalColumn F perm LDL j)
  = sum_k raw i (perm k) * LDL k j. The attachment hypothesis is NOT supplied.

Failed runs on the way: 51825452473 (RETURN109-L staging left out), 51827225986
(paritySub not opened). Repairs: open CRALP.Assembly in the two native modules;
old single-module bridge workflow set to manual-only.

Unchecked: artifact bytes (download host blocked); CR-ALP-049 row semantics.

next_permitted_operation: identify the CR-ALP-049 physical row functionals and
prove raw_entry_attachment, or an entrywise one-sided enclosure, against
Short.projEl (blocker stop item 3). Checks/PSD stay HALTED.

## Step 2 (owner asked 2026-12-25 18:39 UTC: "Start row matching")

Kernel runs 51831662895 (pinned Short closure, 30 modules PASS) and 51831663014
(Mathlib only), source b509f14. Checked in Lean; job logs and named axiom
reports read; standard axioms only; no sorryAx. Receipt:
formalization/cr-alp/NATIVE_ROW_ATTACHMENT_KERNEL_RECEIPT_20261225.md.

Finding: CR-ALP-049 V is a coefficient matrix in 046's pivoted pole-null basis
(w_j = e_j - (c_j/c_k) e_k, u_k = e_k - (c_k/B) b), saved order [k+2,...,k] with
the pivot last. The Dec 22 candidate row_i(projEl F p) = V049[i,p] is withdrawn.

Exact statements obtained (INDEPENDENT of GRH):
- source_column_even/odd: aq2Physical F (x o finRotate^-1) 0
  = sum_q x q * basis049 F 0 (finRotate q), basis049 built from Short.lowEl,
  Short.poleEl, Short.c, Short.Bp.
- column_moment_null_even/odd: for all x, m F (aq2Physical F x 0) = 0, no hypothesis.
- transformed_column: Vt = V*perm*LDL columns are LDL combinations of V columns.

Unchecked: whether 046 interval H encloses the literal form on basis049.

next_permitted_operation: attach 046 H entries (Hss, Hb, Hbb, convert) to the
Lean closed-form Assemble.Bs on basis049, entrywise enclosure. Checks/PSD HALTED.

## Step 3 (owner asked 2026-12-25 19:55 UTC: "Start H attachment")

Kernel run 51845447318 at source 3dffac2: NATIVE_SHORT_IMPORT_PASS, 31 modules.
Checked in Lean; job log and named axiom report read; standard axioms only; no
sorryAx. Failed runs on the way: 51840050598, 51842104074, 51843984801 (proof
script errors). Receipt:
formalization/cr-alp/NATIVE_FORM_ATTACHMENT_KERNEL_RECEIPT_20261225.md.

Finding: 046's Hss/Hb/Hbb are Lean's literal entries bD/bN, bMP, bPP minus the
pole rank-one term 2 sg m(f) m(g), which vanishes on 046's pole-null basis.

Exact statements obtained (INDEPENDENT of GRH):
- proj_gram: Bs F (projEl i) (projEl j) = hproj046 (idx i) (idx j).
- column_gram_even/odd: Bs F (aq2Physical x) (aq2Physical y) = sum x_i y_j
  conv046(hproj046)_{ij}, no hypothesis.

Unchecked: that 046's interval numbers enclose hss046/hb046/hbb046.

next_permitted_operation: Lean interval enclosure of hss046/hb046/hbb046 for the
85 low modes (reuse the DigammaBound, bulk trig/log/psi receivers), then the
049 energy congruence in Lean. Checks/PSD HALTED.

## Step 4 (owner asked 2026-12-25 21:04 UTC: "All four", item 4 = numeric enclosure)

Milestone 1 of the enclosure. Kernel run 51852235475 at source de0f3bd:
NATIVE_SHORT_IMPORT_PASS. Checked in Lean; job log and named axiom report read;
standard axioms only; no sorryAx. Failed runs: 51848590560, 51850329242.
Receipt: formalization/cr-alp/RESOLVENT_ENCLOSURE_KERNEL_RECEIPT_20261225.md.

Exact statements obtained (INDEPENDENT of GRH): for every real u and grid box U
with 0 <= U.lo enclosing u, esBox U encloses GammaEntries.Es u and e2sBox U
encloses GammaEntries.E2s u (256 rows plus proved 10^-340 tail; q box from the
exponential series).

Unchecked: no frequency box has been evaluated in Lean yet.

next_permitted_operation: v_j boxes from the pi box, then digamma (Rs, R2s,
gammaBracket) and prime boxes at j = 1..85 (regenerate the Nov 28-29 accepted
modules or build them generically), then assemble hss046 boxes. Checks/PSD HALTED.

## Step 5 (2026-12-26, continuing item 4 on a refresh)

Kernel run 51895677032 at source fd887c9: NATIVE_SHORT_IMPORT_PASS, first try.
Checked in Lean; job log and named axiom report read; no sorryAx. Receipt:
formalization/cr-alp/FREQUENCY_BOXES_KERNEL_RECEIPT_20261226.md.

Exact statements obtained (INDEPENDENT of GRH): for every natural j, vBox j
encloses GammaSine.v j with nonnegative lower end, and esBox (vBox j),
e2sBox (vBox j) enclose Es (v j), E2s (v j). pi box = accepted ConstPi (custody,
SHA256SUMS-checked).

next_permitted_operation: digamma boxes at j = 1..85 (generic from
Digamma.digamma_shift, or regenerate the Nov 28-29 pipeline), then prime boxes,
then hss046 assembly. Checks/PSD HALTED.

## Step 6 (2026-12-26, continuing item 4 on a refresh)

Kernel run 51953477651 at source 74b854f: NATIVE_SHORT_IMPORT_PASS. Run
51944509946 at a9a4b2b rebuilt the D001 digamma chain 85/85 and elaborated all
262 declarations; it failed only on code generation for the per-frequency
records (marked noncomputable in 74b854f). Job log and named axiom report read;
no sorryAx. Receipt: formalization/cr-alp/DIGAMMA_BOXES_KERNEL_RECEIPT_20261226.md.

Exact statements obtained (INDEPENDENT of GRH): for j = 1..85, explicit grid
boxes enclose gammaBracket (v j), Rs (v j) and R2s (v j); a box encloses
gammaBracket 0. Inputs: D001 rerun on this branch with its own scripts (hashes
equal the reviewed manifests; every shard audited by collect), accepted log pi
box (custody, SHA256SUMS-checked).

next_permitted_operation: prime boxes (trig table B001/B002 regenerated the same
way; W n from prime logs and square-root boxes), then bD/bN/bMP/bPP and hss046
assembly. Checks/PSD HALTED.

## Step 7 (owner asked 2026-12-26 18:18 UTC: "Prime term boxes check, in progress?")

Kernel run 52002552810 at source f740092: NATIVE_SHORT_IMPORT_PASS, after two
driver/proof-script fixes (runs 51989427793, 51999636693). Job log and named
axiom report read; no sorryAx. Receipt:
formalization/cr-alp/PRIME_BOXES_KERNEL_RECEIPT_20261226.md.

Exact statements obtained (INDEPENDENT of GRH): boxes enclosing W n for n in
PrimeNorm.S, th j and pD j for j = 1..85. Inputs: Nov 28 trig batches B001/B002
rerun on this branch with their own script (hashes equal the reviewed manifests;
every shard audited by collect), prime logs from custody (SHA256SUMS-checked).

next_permitted_operation: pole prime terms and pole quantities (P e values,
cm, Bm, b0, EsP, Kh, jtail, Lam), then bD/bN/bMP/bPP and hss046 assembly.
Checks/PSD HALTED.

## Step 8 (2026-12-26, continuing item 4 after step 7)

Kernel run 52006733649: NATIVE_SHORT_IMPORT_PASS, first try. Job log and named
axiom report read; no sorryAx. Receipt:
formalization/cr-alp/POLE_BOXES_KERNEL_RECEIPT_20261226.md.

Exact statements obtained (INDEPENDENT of GRH): boxes enclosing P e (-a),
P' e (-a), P e (log n - a), Bm e, sqrt a, cm e j (j = 1..85, both parities),
pMP e j and pPP e.

next_permitted_operation: pole series Kh, jtail (S1c, S2c, S4c, gpp), EsP
(Ib, ec) and Lam, then bD/bN/bMP/bPP and hss046 assembly. Checks/PSD HALTED.

## Step 9 (owner asked 2026-12-26 22:04 UTC: "pole series, continue")

Kernel run 52022982741: NATIVE_SHORT_IMPORT_PASS, after two proof-script fixes
(runs 52016249384, 52019758991). Job log and named axiom report read; no sorryAx.
Receipt: formalization/cr-alp/POLE_SERIES_KERNEL_RECEIPT_20261226.md.

Exact statements obtained (INDEPENDENT of GRH): boxes enclosing S1c, S2c, S4c,
Kh e, Ib e (1/2) (closed form proved), Lam j, the gpp and ec series (256 rows
plus proved 10^-340 remainder), jtail e and EsP e j for j = 1..85.

next_permitted_operation: assemble bD/bN/bMP/bPP boxes, then hss046/hb046/hbb046,
then the 049 energy congruence. Checks/PSD HALTED.

## Step 10 (owner asked 2026-12-27 00:47 UTC: "entry boxes")

Kernel run 52033922817: NATIVE_SHORT_IMPORT_PASS, first try. Job log and named
axiom report read; no sorryAx. Receipt:
formalization/cr-alp/ENTRY_BOXES_KERNEL_RECEIPT_20261227.md.

Exact statements obtained (INDEPENDENT of GRH): grid boxes enclosing hss046 e j j
(85), hss046 e i j for all 1764 same-parity pairs i < j, hb046 e j (85) and
hbb046 e (2), each mode in its parity frame.

Unchecked: no box compared with 046's recorded numbers; widths not read in Lean.

next_permitted_operation: the CR-ALP-049 energy congruence from these boxes and
the H attachment. Checks/PSD HALTED.

## Step 11 (owner asked 2026-12-27 01:24 UTC: "Start the congruence")

Kernel run 52094461872: NATIVE_SHORT_IMPORT_PASS. Job log and named axiom report
read; no sorryAx. Receipt: formalization/cr-alp/CONGRUENCE_049_KERNEL_RECEIPT_20261227.md.

Exact statements obtained (INDEPENDENT of GRH): Lean entry boxes lie within 1e-70 of
046's intervals; 046's bank (widened 1e-47) encloses the exact converted H in both
sectors; congruence_even/odd: every row sum of |Bs(col p, col s) - delta| <= 1e-12 for
049's V columns on the literal form.

Reproduced inputs: 046 bank rebuilt (hash d877bf95 matches); 049 V rebuilt by its recipe
(printed congruence errors match). Unchecked: 049's saved V bytes (not available).

next_permitted_operation: the rest of 049 (Y, fit, residual and tail bounds, corrected
energy margin). Checks/PSD HALTED.

## Step 12 (owner asked 2026-12-27 14:54 UTC: "Start the rest of 049")

Scope: 049's fit Y, in-band residual and corrected-energy margin, plus a reading of its tail
bounds. Checks/PSD stays HALTED.

Band data (modes 86..205, 049's band = the frames' first 60 bank modes):
* B003 band trig table: run 52126658435 NATIVE_BULK_TRIG_BATCH_PASS, custody
  custody/cr-alp-band-trig/B003-run-52126658435-attempt-1/.
* D002 band digamma batch: run 52162917331 (first run 52146736338 passed all 24 shards but its audit script had a bug; fixed). Custody custody/cr-alp-band-digamma/D002-run-52162917331-attempt-1/.
* Band*Boxes.lean (generate_band_boxes.py): AI, hb046, cm, th, pD boxes for every band mode.

Fit and margin (generate_fit049.py, fit049_core.py, fit049_rebuild.py, fit049_data.json):
* B49Lit: band entry literals (046's intervals at N = 205, widened 1e-70) with kernel checks.
* B49Data: literal tables (049 rows, U = rows V, X = Fmat Y, Lraw, UᵀX, Lraw X, XᵀLraw X), the
  certificate A ≈ Lc Lcᵀ + 1e-6 I within 1e-9, and the residual boxes.
* B49Chk{R,L,U,X}{T,F} and B49Chk{T,W,Q,C}{T,F}{0..3}: the kernel evaluations that each box
  lies inside its literal, one module per table, sector and (for the large tables) part of
  about 11 rows; compiled side by side (NATIVE_PAR, default 3), each cached once it passes.
  B49Sub{T,W,Q,C}{T,F} gather the parts into the `_sub` lemmas that B49Proofs uses.
* B49Proofs: margin_even/odd (for every z, with f = Σ z_p col_p and g = Σ (Xz)_r bank_r:
  B(f,f) - 2 B(f,g) + C(g,g) ≥ (1/4)|z|², C = TailWire.C), residual_even/odd (049's
  rho: every row of resᵀres has absolute sum ≤ 1e-12), xnullT/F (the band trial is pole-null),
  dcapT/F (Dcap ≥ 72/25 on the band, so C ≥ Lraw there).
* Python mirrors check the certificate and residual before the modules are written.

Not covered: 049's tail bounds for modes beyond 205. They rest on analytic estimates that 049
states only in comments (|AI_j| < 6 for j > 85, |hb_j/c_j| ≤ 2 log j + 60, total prime weight
< 177/50); none of these is proved anywhere in this lane yet.

Native run 52166853143 (at 03a7930): PASS through Congruence049, all five Band*Boxes and B49Lit.
B49Data, which then held all the kernel checks, hit the 150-minute module timeout (exit 124) and
B49Proofs did not run. The checks were then moved out of B49Data into the 16 B49Chk modules
with the profiler on; the passing modules come from the module cache on the next run.
Native run 52220295780 (at ea8b7c2): B49Data passed in 12 minutes, and B49Chk R, L, U, X passed
(U took 80 and 115 minutes). T and W each ran past the 150-minute module limit, and the job
reached its 6-hour limit before Q and C started, because queued modules kept a timeout taken
when they were queued. Fixed: the timeout is taken when a module starts, side-by-side modules
are cached as soon as they pass, and T, W, Q, C are split into four parts per sector.
Native run 52271760955 (at cd9bf32, attempt 2): all eight T parts passed (70 to 85 minutes each);
the four W parts of sector T each ran past 150 minutes with none of their theorems finished,
and the rest did not start in the time budget. The workflow now runs the remaining parts in a
matrix job, b49-parts (16 runners, two parts each, 320-minute module limit), and a b49-final
job gathers their cache entries and compiles B49Sub and B49Proofs with the full audit.
Native run 52332116268 (at 050e702, attempt 2): every B49 check part and every B49Sub module
passed (W parts about 70 minutes each on their own runner, Q about 30, certificate parts under
a minute). B49Proofs had six errors: three numeric steps that norm_num and ring did not close
at these powers of ten, an ambiguous `hb046` in an `unfold`, and the sector-T certificate
parts stated with sector F's bound (a late-bound variable in the generator), so they checked
k < 42 instead of k < 43. All six are fixed; the corrected certificate parts recompile.
Native run 52363030677 (at 0fa51e6, attempt 2; b49-final job 161984968855):
NATIVE_SHORT_IMPORT_PASS, weil-lab HEAD f2e8ec89ae4bf8687a652b299b730d6d1baa43f7. B49Proofs
PASS with 53 declarations; margin_even/odd, residual_even/odd, xnullT/F and dcapT/F depend
only on propext, Classical.choice and Quot.sound. All check parts, B49Sub modules, B49Data
(propext only), B49Lit and the five Band*Boxes modules PASS. The artifact
cr-alp-native-short-import of that run holds receipts.json; it was not downloaded here (the
artifact host is blocked from this container), so no custody copy is committed.

Runner note: checkout of this branch hung on three runs (a setup job stuck in
actions/checkout for 10+ minutes); cancelling and rerunning failed jobs cleared it each time.
One part runner lost its elan download (HTTP 503); b49-final compiles any missing part itself.

next_permitted_operation: only on the owner's word: the analytic tail estimates 049 states in
comments (|AI_j| < 6 for j > 85; |J_beta b/c| <= 4v^2/[beta(beta^2+v^2)], hence
|hb_j/c_j| <= 2 log j + 60; the F(21,8)|X col| term). Checks/PSD HALTED.

## Step 13 (owner chose 2026-12-28 21:10 UTC: "Reusable lemmas")

Context: 049's own write-up (research/CR-ALP-049_TRIAL_INVERSE_AND_RESIDUAL_FALSIFIER.md) says its
all-tail envelope gives residual bounds near 9e22 (odd) and 3e19 (even), and a finite projected
residual through 410 already makes 049's scalar residual test negative. So 049's envelope is not
assembled. The owner chose to prove the three estimates as standalone lemmas instead.

TailLemmas.lean (imports FarPole, PoleConst, NativeFormAttachment):
* abs_AI_lt_six: |AI e j| < 6 for j >= 2 (via abs_AI_le: |AI| <= 4 + pi/4 + 2/v j), reusing
  FarCoeff.res_le, Es_le and abs_th_le.
* hb_le: |hb046 e j| <= (2 log j + 60) |cm e j| for j >= 86, via hb_le_Kp with the explicit
  constant Kp e (Kp_le: Kp e <= 50) and FarPole.gamma_log, g0_le.
* The prime term's 21/8 bound on the window is PrimeNorm.prime_term_bound (already in the
  closure).

TailPrime.lean (imports PrimeNorm):
* primeB_le: for f, g square-integrable and supported in [-a, a],
  |sum' Lambda(n)/sqrt n (corr2 f g (log n) + corr2 g f (log n))| <= 21/8 sqrt(normSq f) sqrt(normSq g),
  by polarization of prime_term_bound (primeB_le_sum, corr_add_sub) and optimizing the scale.
  This is the bilinear (operator) form of the 21/8 bound; a bound on X columns follows by
  applying it to the column's window functions.

Native run: 52397924835 at f4d5a38 (attempt 2 after a checkout hang), short-import job
162083640813: NATIVE_SHORT_IMPORT_PASS, weil-lab HEAD f2e8ec89ae4bf8687a652b299b730d6d1baa43f7.
TailLemmas PASS 5 declarations, TailPrime PASS 3 declarations, all on propext,
Classical.choice, Quot.sound only.

Not done: 049's tail envelope and full residual bound (dropped by choice, see Context).
next_permitted_operation: none queued on this lane; wait for the owner.
Checks/PSD HALTED.
