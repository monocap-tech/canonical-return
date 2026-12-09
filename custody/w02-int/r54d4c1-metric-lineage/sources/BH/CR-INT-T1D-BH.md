# CR-INT-T1D-BH — Even expansion and threshold-focused carrier selection

**Status:** local directed-grid spectral audits PASS; conditional negative-index upper bound 307 = 156 new even + 151 inherited odd, complement margin 3/2000. Original fixed interval (-2,2), smooth double Mellin-pole-null source, 24 signed prime powers. Inherited analytical comparisons and ordinary binary64 exact-integer-dot arithmetic model. No new scan, Lean, remote CI or independent mathematical review.

## Full even expansion
All four BE projected-checkpoint hashes match. The previous regularized comparator (ridge 1/256) proposes 193 numerical eigenvectors above .985. Add 24 low and 40 high deficit carriers by leverage, disjoint from existing 832. All five inherited cross-factor blocks and row error vectors, and all 692224 old quadratic metric entries (both interval endpoints), are exactly preserved. Rectangular directed integration of all 24 prime powers over 49 cells passes 110592 additional AX entry-overlap checks; row width 75377/10^9. Carrier solve residual 54345177/68719476736 < .000791; effective cross-factor error 149346287164451/72057594037927936 < .002073; metric error 40475736092569/78812993478983680 < .000514; carrier Schur correction error 35664198315929/18014398509481984 < .001980. No pilot-relative percentages claimed.

## Threshold-focused proposal
On old numerical near subspace Q, let A be the compressed regularized comparator, K the candidate effective metric after eliminating old carriers, and R the residual cross factor compressed to Q. Choosing carrier j subtracts u u*, u=sqrt((8/35)/K_jj) R_j*. For invertible A-tau I, block congruence of [[A-tau I,u],[u*,1]] gives n_+(A-tau I-u u*) = n_+(A-tau I)+n_+(1-u*(A-tau I)^-1u)-1. Away from equality, a strict crossing is predicted iff u*(A-tau I)^-1u>1. Use tau=.99, prioritize this predicted crossing, then positive-side weighted gain with weights 1/(1+((lambda-tau)/.05)^2) for lambda>tau and zero otherwise. Near-singular shifts disable the crossing test. Update A,R,K at every selection by rank-one subtraction/Schur elimination. All this is floating-point proposal ONLY. Match both 32-carrier trials at 12 low and 20 high carriers drawn from the same shortlist. Threshold heuristic predicts 32 crossings (191 to 159 compressed eigenvalues above .99); actual certificate is separate and not based on the predicted count.

## Executed spectral acceptance
All four use BD's ridge-absorbed error, exact-grid Gram/residual checks and retain all base/product errors. Subsets are principal restrictions of the same enclosed 896-carrier checkpoint, retaining full operator error allowances.

| Trial | Carriers | Ridge | Absorbed | Even constraints incl constant | beta diagnostic |
|---|---:|---:|---:|---:|---:|
| BE inherited |832|1/256|4889|192|.9956839393|
| BH leverage |864|1/256|4905|176|.9949191750|
| BH threshold |864|1/256|4912|169|.9960264956|
| BH full |896|1/256|4920|161|.9948376864|
| BH full |896|1/512|4925|156|.9954433990|

Exact accepted beta at strongest count = 33750490965650593138084326586351832973829811433/33904982440892487352819727970703841835981209600 < 997/1000. All four exact comparisons checked in bh_check.py. Threshold heuristic certifies seven more absorbed directions than leverage at matched composition and ridge; single test, no universal superiority or optimum claimed. Full batch at smaller ridge remains strongest. Even 5080-4925+1=156, inherit BG odd 151, total <=307 (36 fewer than BG). Physical margin >=3/2000 on certified complement. These are upper bounds, not observed negative eigenvalue counts. Constant still excluded; no joint pole projection or new odd run.

## Reproduction and custody
Use BD/BE even helper scripts and source arrays and actual upstream derived matrices, in separate writable BH directory. Verify BE manifest, link/copy read-only inputs only. Run bh_select.py, bh_cross.py F/G0/G1/G2/G3, bh_metric.py new/cross/combine, bh_schur.py, bh_prebuild.py, bh_finish.py, bh_threshold.py, bh_baseline.py, then OPENBLAS_NUM_THREADS=4 RIDGE_DENOM=256 python bh_ridge.py, bh_threshold_ridge.py, bh_leverage_ridge.py; repeat bh_ridge.py at RIDGE_DENOM=512. bh_check.py checks inherited custody, preservation and exact recorded spectral comparisons. Metric and check scripts use ../cr_int_t1d_be; select/cross accept BH_PARENT. Projected archive stores actual full effective metric, metric interval blocks, selected carrier IDs, incremental cross rows, near-space proposal and hash manifest. Extract projected archive with BH scripts and inherited helpers to rerun bh_ridge.py or regenerate the subset inputs and rerun comparisons. Upstream inverse matrices are needed for full rebuild, not projected rerun. Do not assume future local persistence.

## Next BI
Use threshold-focused selection to propose a new batch on both parity checkpoints, with actual marginal residual metric (and test smaller ridge on odd BG). Keep comparisons at matched composition and threshold. The pole-constrained inverse and constant coupling remain open; do not subtract dimensions without a joint certificate. Full fixed-window/global positivity, Suzuki–Connes transfer, Phase IV and RH remain unresolved.
