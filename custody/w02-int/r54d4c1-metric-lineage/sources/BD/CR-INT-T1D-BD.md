# CR-INT-T1D-BD — Full even quadratic metric and ridge-absorbed errors

**Status:** local directed-grid audits PASS. Conditional negative index <=707 (354 even + 353 odd), physical complement margin 3/2000. Original fixed window I=(-2,2), smooth double Mellin-pole-null source, all 24 signed prime powers. Inherited analytic source comparisons and ordinary binary64 exact-integer-dot arithmetic model. Not Lean, remote CI, or independent mathematical review; no full frequency rescan.

## 1. Full even reconstruction

Adapt AZ's accelerated integer Gram kernel to positive even indices by adding (rather than subtracting) the sum-frequency term. Exclude constant j=0 explicitly (one additional even constraint). All AQ/AS and AW source hashes pass; initial AW manifest invocation lacked joint_final.log, copied it from BC then all entries passed. The independent kernel comparison against inherited interval routines passes, and exact Python integer spot checks cover 23,699 entries (7,080 M; 2,000 C; 14,619 H). All 5,080 positive-index even deficits and 12,619 retained surpluses included. Enclosure errors: M 2711/67108864, C 4063/67108864, H 25/262144. Cholesky trial completed; first combined solve/base invocation timed out after the residual, so reran base separately to completion. True residual 172258760381/140737488355328 < .001224, base error 706158969205005615/147573952589676412928 < .004786. Select 128 low and 512 high carriers by the inherited AZ leverage heuristic, not a claim of optimal selection. All six arithmetic cross blocks and combination pass. Carrier solve residual 190446061/274877906944 < .000693.

## 2. Full exact metric

For c=8/35 and J0=(399/50 I-A)/4, K=P*J0P/21+c(J0P)*(J0P). Directed integration on 49 cells, all 24 original prime powers, 640 even carriers. All 409600 independent AX enclosure-overlap checks pass; maximum row interval width 53417/10^9. Gershgorin relative metric tests do not certify BB's pilot percentages on this full carrier space. Effective normalized metric D=K-c Q_Y, Q_Y=GY+Y*G*-Y*HY. Exact errors: eta_L=533521134964543/288230376151711744 < .001852, eta_D=103310254733405/252201579132747776 < .000410, eta_Q=462434685737425/288230376151711744 < .001605. Standard BC projected spectral gate passes at ridge 1/64 (4705 absorbed; 376 even constraints incl constant; beta .9921486430138096), and 1/128 (4709 absorbed; 372 constraints; beta .9969462026852349).

## 3. Ridge absorbs the matrix uncertainty

Let B0 denote the enclosed base comparator, with error eta. The exact variational bound is B <= B0_true - c(L*Z+Z*L-Z*DZ) for arbitrary trial Z. Write Lhat,Dhat for enclosed grid matrices, with operator errors eta_L,eta_D, and r>eta_D. Construct the regularized grid trial comparator F_r=B0_hat-c(Lhat*Z+Z*Lhat-Z*(Dhat+r I)Z). For any unit vector x and y=Zx, the discrepancy of the exact unregularized trial from F_r (apart from base and product errors) is at most c[2 eta_L ||x|| ||y|| -(r-eta_D)||y||²] <= c eta_L²/(r-eta_D)||x||². Thus the entire matrix uncertainty from L,D is bounded by that scalar, not by the global or projected trial norm. The ridge was already paid in the computed comparator; do not additionally charge its uncertainty twice. Keep eta and all directed product/rounding allowances from BC. This inequality is valid for arbitrary Z; the numerical solve is just a proposal. Use r=1/128; both parities satisfy r>eta_D. The exact scalar Young allowances are included in eta_fixed by bd_ridge.py. The broad proposed subspace is then checked by the inherited integer-grid Gram and residual test, with no additional eta_L or eta_D projected norm penalty.

## 4. Executed spectral results

| Sector and trial | Absorbed | Constraints | beta diagnostic |
|---|---:|---:|---:|
| even standard ridge 1/64 | 4705 | 376 | .9921486430138096 |
| even standard ridge 1/128 | 4709 | 372 | .9969462026852349 |
| even ridge-absorbed 1/128 | 4727 | 354 | .9955528510767413 |
| odd ridge-absorbed 1/128 | 4790 | 353 | .9935559639738104 |

Even exact beta 19298223251037177230102589527869006698516606211685/19384428692223785688928813622131894949375490654208. Odd exact beta 281201505932259672842950252897321084911826084206822379/283025331363892849495778610697886388712695178534584320. Both <997/1000. Odd input bb_metric_input.npz matches BC SHA256 9b0bd4864961c95f3ffaf3cda9b20470355942e02735626b6d2b780273e915ab. Odd full inverse not rebuilt; projected test newly executed. Even count 5080-4727+1=354; odd 5143-4790=353. Conditional index <=707 (278 fewer than BC), complement q0>=3/2000 ||f||². These are upper bounds, not measured negative counts. No claim that ridges or carriers globally optimal.

## 5. Reproduction

In the BD reproducibility bundle, historical script filenames az_*, ba_*, bb_* denote even-adapted copies; their log labels may still say AZ/BA/BB. Run with OPENBLAS_NUM_THREADS=4: az_prepare.py, az_spotcheck.py, az_solve.py, az_base.py, az_cross_checkpoint.py select, then F,D,G0,G1,G2,G3 separately, az_combine.py, ba_schur.py, bb_metric.py az_carr.npy, bb_build.py. Then RIDGE_DENOM=64 or 128 python bb_projected.py. For the strongest test, RIDGE_DENOM=128 python bd_ridge.py. Separate even projected checkpoint contains actual bb_metric_input.npz, bb_metric_0.npz and az_carr.npy plus hashes; unpack together with scripts to skip upstream regeneration. For odd, use BC's projected checkpoint in a separate directory with inherited helpers and bd_ridge_odd.py, RIDGE_DENOM=128. Preserve distinction between even and odd same-named matrices. Check bd_check.py for exact rational log and hash reconciliation. Large working matrices not included in projected archive, reproducible from source arrays and scripts. Cross-session local persistence not guaranteed.

## Next — BE

Optimize the *comparator* rather than merely ridge tuning: use the certified carrier metric and enlarge carrier range with targeted residual directions, or use additional certified positive surplus coordinates selected for the remaining obstruction. The ridge-absorbed error approach allows low-rank carrier additions to be certified without global trial norm penalties from L,D. First test an anisotropic ridge (positive matrix majorizing the metric-error envelope) and exact Young bound, or use the existing checkpoint to estimate marginal carrier gains. The constant even coordinate and original Mellin pole constraints should ultimately be treated explicitly. Complete fixed-window/global positivity, Suzuki–Connes transfer, Phase IV and RH remain open.
