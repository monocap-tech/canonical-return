# CR-INT-T1D-BC — Full quadratic arithmetic metric and recovered checkpoint

**Status:** executed full odd spectral audit PASS; conditional negative-index upper bound 985 (608 inherited even + 377 new odd), with physical complement margin 3/2000. Original fixed window (-2,2), double Mellin-pole-null smooth source, all 24 signed prime powers. Inherits AM/AQ/AS/AV/AW/AX/AY/AZ/BA/BB analytical inputs and exact ordinary binary64 integer-dot arithmetic model. No remote CI, Lean or independent mathematical review.

## 1. Reconstruct original AZ/BA data

Use BB's archived source arrays and scripts. AQ/AS and AW manifests pass. Run az_prepare.py, az_spotcheck.py, az_solve.py, az_base.py, az_cross_checkpoint.py select, and each cross stage F,D,G0,G1,G2,G3, then az_combine.py. All fourteen regenerated AZ checkpoint hashes match the original az_derived_sha256.txt exactly, including M,C,H,V, base comparator, all 640 carrier IDs, phase tables and all signed cross factors. The 23,954 independent Python integer spot checks pass (supplementary to the full directed-grid construction). The full base inverse residual is 238283983419/140737488355328 < .001694, base error 1007208218832374735/147573952589676412928 < .006826. Run ba_schur.py; the carrier solve matches the first BA checkpoint digest exactly, with residual 33944710515/35184372088832 < .000965. The duplicated ba_metric.py stage timed out after that solve. This is not a failure of the original spectral result and is unnecessary for BB's direct metric substitution; the inherited BA effective metric archive hash is not claimed reproduced. All numerical proposals are independently checked, not accepted from Cholesky or eigensolver alone.

## 2. Full exact metric

Let J0=(lambda I-A)/4, lambda=399/50, c=8/35. BB proved the normalized exact metric K=D1/21+c D2, D1=P*J0P, D2=(J0P)*(J0P). Run bb_metric.py az_carr.npy on the original 640 odd carriers. All 49 physical cells and 48 signed translations are retained. PASS: 409600 independent AX entry enclosure overlap checks; maximum full row interval width 52237/10^9. Gershgorin relative metric tests were not sufficient on this full space: no extrapolation of BB's pilot percentages is made. The input arrays Klo,Khi and actual carrier IDs are preserved.

With Y the recovered BA trial, Q_Y=GY+Y*G*-Y*HY, L_Y=L+Y*(HV-C*), the effective normalized metric is K-c Q_Y. The bb_build.py directed audit passes with eta_L=111872791660381735/36893488147419103232 < .003033 and eta_D=185473253054224739/322818021289917153280 < .000575. The actual upper trial comparator is B_V-c(L_Y*Z+Z*L_Y-Z*D_eff Z); a positive ridge is an additional conservative quadratic cost. All rounding errors are retained. No new frequency scan or change in source.

## 3. Executed projected spectral gate

Run bb_projected.py at RIDGE_DENOM=32,64,128. Same integer-grid products and Gram/residual checks as BA, with error paid on the proposed subspace using ||ZQ|| rather than ||Z||. All three exact rational strict tests beta<997/1000 pass. For ridge 1/128, beta=5612070728173517212807056830571177774291/5631954399664197343846725151056147251200 < 997/1000. Absorbed dimensions and remaining constraints:

| Ridge | Absorbed | Odd constraints | beta diagnostic |
|---|---:|---:|---:|
| 1/32 | 4752 | 391 | .9909914393 |
| 1/64 | 4763 | 380 | .9918926013 |
| 1/128 | 4766 | 377 | .9964694900 |

Compared to BA odd 580, 203 more directions absorbed. Even 608 inherited unchanged; conditional total <=985, margin >=3/2000 physical mass. This is a codimension upper bound, not an actual negative eigenvalue count. The tested ridges are exploratory, not global optima.

## 4. Reproduction and custody

The actual effective metric bb_metric_input.npz is retained in the checkpoint archive, together with the exact metric intervals bb_metric_1.npz and original az_carr.npy. The reproducibility archive contains scripts, inherited source arrays, recorded logs and manifests; the full 14 AZ matrices and BA solve can be regenerated from these as above. The local directory also retains every regenerated large matrix. The smaller checkpoint archive is sufficient to rerun the projected spectral gate without regenerating the full surplus solve. SHA-256 for bb_metric_input.npz: 9b0bd4864961c95f3ffaf3cda9b20470355942e02735626b6d2b780273e915ab. bc_check.py verifies full local custody and recorded exact rational checks; it requires the full regenerated matrices, not just the projected checkpoint. These log checks are not a substitute for executing the full matrix auditors. On a fresh machine, unpack both archives into one directory and run OPENBLAS_NUM_THREADS=4 RIDGE_DENOM=128 python bb_projected.py for the projected gate; full reconstruction uses the commands in section 1 and bb_build.py. No promise of persistence of unpacked working directory across sessions.

## 5. Next — BD

Prioritize the exact quadratic arithmetic metric for the even sector (608 constraints currently inherited from AY). Adapt AZ's accelerated Gram kernel to even parity, use the same directed checks, and select/record the actual carriers and effective metric. Odd refinement can reuse the BC checkpoint directly; the finite arithmetic-error allowance may be sharpened by a matrix Young bound instead of paying a uniform projected norm. No claimed even or further odd gain yet. Complete fixed-window/global positivity, Suzuki–Connes transfer, Phase IV and RH remain open.
