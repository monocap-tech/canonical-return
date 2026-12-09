# R5.4d.2 — residual producer audit, first pass

Disposition: byte audit PASS, mathematical attachment OPEN. Evidence run 48214662323, receipt commit 1aefdbf048deb7bab63f6775cf5b37efcd88edd6. No numerical replay, no new index claim.

## AS surplus producer (source arithmetic review)

The AQ prelude uses D=10^9, R=8192, N=56000000, 24 positive weights w=2b<2D with sum <25D. Each stored phase component is bounded by D+8R. For c=floor((cl*ch-sl*sh)/D), |c|<=C=ceil(2(D+8R)^2/D)=2000262153. Both phase products and their difference fit int64: 2(D+8R)^2=2000262152589934592<2^63. |w*c|<=2DC=4000524306000000000<2^63. All partial sums of floor(w*c/D) are bounded by 25C+24=50006553849; adding slack <D gives |a|<53D. Given authenticated AQ indices 1024<=j<N, candidate shifts +/-2,+/-6, indexing and multiplication by 1024 fit int64 (1024N=57344000000). k<=25, 0<=l2<D, 0<=logtab<D; the AQ constant is >-4 and <129 from the rational lower assertion and crude upper bound sum(1/t_i)<128, mlo<0, positive log argument >1, 1/(2T)<1. Thus |gam|<155D and |num|<905D<2^63. Alpha numerator uses Python int explicitly, so the 10^8 product is unbounded; accepted alpha lies in [0,10^8). This is a conservative static range argument for the AQ/AS scan under its source preconditions, not a replay or independent verification of the analytic comparator, phase recurrences, AQ array membership or final attachment. Source manifests authenticate AQ and AS arrays; downstream equality still required.

## BB carrier metric

The original BB manifest authenticates both 64-carrier pilots. The source explicitly distinguishes these from the full carrier metric; bb_build and bb_projected were syntax-only at BB. Need trace BC/BD/BI actual full-carrier ordered inputs and exact directed metric, not use pilot as a substitute. bb_metric.py split-product guard (<64G) is not by itself a proof of all accumulation, rescaling and cross-overlap arithmetic. In particular review D[0]*S, (d+e)*G, D[1]*S and (d-e)*G before accepting the AX overlap check. Interval overlap corroborates but is not an equality or independent proof of containment.

## BJ pole vectors

Directed scalar Fraction/Python-int primitives and grid rounding are inspectable; source depends on AQ/AS/AW arrays and AX phases. Manifest identities for AQ/AS/AW located in the audited set for both parities. Five input entries per parity remain unlocated in the selected reproducibility archives: bb_metric_input.npz, az_base.npz, az_V.npy, ba_solve_checkpoint.npz, az_carr.npy. Original BJ notes explicitly distinguish newly hashed carrier-solve inputs from historical comparisons. Next inspect BC/BD/BI projected checkpoints before deciding whether replay is necessary. Distinguish vector provenance from full projected spectral acceptance.

## BO lifts and normalization

bo_joint stores coefficient center B0 on S^2 grid, S=10^80; bo_normalize correctly reads scale squared. Its LDL is only a proposal; positive triangular diagonal and exact congruence residual, with Frobenius error propagation, are the acceptance mechanism. bo_lifts uses object integer products and exact rational interval errors; requires literal BK/BL/BN input ordering and BM moment constraints. The 111 BK/BL/BM/BN manifest entries match their own archive bytes, not yet full mathematical attachment. The finite-head pilot is not a Schur sign certificate.

## Next

Locate BJ input digest matches in the original projected checkpoints. Complete fixed-width range review and compare actual full carrier/normalized outputs against the frozen R5 residual inputs. No new acceptance until literal identities and analytic hypotheses are discharged. Standing conditional index <=202 unchanged.
