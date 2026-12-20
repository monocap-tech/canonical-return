# R5.6m — Targeted trial-norm and pole-action allowance attachment

Parent R5.6l: native run 50373120677, evidence 65b24838a18b8d40fe3bc3969a3e01d3e1510178. Scope: reconstruct the 960-carrier trial Z from the literal L,D grids, independently bound its norm, and reconcile the pole/constant action allowances against the retained correction arrays. No full AZ/BI rebuild or terminal eigensolve.

The guarded R5.6g replay reports literal equality of Lmat,Dmat with the original projected BI checkpoint, and R5.6h authenticates the replay receipts. The regularization is exactly the original diagonal addition S/ridge at S=2^26 (ridge denominators 1024 and 512). A floating solve proposes Zi=round(2^21 Z); before conversion all entries must be finite and strictly within int32. No solve accuracy is assumed.

For the proposed integer matrix Zi, independently compute the complete 960-by-960 Gram Zi Zi^T by signed int64 products with a pre-arithmetic Cauchy cap derived from exact row square sums. Let Gabs be the largest absolute Gram row sum, and Rabs,Cabs be the largest absolute row and column sums of Zi. Then

    nz = min(ceil(sqrt(Rabs*Cabs)), ceil(sqrt(Gabs)))/2^21

is a sufficient norm bound. Compare the exact row and column square maxima and the Gram contraction receipt with the pinned guarded replay, as well as its reported cast maximum and the exact norm recovered in R5.6j. Save the actual integer trial, not just its digest. Matching these fingerprints is not byte identity with the unretained historical Zi.

For a channel with archived pairings (t,r,p) and certified Euclidean errors (et,er,ep), the trial residual is t - V^*r + c Z^*(Y^*r-p), c=8/35. The two transpose applications of V,Y floor onto S-grid, contributing ceil(sqrt(m))/S and ceil(sqrt(960))/S; the Z application contributes ceil(sqrt(m))/S, and the final c-product floor adds another ceil(sqrt(m))/S. With norm bounds nv,ny,nz this yields

    e = et + nv er + ev + c[nz(ny er + ey + ep)+ez] + ev.

Here ev=ez=ceil(sqrt(m))/S and ey=ceil(sqrt(960))/S. Use the independently admitted pole/constant input errors of R5.6l. The even constant scales the raw residual by a0, and its cross error is ahi*e + ea*||h_raw|| + ev. Since the saved cross column is floor(a0_integer*h_raw/S) and a0_integer>S, this map is injective on integers. Recover h_raw uniquely from each retained cross entry by directed ceiling, and verify the forward mapping. The norm is recomputed exactly from its recovered coordinates. Add the even last pole entry's directed scalar error and recompute the projection-error ledger from the retained pg vector, coefficient and gnorm brackets.

The audit is limited to the reconstructed Z norm and arithmetic consistency of action allowances. V and Y norms, and the dense actions of V/Y/Z on the pairing vectors, remain inherited; a matching scalar allowance does not certify those contractions independently. Original signed Weil normalization, remaining dynamic and metric lineage, exceptional-sector reduction to 202, and Lean remain open. Standing conditional index <=202 unchanged.
