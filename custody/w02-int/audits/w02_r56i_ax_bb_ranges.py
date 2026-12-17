"""R5.6i: scalar interval-width and fixed-width range review for AX/BB.
Conditional on the explicit trigonometric and source-operator identities in
derivation.md; does not rebuild any metric or certify the original Weil form.
All arithmetic in this checker is Python arbitrary-precision integer.
"""
import hashlib,json,sys
from pathlib import Path
base=Path('custody/w02-int');out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
r={'status':'INCOMPLETE','scope':'AX/BB local scalar range and interval-width contracts under stated analytic premises','promotion':'WITHHELD','standing_conditional_index':202}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
def ceil(a,b):return -((-a)//b)
G=10**9;T=2**63;S=2**25;P=G+4;R=2048
def safe(x):assert 0<=x<T,x;return x
# Bound (absolute endpoint, interval width) on a G-grid.
def add(a,b):return (safe(a[0]+b[0]),safe(a[1]+b[1]))
def div(a,k):return (ceil(a[0],k),ceil(a[1],k)+2)
def mul(a,b):return (ceil(a[0]*b[0],G),ceil(a[0]*b[1]+b[0]*a[1],G)+2)
def scale(a,k,h):return (ceil(a[0]*k,h),ceil(a[1]*k,h)+2)
save()
try:
    h=json.loads((base/'r56h-guarded-witness-admission/result.json').read_text())
    assert h['status']=='PASS_GUARDED_WITNESS_ADMISSION_AND_SCALAR_RECOMPOSITION'
    f=json.loads((base/'r56f-ax-proposal-census/result.json').read_text())
    assert f['status']=='PASS_AX_SCALAR_PREMISES_AND_PROPOSAL_CENSUS_WITH_OPEN_LAMBDA'
    src=base/'r53b-comparator-inventory/sources/BD'
    pins={'ax_arithmetic.py':'7e76c90ec87334199a05cc2be14c8122ee1a0bc63096091d4b54aa2d2190ccb0','bb_metric.py':'374950fd6d9c13b3e4781e1f3ddf8abdd5998781ee5be9664a35520c2ed3814a','aq_scan.py':'3fb25ac434407a7b93d5c64117ca96ac8b9e916498e420ad1c517656778e1aad','am_prime.py':'69e634c770c40f4182294db823954795e50833374558582596b2cc5ab313d0e9'}
    for n,pin in pins.items():assert hashlib.sha256((src/n).read_bytes()).hexdigest()==pin
    r['source_sha256']=pins
    w=f['AX_scalar_premises']['weights']
    assert len(w)==24 and f['AX_scalar_premises']['phase_grid_abs_cap']==P
    assert len({x['n'] for x in w})==24
    for x in w:
        assert 0<=x['weight_lo']<=x['weight_hi']<G and x['weight_hi']-x['weight_lo']<=1
        assert 0<=x['length_lo']<=x['length_hi']<=4*G and x['length_hi']-x['length_lo']<=1
    # AX signed arithmetic, conservative denominator >=1.
    num=(4*P+8,16);kap=(636619773,1)
    safe(num[0]*kap[0]);term=div(mul(num,kap),1)
    phase=(P+4,8);length=(4*G,1)
    safe(phase[0]*length[0]);diag=div(mul(phase,length),4)
    prime=add((max(term[0],diag[0]),max(term[1],diag[1])),term)
    total=(0,0)
    for x in w:
        wt=(x['weight_hi'],x['weight_hi']-x['weight_lo'])
        safe(prime[0]*wt[0]);total=add(total,mul(prime,wt))
    overlap=add(add(div(kap,1),div(kap,1)),(G//2,0))
    safe(overlap[0]*399)
    slack=div(add(scale(overlap,399,50),total),4)
    # BB's AX cross-check uses exactly unit weights in both factors.
    # The code still encloses the roots by [G,G+1].
    unit=(G+1,1);ax=mul(mul(slack,unit),unit)
    assert max(slack[0],mul(slack,unit)[0],unit[0])<100*G
    safe(10201*G);safe((G-1)**2);safe(ax[0]*S)
    ax_scaled=scale(ax,S,G);mid,err=ax_scaled
    # Error per entry <= full directed width. Each row/column has <=2048 entries.
    errsum=safe(R*err)
    cross_rhs=safe((mid+errsum)*G)
    r['AX_unit_weight_cross']={'prime_sum_abs':total[0],'prime_sum_width':total[1],'slack_abs':slack[0],'slack_width':slack[1],'scaled_mid_abs':mid,'scaled_entry_width':err,'row_column_error_cap':errsum,'cross_rhs_abs':cross_rhs}
    # BB endpoint rational intervals are enclosed by the earlier integer log
    # intervals: x_+=2-log(n)=length-2; x_-=-x_+.
    endpoints=[(-2*G,-2*G,-1,1),(2*G,2*G,1,1)]
    for x in w:
        a,b=x['length_lo']-2*G,x['length_hi']-2*G
        endpoints.extend(((a,b,1,x['n']),(-b,-a,-1,x['n'])))
    endpoints.sort()
    assert all(a[1]<b[0] for a,b in zip(endpoints,endpoints[1:]))
    cells=[(b[0]-a[1],b[1]-a[0]) for a,b in zip(endpoints,endpoints[1:])]
    assert len(cells)==49 and all(0<lo<=hi<=4*G and hi-lo<=2 for lo,hi in cells)
    length_sum=sum(hi for lo,hi in cells);assert length_sum<=4*G+48
    # Endpoint phase values use an exclusive sine/cosine selector (even m);
    # subtractions have width <=16. 8/pi in [4kl,4ku], width <=4.
    ep=(P+4,8);ant=div(mul(add(ep,ep),(3*G,4)),1)
    primitive=(max(ant[0],4*G),max(ant[1],2))
    trig=div(add(primitive,primitive),2)
    assert trig[1]<=128
    # True integrals of elementary products have modulus <= cell length.
    # Containment implies endpoint bound <= length upper + interval width.
    # See derivation.md for the product-to-sum identities and zero mode.
    coeff=(997500000,0)
    for x in w:
        wt=mul((x['weight_hi'],x['weight_hi']-x['weight_lo']),(G//8,0))
        q=mul(wt,phase)
        coeff=add(coeff,add(q,q))
    outer=mul(coeff,coeff)
    assert max(coeff[0],outer[0],4*G+128,3*G)<64*G
    safe(4225*G);safe((G-1)**2)
    D=(0,0);Q=(0,0)
    for lo,hi in cells:
        integ=(hi+128,128)
        d=mul(coeff,integ);q=mul(outer,integ)
        D=add(D,mul(add(d,d),(G//2,0)))
        Q=add(Q,add(add(q,q),add(q,q)))
    # Each endpoint is within interval width of the exact entry. Restricted
    # normalized circular modes have norm <=1, and AM gives 0<=J0<=lambda/2.
    # Symmetrization only takes extrema of intervals enclosing the same entry.
    dtrue=399*G//100;qtrue=ceil(399**2*G,100**2)
    dcap=min(D[0],dtrue+D[1]);qcap=min(Q[0],qtrue+Q[1])
    assert max(dcap,qcap)<64*G
    d=(dcap,2*D[1]);q=(qcap,2*Q[1])
    kval=add(mul(d,(ceil(G,21),1)),mul(q,(ceil(8*G,35),1)))
    cross_lhs=safe(dcap*S)
    # D-K and aD-K (0<a<=1) Gershgorin reductions, row widths, abs.
    relative=safe(dcap+1+kval[0]);rows=safe(R*max(relative,2*kval[0],qcap,dcap))
    r['BB_metric']={'cells':len(cells),'endpoint_grid_intervals':endpoints,'cell_length_upper_sum':length_sum,'primitive_width':primitive[1],'product_integral_width':trig[1],'coefficient_abs':coeff[0],'coefficient_width':coeff[1],'outer_abs':outer[0],'raw_D_accum_abs':D[0],'raw_Q_accum_abs':Q[0],'raw_D_width':D[1],'raw_Q_width':Q[1],'D_abs_with_AM':dcap,'Q_abs_with_AM':qcap,'K_abs':kval[0],'row_reduction_abs_cap':rows,'AX_overlap_lhs_abs':cross_lhs,'AX_overlap_rhs_abs':cross_rhs}
    r['status']='PASS_CONDITIONAL_AX_BB_SCALAR_RANGE_CONTRACTS'
    r['remaining']=['independent review of source operator and variational identities, analytic premise attachment','historical full BB metric output lineage and uncovered dynamic acceptance paths','Lean and source/form lift/action-chain obligations']
    save()
except Exception as e:r.update(status='FAILED',error=repr(e));save();raise
