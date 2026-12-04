"""W02-R2.1 pole-only shifted receiver. Conditional BK/BS metric.
Preflight authenticates the frozen inputs and tests the actual evaluator on a
small grid. --pilot evaluates new moment rows only; no CG or energy replay.
"""
import argparse, hashlib, io, json, sys
from fractions import Fraction as F
from math import factorial, isqrt
from pathlib import Path
import numpy as np

RECEIVER="834d894be2bdac4bf7851d18862b203e7b234a68b6116f7d7d00a9c781929dac"
RESPONSE="a065d42213b78847ee4dd7cc229fb08a809e6ddf598551dd2d2d31fd21263454"
COMPARISON="22de4a0d48fa2d6a0899bbdd97189bd9d0b64c003334fbcb0d69222ab55367e6"
PRIMITIVE="11f2e6aadec7f1997366b50a081bd49e80a4f368b478c41bbec740d629190efa"
RESULT="95f50f4db4e95d8f65d9dc86571779eef91c6e00dde20e6ede94ca870e8c9f86"
def sha(b): return hashlib.sha256(b).hexdigest()
def read(p,h):
    b=p.read_bytes(); assert sha(b)==h,str(p); return b
def load(b):
    with np.load(io.BytesIO(b),allow_pickle=False) as z:
        return {k:z[k] for k in z.files}
def obj(x): return np.vectorize(int,otypes=[object])(x)
def frac(x): return np.vectorize(lambda y:F(str(y)),otypes=[object])(x)
def ceildiv(x,d): return -((-x)//d)
def serialize(x): return np.array(x,dtype=str)
def exp_pos(x):
    assert 0<=x<=1
    z=sum((x**k/F(factorial(k)) for k in range(100)),F(0))
    return I(z,z+2*x**100/F(factorial(100)))
def overlaps(x,y):
    return x.l<=y.h and y.l<=x.h
def row_dot(boxes,coeff,scale):
    """Each box is an interval in the original D grid. Exact signed dot."""
    assert len(boxes)==len(coeff) and scale>0
    lo=np.array([b.l for b in boxes],object)
    hi=np.array([b.h for b in boxes],object)
    mid=(lo+hi)//2; rad=np.maximum(mid-lo,hi-mid)
    a=obj(coeff); center=mid@a; err=rad@abs(a)
    return [I(int(x-e)//scale,ceildiv(int(x+e),scale),True)
            for x,e in zip(center,err)]
def addrows(a,b): return [x+y for x,y in zip(a,b)]
def sine_g(j):
    """Exact physical <sinh(x/2),sin(j*pi*x/8)/2>, j>0."""
    assert j>0
    rt=sqrtint(2)/2
    s=[I(0),rt,I(1),rt,I(0),-rt,I(-1),-rt][j%8]
    q=[I(1),rt,I(0),-rt,I(-1),-rt,I(0),rt][j%8]
    w=j*pi/8
    return (cosh1*s/2-w*sinh1*q)/(F(1,4)+w*w)
def centered(x,G):
    lo=x.l*G//D; hi=ceildiv(x.h*G,D); m=(lo+hi)//2
    return m,F(max(m-lo,hi-m),G)
def sine_cells(nc,labels,coeff):
    """Directed cell means on I of sum c_j sin(j*pi*x/8)/2.
    Exact integer FFT on doubled circle, with original labels in phase/sinc.
    Uses one column only. All stage errors bounded independently of FFT values.
    """
    N=4*nc; assert N>=16 and N&(N-1)==0
    G=10**45; assert 4*N<G
    A=np.zeros(N,object); B=A.copy(); ein=F(0)
    for j,z in zip(labels,coeff):
        j=int(j); assert j>0
        theta=j*pi/N; s=trig(theta,1); q=trig(theta,0)
        phase=[(q,s),(s,-q),(-q,-s),(-s,q)][j%4]
        sc=s/theta
        a,ea=centered(z*phase[0]*sc/2,G)
        b,eb=centered(z*phase[1]*sc/2,G)
        A[j%N]+=a; B[j%N]+=b; ein+=ea+eb
    # Roots exp(2*pi*i*k/N); Euclidean error <= 8N/G.
    # Initial error <= 2/G. Recurrence e' <= (1+2/G)e+4/G;
    # (1+2/G)^N <= 2 because 4N<G.
    cr,ce=centered(trig(2*pi/N,0),G)
    ci,ie=centered(trig(2*pi/N,1),G)
    assert ce+ie<=F(2,G)
    tau=F(8*N,G)
    wr=np.empty(N//2,object); wi=wr.copy()
    x,y=G,0
    for k in range(N//2):
        wr[k]=x; wi[k]=y
        x,y=(x*cr-y*ci)//G,(x*ci+y*cr)//G
    assert abs(x+G)+abs(y)<=2*tau*G
    S=F(sum(abs(int(x))+abs(int(y)) for x,y in zip(A,B)),G)
    # Any exact partial transform of the centered input is <= S in norm.
    rev=np.zeros(N,np.int64); ix=np.arange(N,dtype=np.int64)
    for _ in range(N.bit_length()-1):
        rev=(rev<<1)|(ix&1); ix=ix>>1
    assert np.array_equal(rev[rev],np.arange(N))
    A=A[rev].copy(); B=B[rev].copy()
    e=F(0); m=1
    while m<N:
        ar=A.reshape(-1,2*m); ai=B.reshape(-1,2*m)
        a=ar[:,:m].copy(); b=ai[:,:m].copy()
        u=ar[:,m:].copy(); v=ai[:,m:].copy()
        idx=np.arange(m)*(N//(2*m))
        c=(u*wr[idx]-v*wi[idx])//G
        d=(u*wi[idx]+v*wr[idx])//G
        ar[:,:m]=a+c; ai[:,:m]=b+d
        ar[:,m:]=a-c; ai[:,m:]=b-d
        # Euclidean error: one rounded butterfly product, no rounded sum.
        e=(2+tau)*e+tau*S+F(2,G)
        m*=2
    radius=e+ein
    h=F(4,nc)
    out=[I(F(int(y),G)-radius,F(int(y),G)+radius)
         for y in B[N//8:N//8+nc]]
    # Analytic integral controls at every small cell and selected real cells.
    spots=range(nc) if nc<=32 else (0,1,17,nc//2,nc-2,nc-1)
    for i in spots:
        x0=-2+i*h; x1=x0+h
        direct=I(0)
        for j,z in zip(labels,coeff):
            w=int(j)*pi/8
            direct+=z*(trig(w*x0,0)-trig(w*x1,0))/(2*w*h)
        assert overlaps(out[i],direct),("cell",i)
    return out,radius
def g_and_arithmetic(nc):
    """Exact cell integrals of g and (I+B)g. No physical wrapping.
    Full cells use two range coefficients; at each shift boundary integrate
    the clipped partial cell separately. All endpoints are directed.
    """
    h=F(4,nc); step=exp_pos(h/2)
    ep=[1/exp1]; em=[exp1]
    for i in range(nc):
        ep.append(ep[-1]*step); em.append(em[-1]/step)
    gp=[(ep[i+1]+em[i+1])-(ep[i]+em[i]) for i in range(nc)]
    cp=[(ep[i+1]-em[i+1])-(ep[i]-em[i]) for i in range(nc)]
    # gp=integral sinh(x/2), cp=integral cosh(x/2).
    changes={}; partial={}
    def event(i,a,b):
        x,y=changes.get(i,(I(0),I(0)))
        changes[i]=(x+a,y+b)
    pp={}
    for p in range(2,55):
        if all(p%q for q in range(2,isqrt(p)+1)):
            k=p
            while k<=54: pp[k]=p; k*=p
    assert len(pp)==24
    shift_records=[]
    for n,p in pp.items():
        s=logi(I(n)); root=sqrtint(n); wt=-F(6,5)*logi(I(p))/root
        for sign in (1,-1):
            a=s*sign
            e=root if sign==1 else 1/root; inv=1/e
            ca=(e+inv)/2; sa=(e-inv)/2
            z=(4-a)/h if sign==1 else -a/h
            k=z.l//D; assert z.h//D==k and 0<=k<nc
            assert k*D<z.l and z.h<(k+1)*D
            first,last=(0,k) if sign==1 else (k+1,nc)
            event(first,wt*ca,wt*sa);event(last,-wt*ca,-wt*sa)
            def cshift(i): return (ep[i]*e+em[i]*inv)/2
            value=2*(cosh1-cshift(k)) if sign==1 else 2*(cshift(k+1)-cosh1)
            partial[k]=partial.get(k,I(0))+wt*value
            shift_records.append((sign,n,k))
    a=I(1+F(6,5)*F(399,50)); b=I(0); out=[]
    for i in range(nc):
        x,y=changes.get(i,(I(0),I(0)));a+=x;b+=y
        out.append(a*gp[i]+b*cp[i]+partial.get(i,I(0)))
    # Both g and (I+B)g are odd. Check zero mass and reflected cells.
    assert sum(gp,I(0)).l<=0<=sum(gp,I(0)).h
    assert sum(out,I(0)).l<=0<=sum(out,I(0)).h
    assert len(shift_records)==48
    for i in range(nc) if nc<=32 else (0,1,17,nc//2,nc-1):
        assert overlaps(gp[i],-gp[nc-1-i])
        assert overlaps(out[i],-out[nc-1-i])
        # Independently use actual clipped interval endpoints for every shift.
        x0=I(-2+i*h); x1=I(-2+(i+1)*h)
        direct=I(1+F(6,5)*F(399,50))*gp[i]
        for n,p in pp.items():
            root=sqrtint(n);wt=-F(6,5)*logi(I(p))/root
            for sign in (1,-1):
                s=sign*logi(I(n));left=x0+s;right=x1+s
                if right.h<=-2*D or left.l>=2*D: continue
                assert right.l>-2*D and left.h<2*D
                l=max(left.l,-2*D);lh=max(left.h,-2*D)
                r=min(right.l,2*D);rh=min(right.h,2*D)
                def cosh_interval(x):
                    # cosh(x/2) even; exact Taylor positive series on [-2,2].
                    t=x/2;t2=t*t
                    # t*t interval may contain negative values if crossing 0;
                    # use absolute upper bound for a uniform remainder.
                    assert t.absmax()<=D
                    q=I(1);v=q
                    for j in range(1,65):q=q*t2/((2*j-1)*(2*j));v+=q
                    return v.widen(I(F(2,factorial(130))).h)
                direct+=wt*2*(cosh_interval(I(r,rh,True))-cosh_interval(I(l,lh,True)))
        assert overlaps(direct,out[i]),("shift",i)
    return gp,out,shift_records
def best_lower(A):
    """Max integer k>=0 with A-kI strictly SPD, exact Bareiss."""
    n=len(A); assert np.array_equal(A,A.T)
    def pos(k):
        B=[[int(A[i,j])-(k if i==j else 0) for j in range(n)] for i in range(n)]
        prev=1
        for m in range(n):
            p=B[m][m]
            if p<=0:return False
            for i in range(m+1,n):
                for j in range(m+1,n):
                    x=p*B[i][j]-B[i][m]*B[m][j]
                    q,rem=divmod(x,prev);assert not rem;B[i][j]=q
            prev=p
        return True
    if not pos(0):return None
    lo,hi=0,min(int(A[i,i]) for i in range(n))
    while hi-lo>1:
        k=(lo+hi)//2
        if pos(k):lo=k
        else:hi=k
    return lo
def tests():
    # High labels, collisions and reflections; direct analytic cell integrals
    # in sine_cells are evaluated at every cell for this synthetic control.
    nc=8;N=4*nc
    z,e=sine_cells(nc,[1,N+1,2*N+1,N-1,N,3*N+2],
                   [I(q) for q in (2,-3,4,5,-2,7)])
    assert e<F(1,10**30)
    gp,mg,sh=g_and_arithmetic(nc)
    assert len(sh)==48
    C=np.array([[2,-1],[-1,3],[4,5],[1,2],[2,1],[5,4],[3,-1],[-1,2]],object)
    a=row_dot(gp,C,7)
    for k in range(2):
        assert overlaps(a[k],sum((g*F(int(c),7) for g,c in zip(gp,C[:,k])),I(0)))
    for j in (1,2,3,7,8,31,65,2204993):
        w=j*pi/8
        assert overlaps(sine_g(j),(cosh1*trig(2*w,1)/2-w*sinh1*trig(2*w,0))/(F(1,4)+w*w))
    assert best_lower(np.array([[5,1],[1,5]],object))==3
    assert best_lower(np.array([[0,1],[1,0]],object)) is None
    print("PASS small-grid aliased sine cells, all 48 clipped shifts, exact row contraction and Bareiss",flush=True)
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--receiver",type=Path,required=True)
    ap.add_argument("--recovered",type=Path,required=True)
    ap.add_argument("--out",type=Path,required=True)
    ap.add_argument("--pilot",action="store_true")
    a=ap.parse_args(); a.out.mkdir(parents=True,exist_ok=True)
    def save(d): (a.out/"result.json").write_text(json.dumps(d,indent=2)+"\n")
    state={"status":"INCOMPLETE","mode":"pilot" if a.pilot else "preflight",
           "scope":"conditional BK/BS; no new rank or source admission"}
    save(state)
    try:
        rb=read(a.receiver/"receiver.npz",RECEIVER); v=load(rb)
        receipt=json.loads(read(a.recovered/"result.json",RESULT))
        assert receipt["status"]=="PASS" and receipt["comparison"]["lower"]=="143829187/100000000000000"
        cb=read(a.recovered/"comparison.npz",COMPARISON); comp=load(cb)
        source=read(a.recovered/"bn_energy.py",PRIMITIVE)
        # Use the immutable recovery receipt for per-part SHA and also the
        # independently pinned whole response digest; no trust in part names.
        rec=json.loads((a.recovered/"recovery.json").read_text())
        parts=rec["response"]["parts"];assert len(parts)==11
        blocks=[]
        for i,p in enumerate(parts):
            name=f"inverse-proposal.part{i:03d}"
            assert p["name"]==name
            x=read(a.recovered/name,p["sha256"]);assert len(x)==p["bytes"];blocks.append(x)
        blob=b"".join(blocks);assert len(blob)==21052492 and sha(blob)==RESPONSE
        step=load(blob);U=step["step"];nc=int(step["cells"]);us=int(step["step_scale"])
        assert nc==131072 and U.shape==(nc,32) and U.dtype==np.int64 and us==10**12
        ms=v["ms"];j=v["trig_indices"];rj=v["surplus_indices"];alpha=v["surplus_weights"]
        assert np.array_equal(ms,np.arange(1,65536,2))
        assert v["neumann"].shape==(32768,32) and v["trig_center"].shape==(5143,32)
        assert len(j)==5143 and len(rj)==1882 and len(alpha)==1882
        assert all(int(x)>0 and int(x)%2 for x in np.r_[j,rj])
        assert len(set(map(int,np.r_[j,rj])))==7025 and all(0<int(x)<10**8 for x in alpha)
        assert v["pole_coeff"].shape==(1,32)
        assert int(v["neumann_scale"])==10**18 and int(v["trig_scale"])==10**50
        assert int(v["pole_scale"])>0
        mu=F(str(v["mu"]));delta=F(str(v["delta"]));t=F(str(v["t"]))
        assert mu==F(53,10000) and delta>0 and t>0
        c=1+delta*(1+1/t);d=delta*(1+t)
        H=frac(comp["H"]); E=frac(v["E"]);pen=frac(v["penalty"]);er=F(str(v["energy_error"]))
        assert H.shape==(32,32) and np.array_equal(H,H.T)
        assert np.array_equal(H,frac(comp["Fup"])+c*frac(comp["Gr"])+d*frac(comp["Gu"]))
        eye=np.eye(32,dtype=object);L=E-pen-H/mu-er*eye
        assert np.array_equal(L,frac(comp["L"]))
        scale=int(comp["scale"]);assert scale==10**14
        floor=lambda A: np.vectorize(lambda x:int(x*scale//1),otypes=[object])(A)-32*eye
        old=floor(L);assert np.array_equal(old,obj(comp["integer_comparison"]))
        old_lower=F(str(comp["lower"]));assert old_lower==F(143829187,10**14)
        assert 0<=F(str(comp["Q_gram_defect"]))<1
        # Run the original independent terminal arithmetic replay as well.
        from continuous_inverse_acceptance import replay
        replay(a.receiver/"receiver.npz",a.recovered/"comparison.npz",a.recovered/"result.json")
        # Only the pinned primitive supplies interval arithmetic. No binary
        # floating point used for moment bounds or sign acceptance.
        sys.path.insert(0,str(a.recovered.resolve()))
        global I,D,pi,trig,logi,sqrtint,exp1,cosh1,sinh1
        from bn_energy import I,D,pi,trig,logi,sqrtint
        exp1=exp_pos(F(1));cosh1=(exp1+1/exp1)/2;sinh1=(exp1-1/exp1)/2
        tests()
        state.update(status="PASS_PREFLIGHT",inputs={"receiver":RECEIVER,"response":RESPONSE,"comparison":COMPARISON,"primitive":PRIMITIVE},
                     cells=nc,columns=32,shift_count=48,surplus_count=1882,
                     old_lower=str(old_lower),production_evaluated=False)
        save(state)
        if not a.pilot:return
        # The exact frozen representative, not the historical approximate SVD.
        rt=sqrtint(2)
        ng=[sine_g(2*int(k))*rt*(-1 if ((int(k)+1)//2)%2 else 1) for k in ms]
        tg=[sine_g(int(k)) for k in j]
        gg=2*sinh1*cosh1-2;assert 0<gg.l<=gg.h<2*D
        GV=addrows(row_dot(ng,v["neumann"],int(v["neumann_scale"])),
                   row_dot(tg,v["trig_center"],int(v["trig_scale"])))
        GV=addrows(GV,row_dot([gg],v["pole_coeff"],int(v["pole_scale"])))
        print("directed frozen g*V complete",flush=True)
        gp,mg,sh=g_and_arithmetic(nc); GU=row_dot(gp,U,us)
        print("directed g and clipped prime shift cells complete",flush=True)
        coeff=[F(int(w),10**8-int(w))*sine_g(int(k)) for k,w in zip(rj,alpha)]
        su,fft_radius=sine_cells(nc,rj,coeff);h=F(4,nc)
        mg=[x+h*y for x,y in zip(mg,su)]
        GMU=row_dot(mg,U,us)
        W=[u+c*(v-m) for u,v,m in zip(GU,GV,GMU)]
        mid=np.array([F((x.l+x.h)//2,D) for x in W],object).reshape(1,32)
        e=sum((F(max((x.l+x.h)//2-x.l,x.h-(x.l+x.h)//2),D) for x in W),F(0))
        gup=F(gg.h,D)
        grid=10**30
        T=np.vectorize(lambda x:F(int(x*grid//1),grid),otypes=[object])(-mid/(c*gup))
        ell=sum(abs(x) for x in T.flat)
        correction=mid.T@T+T.T@mid+c*gup*(T.T@T)+2*ell*e*eye
        Hnew=H+correction
        Lnew=E-pen-Hnew/mu-er*eye;new=floor(Lnew)
        old_best=best_lower(old);new_best=best_lower(new)
        assert old_best is not None and F(old_best,scale)>=old_lower
        # Persist literal moment boxes, rational shift, unchanged and new matrices.
        p=a.out/"pole-comparison.npz"
        np.savez_compressed(p,Wlo=serialize([F(x.l,D) for x in W]),Whi=serialize([F(x.h,D) for x in W]),
            GVlo=serialize([F(x.l,D) for x in GV]),GVhi=serialize([F(x.h,D) for x in GV]),
            GUlo=serialize([F(x.l,D) for x in GU]),GUhi=serialize([F(x.h,D) for x in GU]),
            GMUlo=serialize([F(x.l,D) for x in GMU]),GMUhi=serialize([F(x.h,D) for x in GMU]),
            W0=serialize(mid),shift=serialize(T),e=str(e),ell=str(ell),gup=str(gup),c=str(c),
            correction=serialize(correction),Hnew=serialize(Hnew),Lnew=serialize(Lnew),
            old_integer=serialize(old),new_integer=serialize(new),scale=str(scale))
        state.update(status="PASS_PILOT",production_evaluated=True,
                     old_best=str(F(old_best,scale)),
                     new_best=None if new_best is None else str(F(new_best,scale)),
                     improved=new_best is not None and new_best>old_best,
                     fft_radius=str(fft_radius),moment_radius=str(e),
                     comparison_sha256=sha(p.read_bytes()),
                     disposition="matched margin only; independent replay pending; index unchanged")
        save(state);print(state["old_best"],state["new_best"],flush=True)
    except Exception as ex:
        state.update(status="FAILED",error=repr(ex));save(state);raise
if __name__=="__main__":main()
