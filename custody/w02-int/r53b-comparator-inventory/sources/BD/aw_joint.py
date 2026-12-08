#!/usr/bin/env python3
"""AW: joint low/high deficit certificate; AV high certificate imported.
Uses exact integer dots under AR's ordinary binary64 arithmetic model.
No new large surplus inverse is solved. Positive source corrections remain intact.
"""
from pathlib import Path
exec(Path('as_whiten.py').read_text().split('counts=[]\nimport sys')[0])
from scipy.linalg import eigh
import re
S=2**25
DLOW=10**8
low=np.load('aw_low_bounds.npz')['d']; assert len(low)==1024
assert W==DLOW
# H_s >= I/24 and M_H <= 10 I, so ||H_s^-1 C_H*||^2 <= 24*10 < 16^2.
assert 24*10<16**2

def ceilroot(v):
    assert v>=0
    q=isqrt(v);return q+(q*q<v)

def cross(j,w,k,b,p):
    out=np.empty((len(j),len(k)),dtype=np.int64)
    rr=np.zeros(len(j),dtype=np.int64);cc=0
    for l in range(0,len(k),256):
        M,r,c=cross_interval(j,w,k[l:l+256],b[l:l+256],p)
        assert int(rr.max())+int(r.max())<2**63
        out[:,l:l+M.shape[1]]=M;rr+=r;cc=max(cc,c)
    return out,F(ceilroot(int(rr.max())*cc),S)

# For exact integer result dot at S*U, use induced row/column norm.
def projected_bound(Q,A,err,delta,U):
    dot=exact_dot(Q.T,A)
    v=F(norm_bound(dot),U*S)+(1+delta)*err
    return v/(1-delta)

for p in (0,1):
    h=z[f'j{p}'];b=z[f'b{p}'];k=a[f'j{p}'];al=a[f'a{p}']
    assert np.all(h>=1024) and np.all(k>=1024) and np.all(h%2==p) and np.all(k%2==p)
    assert np.all(b>0) and np.all(b<10*W) and np.all(al>0) and np.all(24*al<23*W)
    j=np.arange(1 if p else 2,1024,2,dtype=np.int64)
    w=W-2*low[j];j=j[w>0];w=W-2*low[j]
    assert len(j)==452 and np.all(w>0) and np.all(w<50*W)
    M,eta=interval_matrix(j,w,p)
    X,ex=cross(j,w,h,b,p);Y,ey=cross(j,w,k,al,p)
    # Restore all independently certified low positive surplus frequencies.
    pl=np.arange(1 if p else 2,1024,2,dtype=np.int64);pl=pl[2*low[pl]>W]
    ap=np.array([(int(2*low[i])-W)*W//int(2*low[i]) for i in pl],dtype=np.int64)
    keep=ap>0;pl=pl[keep];ap=ap[keep]
    assert len(pl)==[59,60][p] and np.all(ap<W)
    Z,ez=cross(j,w,pl,ap,p)  # T_L* R_low
    Xs,esx=cross(pl,ap,h,b,p);Ys,esy=cross(pl,ap,k,al,p)
    # Exact signed product floors. ||Z||<8, ||Xs||<4, ||Ys||<=1 from Parseval.
    assert int(w.max())<50*W and 50<64
    M-=exact_dot(Z,Z.T)//S
    eta+=ez*(16+ez)+F(len(j),S)
    X-=exact_dot(Z,Xs)//S
    ex+=4*ez+(8+ez)*esx+F(ceilroot(len(j)*len(h)),S)
    Y-=exact_dot(Z,Ys)//S
    ey+=ez+(8+ez)*esy+F(ceilroot(len(j)*len(k)),S)
    assert np.array_equal(M,M.T)
    print('AW matrices',p,'low count',len(j),'low surplus',len(pl),'norm errors',eta,ex,ey,flush=True)
    # Propose a subspace after removing leading signed coupling directions.
    xf=X.astype(float)/S;yf=Y.astype(float)/S;mf=M.astype(float)/S
    _,U0=eigh(xf@xf.T+100*(yf@yf.T),check_finite=False)
    V0=U0[:,:len(j)-15]
    ev,V=eigh(V0.T@mf@V0,check_finite=False)
    V=V0@V[:,ev<=.98];n=V.shape[1]
    U=2**23;Q=np.rint(U*V).astype(np.int64);del V,xf,yf,mf
    G=exact_dot(Q.T,Q);G.flat[::n+1]-=U*U
    delta=F(norm_bound(G),U*U);assert delta<1
    # Enclose compressed low Gram: floor first product then second exact dot.
    A=exact_dot(M,Q);A=A//S
    B=exact_dot(Q.T,A)
    lowerr=(1+delta)*F(ceilroot(len(j)*n),U)
    beta=(F(norm_bound(B),U*U)+lowerr+(1+delta)*eta)/(1-delta)
    bx=projected_bound(Q,X,ex,delta,U);by=projected_bound(Q,Y,ey,delta,U)
    gamma=bx+16*by
    # Import the stricter AV parity beta enclosures; use common .997 target.
    target=F(997,1000);high=F([996,992][p],1000)
    tag=['even','odd'][p]
    assert Path(f'av_{tag}.exit').read_text().strip()=='0'
    log=Path(f'av_{tag}.log').read_text()
    m=re.search(r'AV beta (\d+/\d+)',log);assert m and F(m.group(1))<high
    m=re.search(rf'AV PASS parity {p} absorbed dimension (\d+) constraints (\d+)',log);assert m
    nh,ch=map(int,m.groups());assert ch==len(h)-nh+512
    old=ch-len(pl);assert old==[949,958][p]
    assert beta<target and gamma**2<(target-high)*(target-beta),(p,float(beta),float(gamma))
    print('AW exact delta',delta,'beta',beta,'cross X',bx,'cross Y',by,'gamma',gamma,flush=True)
    print('AW diagnostics',p,n,float(beta),float(gamma),'mixed-square',float(gamma**2),'budget',float((target-high)*(target-beta)),flush=True)
    print('AW PASS parity',p,'absorbed new low dimensions',n,'remaining constraints',(old-n),flush=True)
