# Injected into the BI ridge auditor after computing its original upper comparator M.
# The trial residual is T-R(V-cYZ)-c J0 P Z. For r=T x + a0*1*y,
# the g-null inverse is bounded by the trial energy with the residual projected off g.
from pathlib import Path
p=int(os.environ['BJ_PARITY']);path=Path(os.environ['BJ_OUTPUT']);f=np.load(path/'pole.npz');U=2**21;c=F(8,35)
base=np.load('az_base.npz');nv=F(str(base['nv']));del base
ck=np.load('ba_solve_checkpoint.npz');Y=ck['Y'];ny=F(str(ck['ny']));del ck
V=np.load('az_V.npy',mmap_mode='r')
def vnorm(a):
    q=sum(int(x)**2 for x in a.ravel());return F(ceilroot(q),S)
def transpose_apply(A,b,den):
    out=np.empty(A.shape[1],np.int64)
    for l in range(0,len(out),256):
        # check exact binary64 dot range via inherited split_dot
        out[l:l+256]=(split_dot(A[:,l:l+256].T.astype(np.int64),b[:,None])//den).ravel()
    return out,F(ceilroot(len(out)),S)
def residual(kind):
    tv=f[kind+'T'];rv=f[kind+'R'];pv=f[kind+'P'];et=F(str(f[kind+'Terr']));er=F(str(f[kind+'Rerr']));ep=F(str(f[kind+'Perr']))
    vr,ev=transpose_apply(V,rv,U);yr,ey=transpose_apply(Y,rv,U)
    zr,ez=transpose_apply(Zi,yr-pv,Zs)
    assert int(np.max(abs(tv)))+int(np.max(abs(vr)))+8*int(np.max(abs(zr)))<2**63
    out=tv-vr+8*zr//35
    e=et+nv*er+ev+c*(nz*(ny*er+ey+ep)+ez)+F(ceilroot(m),S)
    print('BJ residual',kind,'norm',float(vnorm(out)),'error',e,float(e),flush=True)
    return out,e
pg,eg=residual('pole');extra={}
# Constant deficit restored with zero surplus/arithmetic trial columns.
if p==0:
    h,eh=residual('const');alo=F(str(f['a0lo']));ahi=F(str(f['a0hi']));a0=int(alo*S);ea=max(abs(F(a0,S)-alo),abs(F(a0,S)-ahi));eh=ahi*eh+ea*vnorm(h)+F(ceilroot(m),S)
    assert int(np.max(abs(h)))*a0<2**63
    h=h*a0//S
    slo=F(str(f['s0lo']));shi=F(str(f['s0hi']));s=int(slo*S);es=max(abs(F(s,S)-slo),abs(F(s,S)-shi));pg=np.r_[pg,s];eg+=es
    diag=F(str(f['b0']))/2;dd=int(diag*S)
    aug=np.empty((m+1,m+1),np.int64);aug[:m,:m]=M;aug[m,:m]=h;aug[:m,m]=h;aug[m,m]=dd;M=aug
    eta_fixed+=eh+abs(diag-F(dd,S));print('BJ constant cross error',eh,float(eh),'diagonal',diag,flush=True)
    extra['const_cross']=h.copy();extra['const_cross_error']=str(eh);extra['const_diag']=dd
    del aug,h
# Apply exact projection subtraction (approximate on grid, rigorous operator error).
glo=F(str(f['gnormlo']));ghi=F(str(f['gnormhi']));coef=F(int(S/ghi),S);co=int(coef*S);pg_norm=vnorm(pg)
assert co>=0 and coef<=1/ghi and int(np.max(abs(pg)))**2<2**63
for l in range(0,len(pg),256):
    q=pg[l:l+256,None]*pg[None,:]//S
    assert int(np.max(abs(q)))*co<2**63
    r=q*co//S
    assert int(np.max(abs(M[l:l+256])))+int(np.max(abs(r)))<2**63
    M[l:l+256]-=r
pe=coef*(2*pg_norm*eg+eg*eg)+(1/glo-coef)*(pg_norm+eg)**2+F(2*len(pg),S)
eta_fixed+=pe
print('BJ pole correction enclosure error',pe,float(pe),'total',float(eta_fixed),flush=True)
assert np.array_equal(M,M.T)
np.savez(path/f'pole_correction_{ridge}.npz',pg=pg,eg=str(eg),coef=str(coef),pe=str(pe),eta=str(eta_fixed),**extra)
del Y,V,f
