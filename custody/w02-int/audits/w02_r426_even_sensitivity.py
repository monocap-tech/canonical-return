"""R4.26 exact checkpoint sensitivity; distinguish valid reassembly from hypothetical refinement."""
import hashlib,json,sys
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import numpy as np
ev,old,out=map(Path,sys.argv[1:]);out.mkdir(parents=True,exist_ok=True)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p,h):
    assert sha(p)==h,p
    return np.load(p,allow_pickle=False)
def fr(a):return np.vectorize(lambda x:F(str(x)),otypes=[object])(a)
def rows(a):return max(sum(abs(x) for x in row) for row in a)
def sqrtup(x,g=10**35):
    q=isqrt(x.numerator*g*g//x.denominator)
    return F(q+(F(q*q,g*g)<x),g)
def eta0(A,B):
    return max(F(1,10**20),sqrtup(rows(B))/max(sqrtup(rows(A)),F(1,10**20)))
def young(A,B,eta):return (1+eta)*A+(1+1/eta)*B
def sym(A):return (A+A.T)/2
def ldl(A,lower=F(0)):
    B=A.copy()-lower*np.eye(len(A),dtype=object)
    for k in range(len(B)):
        p=B[k,k]
        if p<=0:return False
        for i in range(k+1,len(B)):
            for j in range(i,len(B)):
                B[j,i]=B[i,j]=B[j,i]-B[j,k]*B[i,k]/p
    return True
def diag(A):return float(np.linalg.eigvalsh(np.array(A,float))[0])
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
r={'status':'INCOMPLETE','scope':'exact reassembly under inherited continuous bounds; scaled residuals counterfactual only; no rank admission','conditional_index':203}
save()
try:
    p=old/'result.json';raw=p.read_bytes()
    assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()=='3d8a18daf7d87c0417b39609e76eb42520ff2763'
    rec=json.loads(raw);assert rec['status']=='PASS' and not rec['comparison']['exact_ldl_positive']
    assert rec['comparison']['output_sha256']=='94a1d7f4dfeff8efc1fc5d3e637c7b62e4428a13a53a46ddc1ff86a4a06f6dae'
    assert rec['assembly_checkpoint_sha256']=='19d99e6f774cbf7aed76c8962527bc69946d20fb4d35f68d543f8f176179def1'
    assert rec['residual_checkpoint_sha256']=='130d50f76b11d1c5280c159e1ffd1824b3362ed2bf7bb478e92024a78e6f418d'
    c=read(old/'comparison.npz',rec['comparison']['output_sha256'])
    a=read(old/'assembly-checkpoint.npz',rec['assembly_checkpoint_sha256'])
    rc=read(old/'residual-checkpoint.npz',rec['residual_checkpoint_sha256'])
    v=read(ev/'receiver.npz','bda3b374da5258668f4403f12729810332812c24f6275c691c4e6c1a76427e3d')
    n=5;I=np.eye(n,dtype=object)
    Gu,Gz,Gs,Gr,Fu=[fr(a[k]) for k in ('Gu','Gz','Gs','Gr','Fup')]
    for k in ('Gu','Gz','Gs','Gr','Fup'):assert np.array_equal(a[k],c[k])
    for k in ('Gu','Gz','Gs','Gr'):assert np.array_equal(a[k],rc[k])
    E,P,D=[fr(v[k]) for k in ('E','penalty','D')]
    mu,d,t,er=[F(str(v[k])) for k in ('mu','delta','t','energy_error')]
    assert mu==F(17,10000) and d==F(2,25) and t==F(1,8)
    assert np.array_equal(P,(1+1/d)*D/mu)
    eta=eta0(Gz,Gs)
    # Recover inflated mean Gram exactly, and verify against integer checkpoint.
    M=Gr-young(Gz,Gs,eta)
    pv=read(old/'averages-PV.npz',rec['averages_checkpoint']['files']['averages-PV.npz'])
    ps=read(old/'averages-PS.npz',rec['averages_checkpoint']['files']['averages-PS.npz'])
    R=int(rc['scale']);h=F(str(rc['cell_width']))
    assert R==int(pv['scale'])==int(ps['scale'])==10**12 and h==F(1,32768)
    PR=pv['values'].astype(object)-ps['values'].astype(object)-rc['Zbar'].astype(object)
    rawgram=fr(PR.T@PR)*h/(R*R)
    e=sum(F(str(rc[k])) for k in ('ePV','ePS','eZbar'))
    assert np.array_equal(M,rawgram+(2*sqrtup(rows(rawgram))*e+e*e)*I)
    assert np.array_equal(Fu,2*sym(fr(a['cross']))-sym(fr(a['mc']))+F(str(a['nu']))*(2*F(str(a['ePV']))+F(str(a['ePS']))+F(str(a['eZbar'])))*I)
    def mat(dd,tt,ee,ss=F(1),zz=F(1),mm=F(1)):
        g=mm*M+young(zz*Gz,ss*Gs,ee)
        H=Fu+(1+dd*(1+1/tt))*g+dd*(1+tt)*Gu
        return E-(1+1/dd)*D/mu-H/mu-er*I
    L=mat(d,t,eta)
    assert np.array_equal(L,fr(c['L'])) and not ldl(L)
    r.update(status='BASELINE_REPLAY_PASS',baseline=diag(L),eta=str(eta),norms={k:float(rows(z)) for k,z in [('mean_gram',M),('shift',Gz),('smooth',Gs),('residual',Gr)]})
    save()
    # Numeric search chooses candidates only; exact rational sign checks decide.
    e0=np.array(E-Fu/mu-er*I,float);df=np.array(D/mu,float);uf=np.array(Gu/mu,float)
    mf,zf,sf=[np.array(x/mu,float) for x in (M,Gz,Gs)]
    def screen(ss,zz,mm):
        best=(-float('inf'),None)
        center=float(eta0(Gz*zz,Gs*ss))
        for dd in (F(1,100),F(1,50),F(1,25),F(3,50),F(2,25),F(1,10),F(3,20),F(1,5),F(3,10),F(1,2)):
            for tt in (F(1,32),F(1,16),F(1,8),F(1,4),F(1,2),F(1),F(2),F(4)):
                for mul in (F(1,8),F(1,4),F(1,2),F(1),F(2),F(4),F(8)):
                    ee=eta0(Gz*zz,Gs*ss)*mul
                    x=e0-(1+1/float(dd))*df-(1+float(dd)*(1+1/float(tt)))*(float(mm)*mf+(1+float(ee))*float(zz)*zf+(1+1/float(ee))*float(ss)*sf)-float(dd)*(1+float(tt))*uf
                    score=float(np.linalg.eigvalsh(x)[0])
                    if score>best[0]:best=(score,(dd,tt,ee))
        dd,tt,ee=best[1];A=mat(dd,tt,ee,ss,zz,mm)
        return {'smooth_factor':str(ss),'shift_factor':str(zz),'mean_factor':str(mm),'delta':str(dd),'t':str(tt),'eta':str(ee),'diagnostic_min':diag(A),'exact_positive':ldl(A),'scope':'valid inherited bound' if ss==zz==mm==1 else 'counterfactual only'},A
    scenarios=[(F(1),F(1),F(1)),(F(1,4),F(1),F(1)),(F(1,16),F(1),F(1)),(F(1),F(1,4),F(1)),(F(1,4),F(1,2),F(1)),(F(1,4),F(1,4),F(1)),(F(1,16),F(1,4),F(1)),(F(1,64),F(1),F(1))]
    results=[]
    for ss,zz,mm in scenarios:
        z,A=screen(ss,zz,mm);results.append(z)
        if ss==zz==mm==1:
            actual=A
        print(json.dumps(z),flush=True)
    # Fixed-parameter bisection along smooth bound, retaining original mean and shift.
    lo=F(0);hi=F(1)
    def fixed(ss):
        ee=eta0(Gz,ss*Gs)
        return mat(d,t,ee,ss)
    if ldl(fixed(lo)):
        for _ in range(16):
            mid=(lo+hi)/2
            if ldl(fixed(mid)):lo=mid
            else:hi=mid
        threshold={'positive_factor':str(lo),'nonpositive_factor':str(hi),'scope':'counterfactual, original delta and t; Young eta retuned'}
    else:threshold={'scope':'even zero smooth allowance insufficient at original delta,t'}
    dst=out/'sensitivity.npz'
    np.savez_compressed(dst,mean=np.array(M,str),shift=np.array(Gz,str),smooth=np.array(Gs,str),baseline=np.array(L,str),retuned=np.array(actual,str))
    r.update(status='PASS_SENSITIVITY',scenarios=results,fixed_smooth_threshold=threshold,output_sha256=sha(dst),disposition='audit actual retuned bound before admission' if results[0]['exact_positive'] else 'refine continuous producer only if counterfactual budget supports it')
    save()
except Exception as exc:
    import traceback
    r.update(last_status=r['status'],status='FAILED',error=repr(exc),traceback=traceback.format_exc());save();raise
