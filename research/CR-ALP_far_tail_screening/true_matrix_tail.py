import pickle,sys
from fractions import Fraction as F
import numpy as np, scipy.linalg as sl
exec(open('/tmp/scr/an.py').read().split("r=json.load")[0].replace("print('cap'","(lambda *a:None)('cap'"))
T=10**40
for k in ('1','2'):
    d=pickle.load(open(f'/tmp/scr/aq2.{k}.pkl','rb'))
    PG=d['PG'];W=np.array([round(x*10**40) for x in d['w']],dtype=object)
    BW=np.array(d['BW'],dtype=object);BG=d['BG'];H=d['Hlo'];n=len(W)
    A=BW@H@BW.T
    Af=np.array([[float(F(int(A[i,j]),T*BG*BG)) for j in range(n)] for i in range(n)])
    rows=d['rows']
    Z=np.array([[int(m)*int(W[l]) for l,m in enumerate(r[1])] for r in rows],dtype=object)@BW.T
    js=[r[0] for r in rows]
    scale=PG*10**40*BG
    Zf=np.array([[float(F(int(v),scale)) for v in row] for row in Z])
    L=np.linalg.cholesky(Af)
    Y=sl.solve_triangular(L,Zf.T,lower=True).T
    jsa=np.array(js)
    pw=np.array([1/(D(j)-2.625) for j in js])
    def lam(G): return sl.eigvalsh(G)[-1]
    far=Y[jsa>4096]; Gfar=far.T@far      # proxy for the mass beyond 8192
    print('sector',k,'smallest eig of whitened H',round(float(sl.eigvalsh(Af)[0]),4),'mass beyond 8192 proxy, relative',round(float(lam(Gfar)/(last-2.625)),5))
    for J in (1536,1664,1792,2048):
        P=Y[jsa<=J]; Gp=(P.T*pw[jsa<=J])@P
        R=Y[jsa>J]; Gt=(R.T@R+Gfar)/(mins[J+1]-2.625)
        pre=float(lam(Gp)) if len(P) else 0.0
        print('  J %5d  prefix %.4f  true tail %.4f  rho(true tail) %.4f'%(J,pre,lam(Gt),lam(Gp+Gt) if len(P) else lam(Gt)))
