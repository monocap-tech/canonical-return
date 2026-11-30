import os,sys,math
os.environ.update(P_D='70',P_M='24',P_SHIFT='128')
sys.path.insert(0,'/tmp/scr/tree/src/audits')
import numpy as np
from scipy.special import psi
from scipy.integrate import quad
import cr_alp_123ap3_high_precision_replay as R
R.J=600
g=R.namespace(); S=g['S']
f=lambda x:(x.l+x.h)/(2*S)
a=1.1
W={n:math.log(p)/math.sqrt(n) for n,p in zip((2,3,4,5,7,8,9),(2,3,2,5,7,2,3))}
v=lambda j:math.pi*j/(2*a)
beta=np.arange(0,200000)*2+0.5
def Rs(u): return psi(0.25+0.5j*u).imag/(2*u)
def Es(u):
    b=beta[:40]; return float(np.sum(np.exp(-b*2*a)/(b**2+u**2)))
gb=lambda u: psi(0.25+0.5j*u).real-math.log(math.pi)
def lean(e,j):
    s=1 if e else -1
    P=(lambda x:math.cosh(x/2)) if e else (lambda x:math.sinh(x/2))
    Pd=(lambda x:math.sinh(x/2)/2) if e else (lambda x:math.cosh(x/2)/2)
    u=v(j); th=sum(w*math.sin(u*math.log(n)) for n,w in W.items())
    AG=u*(Rs(u)+s*Es(u))
    cm=2*u*P(-a)/(math.sqrt(a)*(u*u+0.25))
    b0,b1=P(-a),Pd(-a)
    Lam=gb(u)-gb(0)
    S1=1-math.log(2); S2=2*psi(1.25)-psi(1)-psi(1.5)
    Ib=quad(lambda x:P(x)*math.exp(-0.5*(x+a)),-a,a,epsabs=1e-15,epsrel=1e-15)[0]
    ec=[s*math.exp(-b*2*a)*(b*b0-b1)/(b*b-0.25) for b in beta[1:40]]
    EsP=(Ib-2*b0+b1*(S1-(Rs(u)-1/(u*u+0.25)))+b0/4*(S2-(Lam/(2*u*u)-2/(u*u+0.25))))/(u*u+0.25)-sum(c/(b*b+u*u) for c,b in zip(ec,beta[1:40]))
    Gam=gb(0)*cm+Lam*(cm-b0/(math.sqrt(a)*u))-2*u/math.sqrt(a)*EsP
    pMP=sum(w*2*(u*(P(math.log(n)-a)+P(-a)*math.cos(u*math.log(n)))-Pd(-a)*math.sin(u*math.log(n)))/(math.sqrt(a)*(u*u+0.25)) for n,w in W.items())
    return dict(AI=AG+th,cm=cm,Gam=Gam,pMP=pMP,AG=AG,th=th)
nu,trig,rt,eh,em,qt,Wg,NS,ZERO,I=(g[x] for x in ('nu','trig','rt','eh','em','qt','W','NS','ZERO','I'))
worst={}
for k in (1,2):
    e=(k==1)
    out=g['build'](k); c,Hb=out[5],out[6]
    b0=(eh+em)/2 if k==1 else -(eh-em)/2
    b1=-(eh-em)/4 if k==1 else (eh+em)/4
    ep=(b0+2*b1)/2;en=(b0-2*b1)/2
    def pb(j):
        u=nu[j];val=ZERO
        for nn,w,(st,ct) in zip(NS,Wg,trig[j]):
            sn=I(nn).sqrt();bt=ep*sn+en/sn
            val-=2*w/(rt*(u.sq()+qt))*(u*(bt+b0*ct)-b1*st)
        return val
    for j in range(k,601,2):
        L=lean(e,j);Pb=f(pb(j))
        prog=dict(AI=f(g['AI'][j]),cm=f(c[j]),pMP=-Pb,Gam=f(Hb[j])-Pb)
        for key,val in prog.items():
            d=abs(L[key]-val)
            if d>worst.get((k,key),(0,0,0))[0]: worst[(k,key)]=(d,j,abs(val))
for key,(d,j,m) in sorted(worst.items()): print(key,'max abs difference %.2e at j=%d (value %.2e)'%(d,j,m))
print('max |AG| j>=100:',max(abs(lean(e,j)['AG']) for e in (True,False) for j in range(100,3000)),' max |th|:',max(abs(lean(True,j)['th']) for j in range(1,20000)))
