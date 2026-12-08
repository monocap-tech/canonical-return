"""Directed pole and constant pairings, no quadrature. Run in BI parity directory."""
from fractions import Fraction as F
from math import isqrt, factorial
import numpy as np
import sys
from pathlib import Path
sys.path.insert(0,str(Path.cwd()))
import ax_arithmetic as ar
p=int(sys.argv[1]);out=Path(sys.argv[2]); B=10**14; W=10**8; S=2**26

def cv(x):
    x=F(x)*B; return (x.numerator//x.denominator,-((-x.numerator)//x.denominator))
def add(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[1],-a[0]
def sub(a,b):return add(a,neg(b))
def mul(a,b):
    l=[i*j for i in a for j in b];return min(l)//B,-((-max(l))//B)
def div(a,b):
    assert b[0]>0
    l=[F(i*B,j) for i in a for j in b];x,y=min(l),max(l);return x.numerator//x.denominator,-((-y.numerator)//y.denominator)
def scale(a,x):return mul(a,cv(x))
def sq(a):
    l,h=a;return (0 if l<=0<=h else min(l*l,h*h)//B,-((-max(l*l,h*h))//B))
def sqrt(a):
    assert a[0]>=0;return isqrt(a[0]*B),isqrt(a[1]*B)+1

def exp_scalar(x):
    x=F(x); assert abs(x)<=2
    if x<0:
        a,b=exp_scalar(-x); return 1/b,1/a
    s=sum((x**k/factorial(k) for k in range(25)),F(0)); t=x**25/factorial(25)
    return s,s+t/(1-x/26)
def expi(a):
    l=exp_scalar(F(a[0],B))[0];h=exp_scalar(F(a[1],B))[1];return cv(l)[0],cv(h)[1]
def hyper(a):
    e=expi(a);f=expi(neg(a));return scale(sub(e,f),F(1,2)),scale(add(e,f),F(1,2))
sh,ch=hyper(cv(1));sh2,ch2=hyper(cv(2));pi=(cv(ar.pi_lo)[0],cv(ar.pi_hi)[1]);aa=cv(F(1,2));one=cv(1)
zd=np.load('aq_deficits.npz');a=np.load('as_surplus.npz');d=np.load('aw_low_bounds.npz')['d'];pl=np.arange(1 if p else 2,1024,2,dtype=np.int64)
lj=pl[2*d[pl]<W];lk=pl[2*d[pl]>W];j=np.r_[lj,zd[f'j{p}']];w=np.r_[W-2*d[lj],zd[f'b{p}']];k=np.r_[lk,a[f'j{p}']];al=np.r_[np.array([(int(2*d[i])-W)*W//int(2*d[i]) for i in lk]),a[f'a{p}']];carr=np.load('az_carr.npy')

def trig(j):
    h=sqrt(cv(F(1,2)));z=cv(0);o=cv(1);l=[(o,z),(h,h),(z,o),(neg(h),h),(neg(o),z),(neg(h),neg(h)),(z,neg(o)),(h,neg(h))];return l[int(j)%8]
def omega(j):return scale(pi,F(int(j),8))
def primitive(om,co,si,sinh,cosh,kind):
    if kind=='const':return div(si,om)
    den=add(sq(aa),sq(om))
    if p==0: num=add(mul(mul(aa,sinh),co),mul(mul(om,cosh),si))
    else:num=sub(mul(mul(aa,cosh),si),mul(mul(om,sinh),co))
    return div(num,den)
def full(j,kind):
    co,si=trig(j);return primitive(omega(j),co,si,sh,ch,kind)
def weighted(ids,weights,kind):return [mul(full(i,kind),sqrt(cv(F(int(v),W)))) for i,v in zip(ids,weights)]
def arithmetic(kind):
    result=[scale(full(i,kind),F(399,200)) for i in carr]
    for n,base in sorted(ar.p.pp.items()):
        ql,qh=ar.p.logn(n);s=(cv(ql)[0],cv(qh)[1]);hs,hc=hyper(sub(one,scale(s,F(1,2))))
        al,ah=ar.p.logn(base);kap=div((cv(al)[0],cv(ah)[1]),sqrt(cv(n)))
        cs,ss=ar.phases(n,carr)
        for idx,jj in enumerate(carr):
            co,si=trig(jj);om=omega(jj);c=(int(cs[idx]-4)*B//10**9,int(cs[idx]+4)*B//10**9);sn=(int(ss[idx]-4)*B//10**9,int(ss[idx]+4)*B//10**9)
            lc=add(mul(co,c),mul(si,sn));ls=sub(mul(co,sn),mul(si,c))
            up=primitive(om,co,si,hs,hc,kind);lo=primitive(om,lc,ls,neg(sh),ch,kind)
            result[idx]=sub(result[idx],scale(mul(kap,sub(up,lo)),F(1,4)))
    return result

def grid(vals):
    lo=[a*S//B for a,b in vals];hi=[-((-b*S)//B) for a,b in vals];mid=[(a+b)//2 for a,b in zip(lo,hi)];er=[max(m-a,b-m) for a,b,m in zip(lo,hi,mid)];ss=sum(e*e for e in er);return np.array(mid,np.int64),F(isqrt(ss)+int(isqrt(ss)**2<ss),S)
res={}
for kind in ['pole']+(['const'] if p==0 else []):
    for name,vals in [('T',weighted(j,w,kind)),('R',weighted(k,al,kind)),('P',arithmetic(kind))]:
        m,e=grid(vals);res[kind+name]=m;res[kind+name+'err']=str(e);print(kind,name,len(m),'error',e,float(e),flush=True)
norm=add(cv(2),sh2) if p==0 else sub(sh2,cv(2));assert norm[0]>0
res['gnormlo']=str(F(norm[0],B));res['gnormhi']=str(F(norm[1],B))
if p==0:
    b0=1-F(2*int(d[0]),W);a0=sqrt(cv(b0/8));s0=mul(a0,scale(sh,4));res['a0lo']=str(F(a0[0],B));res['a0hi']=str(F(a0[1],B));res['s0lo']=str(F(s0[0],B));res['s0hi']=str(F(s0[1],B));res['b0']=str(b0)
np.savez(out,**res);print('BJ directed pole vectors PASS',p,flush=True)
