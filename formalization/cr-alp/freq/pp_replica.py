# integer replica of FreqPPCore.lean
from pole_replica import *

KB=ofQ(21*125000000+8*227867307,8*125000000)
def ppPrimeTerm(e,n):
    r=ROOTN[n]
    x=sub(div(EA,r),mul(r,E1))
    y=mul(sub(ofQ(11,5),LOG[n]),divN(add(r,div(ONE,r)),2))
    return mul(WW[n],add(x,y) if e else sub(x,y))
def ppPrime(e):
    acc=(0,0)
    for n in (9,8,7,5,4,3,2): acc=add(ppPrimeTerm(e,n),acc)
    return acc
def khB(e):
    qm=divN(EM,2); qp=divN(EH,2)
    e2a=mul(EA,EA); em2a=mul(E1,E1)
    t1=mul(mul(qm,qm),sub(sub(e2a,ONE),ofQ(11,5)))
    cross=mul(mul(qm,qp),add(sub(add(ofQ(121,50),ofQ(11,5)),ONE),em2a))
    t3=mul(mul(qp,qp),sub(ONE,mul(ofQ(16,5),em2a)))
    return scale(2,add(add(t1,cross if e else neg(cross)),t3))
S4=sub(sub(divN(mul(PI,PI),6),ONE),scale(2,sub(ONE,LOG[2])))
def gppC(e,n):
    ex=mul(mul(mul(E1,E1),mul(E1,E1)),E1)
    for _ in range(n): ex=mul(ex,E4)
    num=sub(mul(ofQ(4*n+5,2),b0B(e)),b1B(e))
    den=ofQ((4*n+5)**2-1,4)
    return div(div(mul(mul(ex,num),num),den),den)
def gppS(e):
    acc=(0,0)
    for n in range(44): acc=add(acc,gppC(e,n))
    return widen(acc,1)
def jtailB(e):
    bm=bmB(e); b0=b0B(e); b1=b1B(e)
    t1=neg(mul(divN(bm,2),S2))
    t2=scale(2,mul(mul(b0,b0),S1))
    t3=scale(2,mul(sub(divN(mul(b0,b0),4),mul(b1,b1)),S4))
    g=scale(2,gppS(e))
    return sub(add(add(t1,t2),t3),g if e else neg(g))
def bppB(e):
    bm=bmB(e)
    s=scale(2,mul(bm,bm))
    g=add(add(mul(G0,bm),sub(scale(4,bm),khB(e))),jtailB(e))
    return add(sub(s if e else neg(s),ppPrime(e)),g)
def cmTerm(e,j):
    v=(fl(5*j*PI[0],11),ce(5*j*PI[1],11))
    return mul(sub(ofQ(*dcap(j)),KB),cm2(e,v))
def cm2(e,v):
    P2=divN(add(add(E1,div(ONE,E1)),ofQ(2 if e else -2,1)),4)
    v2=mul(v,v); d=add(v2,ofQ(1,4))
    return div(div(mul(ofQ(40,11),mul(v2,P2)),d),d)
def jOf(e,m): return 2*m+1 if e else 2*m+2
def cmSum(e):
    acc=(0,0)
    for m in range(1024): acc=add(acc,cmTerm(e,jOf(e,m)))
    return acc
def cppB(e):
    return sub(add(mul(KB,bmB(e)),cmSum(e)),ppPrime(e))
