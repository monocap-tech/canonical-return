#!/usr/bin/env python3
# Outside-Lean replay (not proof): rebuilds the ResolventEnclosure grid boxes in Python
# integers and checks they contain a 420-digit Decimal value of Es, E2s at j = 1, 43, 85.
# Python replica of ResolventEnclosure grid boxes, compared with a high-precision value.
from fractions import Fraction as Fr
from math import factorial
from decimal import Decimal, getcontext
getcontext().prec=420
S=10**340
def fl(n,d): return n//d
def ce(n,d): return -((-n)//d)
def gmul(a,b):
    p=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]]; return (fl(min(p),S),ce(max(p),S))
def gdiv(a,b):
    lo=min(fl(x*S,y) for x in a for y in b); hi=max(ce(x*S,y) for x in a for y in b); return (lo,hi)
def plus(a,b): return (a[0]+b[0],a[1]+b[1])
elo=[fl(11**i*S,10**i*factorial(i)) for i in range(400)]
ehi=[ce(11**i*S,10**i*factorial(i)) for i in range(400)]
eBox=(sum(elo)-1,sum(ehi)+1)
qBox=gdiv((S,S),eBox)
Q4=gmul(gmul(qBox,qBox),gmul(qBox,qBox))
qp=[qBox]
for m in range(255): qp.append(gmul(qp[-1],Q4))
def esbox(U,sq=False):
    acc=(0,0)
    for m in range(256):
        b=((4*m+1)**2*(S//4),)*2
        d=plus(b,gmul(U,U))
        t=gdiv(qp[m],d)
        if sq: t=gdiv(t,d)
        acc=plus(acc,t)
    return plus(acc,(-1,1))
pi=Decimal('3.14159265358979323846264338327950288419716939937510582097494459230781640628620899862803482534211706798214808651328230664709384460955058223172535940812848111745028410270193852110555964462294895493038196442881097566593344612847564823378678316527120190914564856692346034861045432664821339360726024914127372458700660631558817488152092096282925409171536436789259036001133053054882046652138414695194151160943305727036575959195309218611738193261179310511854807446237996274956735188575272489122793818301194912')
e=Decimal(1).exp()
q=(Decimal(-11)/Decimal(10)).exp()
for j in (1,43,85):
    v=Decimal(j)*pi/(Decimal(2)*Decimal(11)/Decimal(10))
    U=(int(v*S)-1,int(v*S)+1)
    for sq in (False,True):
        lo,hi=esbox(U,sq)
        val=sum(q**(4*m+1)/((Decimal(2*m)+Decimal('0.5'))**2+v*v)**(2 if sq else 1) for m in range(300))
        print(j,'E2' if sq else 'E', 'width', Decimal(hi-lo)/S, 'contains', Decimal(lo)/S<=val<=Decimal(hi)/S, float(val))
