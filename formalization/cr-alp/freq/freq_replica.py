# integer replica of FreqCore.lean
from fractions import Fraction as F
from math import isqrt, comb, lcm
S=10**80
fl=lambda n,d:n//d
ce=lambda n,d:-((-n)//d)
add=lambda a,b:(a[0]+b[0],a[1]+b[1])
sub=lambda a,b:(a[0]-b[1],a[1]-b[0])
neg=lambda a:(-a[1],-a[0])
def mul(a,b):
    z=[x*y for x in a for y in b];return (fl(min(z),S),ce(max(z),S))
def div(a,b):
    assert b[0]>0
    return (min(fl(x*S,y) for x in a for y in b),max(ce(x*S,y) for x in a for y in b))
divN=lambda b,d:(fl(b[0],d),ce(b[1],d))
ofQ=lambda p,q:(fl(p*S,q),ce(p*S,q))
widen=lambda b,e:(b[0]-e,b[1]+e)
scale=lambda k,b:(k*b[0],k*b[1])
def ser(x,st,ot,n,t):
    acc=(0,0)
    for k in range(n):
        acc=add(acc,divN(t,ot(k)));t=divN(mul(t,x),st(k))
    return acc
def atanS(x): return widen(ser(neg(mul(x,x)),lambda k:1,lambda k:2*k+1,55,x),1000)
def sinS(r): return widen(ser(neg(mul(r,r)),lambda k:(2*k+2)*(2*k+3),lambda k:1,45,r),1)
def logS(q):
    u=ofQ(1,q);return widen(scale(2,ser(mul(u,u),lambda k:1,lambda k:2*k+1,90,u)),2)
def expS(y): return widen(ser(y,lambda k:k+1,lambda k:1,64,ofQ(1,1)),1)
pi_c=sub(scale(16,atanS(ofQ(1,5))),scale(4,atanS(ofQ(1,239))))
lg2=logS(3); lg3=add(lg2,logS(5)); lg5=add(scale(2,lg2),logS(9)); lg7=sub(scale(3,lg2),logS(15))
logs={2:lg2,3:lg3,4:scale(2,lg2),5:lg5,7:lg7,8:scale(3,lg2),9:scale(2,lg3)}
root={n:(isqrt(n*S*S),isqrt(n*S*S)+1) for n in (2,3,5,7,8)}
W_c={2:div(lg2,root[2]),3:div(lg3,root[3]),4:divN(lg2,2),5:div(lg5,root[5]),7:div(lg7,root[7]),8:div(lg2,root[8]),9:divN(lg3,3)}
e1_c=expS(ofQ(-11,10)); e2=mul(e1_c,e1_c); e4_c=mul(e2,e2)
# literals: computed boxes widened by a fixed margin
M=10
lit=lambda b:(b[0]-M,b[1]+M)
PI=lit(pi_c); E1=lit(e1_c); E4=lit(e4_c)
LOG={n:lit(b) for n,b in logs.items()}; WW={n:lit(b) for n,b in W_c.items()}
# Bernoulli
B=[F(1)]
for n in range(1,49):
    B.append(-sum(comb(n+1,k)*B[k] for k in range(n))/(n+1))
D=1
for b in B: D=lcm(D,b.denominator)
TN=[int(b*D) for b in B]
beta=[ofQ(TN[2*i+2],D*(2*i+2)) for i in range(24)]
def newton(n):
    r=3*S//2
    for _ in range(9): r=(r+n//r)//2
    return r
def sqrtB(c):
    lo=newton(c[0]*S)-1; hi=newton(c[1]*S)+2
    ok=0<=lo and lo*lo<=c[0]*S and c[1]*S<=hi*hi
    return (lo,hi),ok
ONE=ofQ(1,1)
def half(t):
    s,ok=sqrtB(add(ONE,mul(t,t)))
    return div(t,add(ONE,s)),ok
def atanH(t):
    a,o1=half(t);b,o2=half(a)
    ok=o1 and o2 and -S<=5*b[0] and 5*b[1]<=S
    return scale(4,atanS(b)),ok
def argB(y):
    t=divN(scale(4,y),513)
    if t[0]>S:
        r,ok=atanH(div(ONE,t));return sub(divN(PI,2),r),ok
    return atanH(t)
def cmul(a,b,c,d): return sub(mul(a,c),mul(b,d)), add(mul(a,d),mul(b,c))
def imPsi(y):
    y2=mul(y,y)
    sh=(0,0)
    for m in range(128): sh=add(sh,div(y,add(ofQ((4*m+1)**2,16),y2)))
    N=add(ofQ(513*513,16),y2)
    ur=div(ofQ(513,4),N); ui=neg(div(y,N))
    qr,qi=cmul(ur,ui,ur,ui)
    hr,hi=(0,0),(0,0)
    for i in reversed(range(24)):
        hr,hi=cmul(qr,qi,add(beta[i],hr),hi)
    ar,ok=argB(y)
    E=sub(sub(ar,divN(ui,2)),hi)
    return add(widen(E,1000),sh),ok
def esB(v):
    v2=mul(v,v);acc=(0,0);num=E1
    for m in range(44):
        acc=add(acc,div(num,add(ofQ((4*m+1)**2,4),v2)));num=mul(num,E4)
    return widen(acc,1)
def freq(e,j):
    v=(fl(5*j*PI[0],11),ce(5*j*PI[1],11))
    th=(0,0);ok=True
    for n in (2,3,4,5,7,8,9):
        x=mul(v,LOG[n]); k=fl(x[0]+PI[0],2*PI[0])
        r=(x[0]-2*k*PI[1],x[1]-2*k*PI[0])
        ok=ok and 0<=k and -4*S<=r[0] and r[1]<=4*S
        th=add(th,mul(WW[n],sinS(r)))
    P,o=imPsi(divN(v,2))
    ve=mul(v,esB(v))
    ai=add(add(divN(P,2),ve if e else neg(ve)),th)
    return v,ai,th,ok and o
