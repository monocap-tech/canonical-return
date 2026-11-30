# integer replica of FreqFarCore.lean
from math import isqrt
from pp_replica import *

PRIMES = (2, 3, 4, 5, 7, 8, 9)

def absB(b):
    if b[0] >= 0: return b
    if b[1] <= 0: return neg(b)
    return (0, max(-b[0], b[1]))

def sumL(g, n):
    acc = (0, 0)
    for i in range(n): acc = add(acc, g(i))
    return acc

def d0B(e):
    return add(add(sub(ibB(e), scale(2, b0B(e))), mul(b1B(e), S1)), mul(divN(b0B(e), 4), S2))
def dcB(e): return sub(d0B(e), widen(sumL(lambda i: EC[e][i], 44), 1))
def e2B(e):
    return widen(sumL(lambda i: mul(absB(EC[e][i]), ofQ((4*i+5)**2, 4)), 44), 1000)
def logJB(e):
    x = sub(scale(9, LOG[2]), logS(21))
    return sub(x, logS(4095)) if e else x
def gam2B(e):
    b0 = absB(b0B(e)); b1 = absB(b1B(e))
    return div(add(add(scale(4, b0), divN(b0, 2)), scale(2, add(b1, divN(b0, 4)))), SA)
def gam3B(e):
    b0 = absB(b0B(e)); b1 = absB(b1B(e))
    return div(scale(2, add(add(add(divN(absB(d0B(e)), 4), e2B(e)), b1), divN(b0, 2))), SA)
def pSum(g):
    acc = g(9)
    for n in (8, 7, 5, 4, 3, 2): acc = add(g(n), acc)
    return acc
def pr2B(e): return mul(div(ofQ(2, 1), SA), pSum(lambda n: mul(WW[n], absB(b1B(e)))))
def pr3B(e):
    return mul(div(ofQ(2, 1), SA),
               pSum(lambda n: mul(WW[n], divN(add(absB(pnB(e, n)), absB(b0B(e))), 4))))
def wbtB(e): return pSum(lambda n: mul(WW[n], pnB(e, n)))

V1 = (fl(5*1*PI[0], 11), ce(5*1*PI[1], 11))
TR = {n: trig(n, V1) for n in PRIMES}
def sinB(n): return TR[n][0]
def cosB(n): return TR[n][1]
def th2B(n): return absB(scale(2, mul(sinB(n), cosB(n))))
def difB(n, m): return absB(sub(mul(sinB(n), cosB(m)), mul(cosB(n), sinB(m))))
def addB(n, m): return absB(add(mul(sinB(n), cosB(m)), mul(cosB(n), sinB(m))))
def kernB(e, n, m):
    J = 2047 if e else 2048
    if n == m:
        return divN(add(ofQ(1, 2*J), div(ofQ(1, J*J), th2B(n))), 2)
    return divN(add(div(ofQ(1, J*J), difB(n, m)), div(ofQ(1, J*J), addB(n, m))), 2)

def nfPQ(l, k):
    s = 2*l + k
    return 11**(2*s) * 1214**(4*l), 15**(2*s) * 2 * (2*s-1) * 2047**(2*s-1)

def nfLit(l, k):
    p, q = nfPQ(l, k)
    r = isqrt(p*S*S // q)
    return (r, r+1)
