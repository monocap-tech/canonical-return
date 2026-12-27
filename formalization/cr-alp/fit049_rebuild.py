#!/usr/bin/env python3
"""Rebuild fit049_data.json: 049's fit Y (rational, over 10^55) for the band recipe of
cr_alp_049_trial_inverse.py, and a Cholesky factor (over 10^30) of the certified matrix
minus 10^-6 I, both sectors. Needs mpmath. The Lean proof does not trust these numbers:
generate_fit049.py checks the certificate and Lean checks it again in the kernel.

Usage: fit049_rebuild.py [--check]
"""
import sys,json
from pathlib import Path
import mpmath as mp
import fit049_core as C
mp.mp.dps=400
F_=Path(__file__).resolve().parent
def mid(x,u):return mp.mpf(x[0]+x[1])*u/2/C.S
from fit049_core import frameV
def fitY(ns,lit,bm,V):
    """049's recipe on midpoints: rows, U = rows V, Lraw = 72/25 I + pss, Fmat, Y = LF^-1 CF."""
    aB,twoAinv,vB=C.lean_consts()
    nu={j:mp.mpf(j)*mp.pi/mp.mpf(11)*5 for j in range(1,206)}
    A=mp.mpf(11)/10
    g=lambda j,key:mid(lit[j][key],C.U1)
    def hss(i,j):u,v=nu[i],nu[j];return -2/A*(v*g(i,"ai")-u*g(j,"ai"))/(v**2-u**2)
    def pss(i,j):
        if i==j:return -g(i,"pd")
        u,v=nu[i],nu[j];return -2/A*(v*g(i,"th")-u*g(j,"th"))/(v**2-u**2)
    Y={}
    for k in (1,2):
        low,band=C.LOW[k],C.BAND[k];n=len(low);BM=mid(bm[k],C.U1)
        rows=mp.matrix(C.NB,n)
        for r,j in enumerate(band):
            for a,i in enumerate(low):
                rows[r,a]=hss(k,j)-g(k,"cm")/BM*mid(lit[j]["hb"],C.U1) if a==0 else hss(i,j)-g(i,"cm")/g(k,"cm")*hss(k,j)
        Vm=mp.matrix([[mp.mpf(x)/10**55 for x in row] for row in V[k]])
        U=rows*Vm
        Fm=mp.matrix(C.NB,C.NB-1)
        for i in range(C.NB-1):Fm[i,i]=1
        for j in range(C.NB-1):Fm[C.NB-1,j]=-g(band[j],"cm")/g(band[-1],"cm")
        Lr=mp.matrix(C.NB,C.NB)
        for a,i in enumerate(band):
            for b,j in enumerate(band):Lr[a,b]=(mp.mpf(72)/25 if a==b else 0)+pss(i,j)
        Yk=mp.inverse(Fm.T*Lr*Fm)*(Fm.T*U)
        Y[k]=[[int(mp.nint(Yk[i,j]*10**55)) for j in range(n)] for i in range(C.NB-1)]
    return Y
def chol(A,n,delta):
    """Cholesky factor, entries over 10^30, of center(A) - delta I."""
    M=mp.matrix(n,n)
    for i in range(n):
        for j in range(n):M[i,j]=mp.mpf(A[i][j][0]+A[i][j][1])/2/C.S-(delta if i==j else 0)
    L=mp.cholesky(M)
    return [[int(mp.floor(L[i,j]*10**30)) for j in range(n)] for i in range(n)]
if __name__=="__main__":
    ns=C.run046();lit,bm=C.literals(ns);V=frameV()
    Y=fitY(ns,lit,bm,V)
    out=C.pipeline(ns,lit,bm,V,Y)
    delta=mp.mpf(10)**-6
    data={"Y":{str(k):Y[k] for k in (1,2)},"chol":{str(k):chol(out[k]["A"],out[k]["n"],delta) for k in (1,2)},"delta_exponent":-6}
    text=json.dumps(data)+"\n"
    p=F_/"fit049_data.json"
    if "--check" in sys.argv:
        assert p.read_text()==text,"fit049_data.json differs from the rebuild";print("fit049_data.json reproduced")
    else:p.write_text(text);print("wrote",p)
