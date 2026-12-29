import sys, re
from fractions import Fraction as F
import numpy as np
sys.set_int_max_str_digits(0)
LEAN='/home/claude/canonical-return/lean/cr-int/CrInt/Terminal/'
def lean_L(path):
    t=open(path).read()
    blk=t.split('L := [',1)[1].split('A := [',1)[0]
    rows=[]
    for line in blk.strip().split('\n'):
        prs=re.findall(r'\((-?\d+), (\d+)\)',line)
        if prs: rows.append([F(int(a),int(b)) for a,b in prs])
    return rows
def pd_margin(L, lower):
    n=len(L); M=[[L[i][j]-(lower if i==j else 0) for j in range(n)] for i in range(n)]
    piv=[]
    for k in range(n):
        p=M[k][k]; piv.append(p)
        if p<=0: return False,piv
        for i in range(k+1,n):
            f=M[i][k]/p
            for j in range(k+1,n): M[i][j]-=f*M[k][j]
    return True,piv
for p,f in [('even','EvenData.lean'),('odd','OddData.lean')]:
    z=np.load(f'/tmp/aud/term/{p}.npz',allow_pickle=False)
    L=[[F(x) for x in row] for row in z['L']]
    lower=F(str(z['lower'])); n=len(L)
    sym=all(L[i][j]==L[j][i] for i in range(n) for j in range(n))
    LL=lean_L(LEAN+f)
    same = LL==L
    ok,piv=pd_margin(L,lower)
    print(p,'n',n,'lower',lower,'symmetric',sym,'lean_L_equals_npz',same,'L-lower*I PD',ok,'min pivot %.3e'%float(min(piv)))
    # also check a slightly larger shift fails? report max shift scale
    ok2,_=pd_margin(L,lower*2)
    print('   2*lower also PD:',ok2)
