"""Independent arithmetic acceptance replay for W02 INT continuous inverse.
Run with numpy and sympy:
  python w02_r33b_replay.py --identity
  python w02_r33b_replay.py receiver.npz comparison.npz result.json
The second mode checks exact assembly and positivity, not the analytic/source
hypotheses or the underlying directed integral evaluation.
"""
import sys, json, hashlib
from fractions import Fraction as F
from pathlib import Path

def identity():
    import sympy as s
    for N in (4,8):
        j=[1,N+1,2*N+1,N-1,2*N-1,N,2*N,3*N+2]
        C=s.Matrix([[i%3-1,(i*i+1)%5-2] for i in range(len(j))])
        A=s.zeros(N,2); B=s.zeros(N,2); V=s.zeros(N,2)
        for l,k in enumerate(j):
            phase=-s.pi*k/2+s.pi*k/N
            sc=s.sin(s.pi*k/N)/(s.pi*k/N)
            for c in range(2):
                A[k%N,c]+=C[l,c]*s.cos(phase)*sc
                B[k%N,c]+=C[l,c]*s.sin(phase)*sc
            for m in range(N):
                x0=-4+s.Rational(16*m,N);x1=x0+s.Rational(16,N)
                w=s.pi*k/8
                for c in range(2):
                    V[m,c]+=C[l,c]*(s.cos(w*x0)-s.cos(w*x1))/(2*w*s.Rational(16,N))
        X=s.Matrix(N,2,lambda k,c:A[k,c]-A[-k%N,c])
        Y=s.Matrix(N,2,lambda k,c:B[k,c]+B[-k%N,c])
        assert all(s.simplify(z)==0 for z in X.T*X+Y.T*Y-s.Rational(16,N)*V.T*V)
        print('exact symbolic alias/reflection Parseval identity PASS N=',N)

def replay(receiver,comparison,result,coordinates):
    import numpy as np
    r=json.loads(Path(result).read_text())
    assert r['status']=='PASS'
    assert r['receiver_evidence']=='07bf6e185d81561bea8502e33b3773519b3b8f0e'
    assert hashlib.sha256(Path(receiver).read_bytes()).hexdigest()=='c11d51ae60751ca7825a0c2f6623f4ea6d0b1a88499de27bdb59c2c18adb41fd'
    assert hashlib.sha256(Path(comparison).read_bytes()).hexdigest()==r['comparison']['output_sha256']
    base=Path(comparison).parent
    assert hashlib.sha256((base/'assembly-checkpoint.npz').read_bytes()).hexdigest()==r['assembly_checkpoint_sha256']
    assert hashlib.sha256((base/'terminal-matrix.npz').read_bytes()).hexdigest()==r['terminal_matrix_sha256']
    with np.load(base/'assembly-checkpoint.npz',allow_pickle=False) as c, np.load(comparison,allow_pickle=False) as z:
        assert all(np.array_equal(c[k],z[k]) for k in ('Gu','Gz','Gs','Gr','Fup'))
    with np.load(base/'terminal-matrix.npz',allow_pickle=False) as c, np.load(comparison,allow_pickle=False) as z:
        assert all(np.array_equal(c[k],z[k]) for k in ('H','L','integer_comparison','scale','Q_gram_defect'))
    assert r['fft_impulse_control']==r['aliased_cell_integral_control']=='PASS'
    assert r['continuous']['exact_shift_overlay']==r['continuous']['integer_fft']=='PASS'
    v=np.load(receiver,allow_pickle=False); a=np.load(comparison,allow_pickle=False)
    f=lambda x:np.vectorize(lambda y:F(str(y)),otypes=[object])(x)
    n=33;assert r['columns']==n
    I=np.eye(n,dtype=object)
    d,t,mu=(F(str(v[k])) for k in ('delta','t','mu'))
    assert d>0 and t>0 and mu==F(53,10000)
    for k in ('Gu','Gz','Gs','Gr','Fup','H','L'):
        z=f(a[k]);assert z.shape==(n,n) and np.array_equal(z,z.T)
    H=f(a['Fup'])+(1+d*(1+1/t))*f(a['Gr'])+d*(1+t)*f(a['Gu'])
    assert np.array_equal(H,f(a['H']))
    assert F(str(v['energy_error']))>=0
    L=f(v['E'])-f(v['penalty'])-H/mu-F(str(v['energy_error']))*I
    assert np.array_equal(L,f(a['L']))
    S=int(a['scale'])
    A=np.vectorize(lambda x:int(x*S//1),otypes=[object])(L)-n*I
    assert np.array_equal(A,np.vectorize(int,otypes=[object])(a['integer_comparison']))
    qdef=F(str(a['Q_gram_defect']));assert 0<=qdef<1
    assert qdef==F(r['comparison']['Q_gram_defect'])
    assert hashlib.sha256(Path(coordinates).read_bytes()).hexdigest()==r['coordinates_sha256']=='4c6bf100e48b221bc070ad48d54ff9d65dc5ac62210b7ddc61057a57ac52d650'
    with np.load(coordinates,allow_pickle=False) as c:
        q=np.vectorize(int,otypes=[object])(c['Q']);qs=int(c['Qscale'])
    assert q.shape==(119,n)
    gram=np.vectorize(lambda z:F(int(z),qs*qs),otypes=[object])(q.T@q)
    assert max(sum(abs(x) for x in row) for row in gram-I)==qdef
    assert r['sampled_proposal']['response_sha256']=='cdc1f9d2318796b3611f203dfeb60bade6103a1addd7389cbe160797f1059641'
    assert r['continuous']['cell_count']==131072 and r['continuous']['fourier_size']==524288 and r['continuous']['shift_breakpoints']==48
    lower=F(str(a['lower']));assert lower==F(r['comparison']['lower'])
    # Independent fraction-free Sylvester test of shifted leading principal
    # minors. For symmetric matrices strict positive leading minors imply SPD.
    B=np.vectorize(int,otypes=[object])(A)
    assert (lower*S).denominator==1
    B=B-int(lower*S)*I
    prev=1; positive=True
    for k in range(n):
        pivot=int(B[k,k])
        if pivot<=0:
            positive=False;break
        for i in range(k+1,n):
            for j in range(k+1,n):
                x=int(B[i,j])*pivot-int(B[i,k])*int(B[k,j])
                q,rem=divmod(x,prev);assert rem==0
                B[i,j]=q
        prev=pivot
    assert positive==r['comparison']['exact_ldl_positive']
    if positive: assert lower>=0
    else: assert lower==0
    print('exact assembly and independent Sylvester replay PASS',
          'strict positivity' if positive else 'insufficient bound',
          'lower',lower)
    print('Analytic and source hypotheses remain separate obligations.')

if __name__=='__main__':
    if sys.argv[1:]==['--identity']:identity()
    else:
        assert len(sys.argv)==5
        replay(*sys.argv[1:])
