from pathlib import Path
exec(Path('au_exterior.py').read_text().split('counts=[]\nimport sys')[0])
import time
S=2**26;c=F(8,35);t=time.monotonic()
f=np.load('bi_cross_metric.npz');M=f['M'];eta=F(str(f['eta']));L=f['L'];el=F(str(f['el']));Q=f['Q'];eq=F(str(f['eq']));carr=f['carr'];r=len(carr);ny=F(str(f['ny']));ne=F(str(f['ne']));del f
f=np.load('bb_metric_1.npz');assert np.array_equal(f['j'],carr)
lo,hi=f['Klo'],f['Khi'];den=int(f['scale']);assert lo.shape==hi.shape==(r,r) and np.all(lo<=hi)
assert max(int(np.max(abs(lo))),int(np.max(abs(hi))))*S<2**63
lo=lo*S//den;hi=-((-hi*S)//den)
K=(lo+hi)//2;err=np.maximum(K-lo,hi-K)
etaK=F(int(err.sum(1,dtype=np.int64).max()),S)
D=K-(8*Q)//35
assert np.array_equal(D,D.T)
ed2=etaK+c*eq+F(r,S)
print('BB joint effective metric errors','L',el,float(el),'D',ed2,float(ed2),'Q',eq,float(eq),flush=True)
np.savez('bb_metric_input.npz',M=M,eta=str(eta),Lmat=L,el=str(el),Dmat=D,ed=str(ed2),ny=str(ny),ne=str(ne),carr=carr)
print('BB metric checkpoint PASS elapsed',time.monotonic()-t,flush=True)
