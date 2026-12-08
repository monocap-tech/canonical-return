"""Checked int64 multiplication replacing the historical binary64 exact-dot
kernel. Cauchy certificate: |sum over any subset A_ik B_kj| <= sqrt(a*b).
a,b are maxima of exact squared row/column norms. The original callers
compute them before entry; no approximate matrix arithmetic is used here.
"""
import numpy as np
from math import isqrt
from time import monotonic
def checked_dot(A,B,a,b):
    assert A.ndim==B.ndim==2 and A.shape[1]==B.shape[0] and A.shape[1]>0
    assert A.dtype==B.dtype==np.int64
    a,b=int(a),int(b)
    assert a>=0 and b>=0 and a*b<2**106
    bound=isqrt(a*b)
    assert bound<2**53
    t=monotonic()
    # In ordinary signed int64 multiplication/addition every product and
    # every partial sum fits, even for arbitrary summation order.
    # Row/column contiguous layout is used to keep the integer kernel cheap.
    C=np.ascontiguousarray(A)@np.asfortranarray(B)
    assert C.dtype==np.int64
    assert int(C.min())>=-bound and int(C.max())<=bound
    for i,j in {(0,0),(A.shape[0]-1,B.shape[1]-1),(A.shape[0]//2,B.shape[1]//2)}:
        assert int(C[i,j])==sum(int(x)*int(y) for x,y in zip(A[i],B[:,j]))
    print('R53B_INT64_DOT',A.shape,B.shape,'a',a,'b',b,'bound',bound,'seconds',round(monotonic()-t,3),flush=True)
    return C
