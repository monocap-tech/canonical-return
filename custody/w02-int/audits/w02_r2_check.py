"""Exact rational control for the W02-R2 shifted receiver transport.
Toy only; no physical bank or source hypotheses tested.
"""
from sympy import Matrix, eye, Rational as Q, zeros
M = Matrix([[3,1,0],[1,3,1],[0,1,3]])
J = Matrix([1,0,0]); Z = Matrix([[0,0],[1,0],[0,1]])
V = Matrix([[1,2],[2,0],[3,1]]); U = Matrix([[1,0],[0,1],[1,1]])
E = Matrix([[1,-1],[2,0],[0,1]])/53
assert (M-eye(3)).is_positive_semidefinite
D = Z*(Z.T*M*Z).inv()*Z.T
P = J*(J.T*J).inv()*J.T
r = V-M*U; F = V.T*U+U.T*V-U.T*M*U
assert D*J == zeros(3,1)
# Recheck R1 algebra using the stored toy metric.
assert (F+r.T*r-(U+r).T*P*(U+r)-V.T*D*V).is_positive_semidefinite
for delta,t in [(Q(3,100),Q(7,8)),(Q(1,10),Q(2)),(Q(1,100),Q(1,3))]:
    c=1+delta*(1+1/t); d=delta*(1+t)
    H=F+c*r.T*r+d*U.T*U
    W=J.T*(U+c*r); G=J.T*J
    L=-G.inv()*W/c
    Vp=V+J*L; rp=Vp-M*U
    Hp=Vp.T*U+U.T*Vp-U.T*M*U+c*rp.T*rp+d*U.T*U
    assert Hp==H+W.T*L+L.T*W+c*L.T*G*L
    assert Hp==H-W.T*G.inv()*W/c
    assert (H-Hp).is_positive_semidefinite and H!=Hp
    assert (Hp+(1+1/delta)*E.T*E-(V+E).T*D*(V+E)).is_positive_semidefinite
    # Arbitrary fixed rational shift; retain error and Gram upper bounds.
    L0=Matrix([[Q(1,7),-Q(1,9)]])
    W0=W+Matrix([[Q(1,100),-Q(1,100)]])
    # Frobenius/row Euclidean norms bounded by rational l1 sums.
    e=Q(1,50); ell=sum(abs(x) for x in L0); Gup=G+eye(1)/10
    assert sum(abs(x) for x in W-W0)<=e
    Hup=H+W0.T*L0+L0.T*W0+c*L0.T*Gup*L0+2*ell*e*eye(2)
    assert (Hup+(1+1/delta)*E.T*E-(V+E).T*D*(V+E)).is_positive_semidefinite
    print('PASS exact shifted W02 transport, optimal gain, directed fixed-shift allowance:',delta,t)
print('PASS R1 toy recheck; R2 three exact rational controls; no physical certificate')
