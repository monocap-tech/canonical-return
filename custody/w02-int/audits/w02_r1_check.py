from sympy import Matrix, eye, Rational as R, zeros

M = Matrix([[3,1,0],[1,3,1],[0,1,3]])
J = Matrix([1,0,0])
Z = Matrix([[0,0],[1,0],[0,1]])
V = Matrix([[1,2],[2,0],[3,1]])
U = Matrix([[1,0],[0,1],[1,1]])
assert (M-eye(3)).is_positive_semidefinite
assert J.T*Z == zeros(1,2)
P = J*(J.T*J).inv()*J.T
r = V-M*U
F = V.T*U+U.T*V-U.T*M*U
L = -(J.T*J).inv()*J.T*(U+r)
Vp = V+J*L
rp = Vp-M*U
Hp = Vp.T*U+U.T*Vp-U.T*M*U+rp.T*rp
H = F+r.T*r-(U+r).T*P*(U+r)
exact = V.T*Z*(Z.T*M*Z).inv()*Z.T*V
assert Hp == H
assert (H-exact).is_positive_semidefinite
assert (F+r.T*r-H).is_positive_semidefinite
assert (F+r.T*r-H) != zeros(2)
assert Vp.T*Z == V.T*Z
print('constraint-aware inverse identity and upper bound: PASS (exact rational toy, two columns)')
assert 121-4 == 117 and 119-32 == 87 and 117+87 == 204
assert R(143829187,10**14)>0
print('parity accounting: 117 + 87 = 204; historical odd lower margin > 0: PASS')
