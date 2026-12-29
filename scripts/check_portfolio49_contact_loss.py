"""Independent finite rational checks for NC1-4 and B2; not Wilson or L5."""
from fractions import Fraction as F
from random import Random
from itertools import product
from sympy import Matrix

rng = Random(49)
H = Matrix([[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]]) / 2
for _ in range(128):
    w = [F(rng.randint(1,32),rng.randint(1,16)) for i in range(4)]
    r = [v/(sum(w)/4) for v in w]
    R = H * Matrix.diag(*r) * H.T
    A, v = R[:3,:3], R[:3,3]
    sigma = R[3,3] - (v.T*A.inv()*v)[0]
    assert sigma == 4/sum(1/x for x in r)
    for _ in range(4):
        c = Matrix([rng.randint(-9,9) for i in range(4)])
        b = R*c
        z = b[3] - (v.T*A.inv()*b[:3,0])[0]
        assert z == sigma*c[3]
        assert (b.T*R.inv()*b)[0] == (b[:3,0].T*A.inv()*b[:3,0])[0] + z*z/sigma
        assert (A.det()*b[3]-(v.T*A.adjugate()*b[:3,0])[0])**2 <= z*z/sigma
for _ in range(512):
    S_m,C_m,S_d,C_d = [F(rng.randint(0,100),rng.randint(1,30)) for i in range(4)]
    M,E = S_m+C_m,S_d+C_d
    D = M-E/4
    delta = F(rng.randint(1,30),rng.randint(1,30))
    assert E-delta*D == (1+delta/4)*S_d-delta*S_m+(1+delta/4)*C_d-delta*C_m
    r = F(rng.randint(1,99),100)
    eps = F(rng.randint(1,10),1000)
    assert ((E+eps)/(M+eps)>=r) == ((1-r/4)*E>=r*D-(1-r)*eps)
    assert r/(1-r/4)==4*r/(4-r)
print('PASS: 128 rational Gram pivots, 512 signed Schur/contact cases, 512 loss/anchor cases; finite algebra only')
