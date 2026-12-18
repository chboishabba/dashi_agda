from fractions import Fraction as Q
import sympy as s

x = s.symbols("x", positive=True)
t = s.symbols("t", real=True)
assert s.simplify(s.diff(x/(x-1)**2, x)+(x+1)/(x-1)**3) == 0
r = Q(1, 2)+s.I*t
assert s.simplify(1/(2-r)-1/(-1-r)-3/(s.Rational(9, 4)+t*t)) == 0
D = Q(9, 4)+t*t
E = Q(1, 4)+t*t
assert s.expand(36*E-4*D) == 32*t*t
checks = 0
for k in range(1, 20):
    for j in range(1, 31):
        for p in (2, 3, 4, 5):
            assert sum(Q(1, (j*k+r)**p) for r in range(k)) <= Q(1, k**(p-1)*j**p)
            checks += 1
for n in range(-200, 201):
    t = Q(n, 13)
    R = 3/(Q(9, 4)+t*t)
    assert 4/((Q(1, 4)+t*t)*(Q(9, 4)+t*t)) <= 4*R*R
    checks += 1
    if abs(t) >= 1:
        assert 3/(t*t) <= Q(13, 4)*R
        checks += 1
    if abs(t) <= 1:
        assert Q(12, 13) <= R
        checks += 1
print("PASS exact symbolic identities=3, rational controls=", checks)
