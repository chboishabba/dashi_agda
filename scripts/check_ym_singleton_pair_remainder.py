from fractions import Fraction as Q
from itertools import product
import mpmath as mp

n = 0
for k, beta in product(range(601), (1, 2, 7, 31, 1000)):
    r = Q(k, 100)
    q = 36 - r*r
    assert 6-r-q/12 == q*q/(12*(6+r)**2)
    if r >= 3:
        assert (6-r)/2 <= q/18
        assert q*q/(12*(6+r)**2) <= q*q/108
    else:
        assert (6-r)+q/12 <= q*q/108
    assert q <= 12*(6-r)
    n += 1
# Six-staple signed flat Hessian P=I-J/6.
P = [[Q(int(i == j))-Q(1,6) for j in range(6)] for i in range(6)]
assert all(sum(row) == 0 for row in P)
assert all(sum(abs(P[i][j]) for j in range(6) if j != i) == P[i][i] for i in range(6))
assert all(sum(P[i][k]*P[k][j] for k in range(6)) == P[i][j] for i,j in product(range(6),repeat=2))
print(n, 'exact radial arithmetic cases; projection identities PASS')
# Numerical diagnostic only: continuous Haar singleton integral via Bessel I1.
mp.mp.dps = 60
count = 0
for beta, r0 in product((1, 2, 10, 100, 10000), ('0','0.1','1','2.99','3','4','5','5.9','5.9999','6')):
    r = mp.mpf(r0)
    def logz(t):
        return mp.log(2*mp.besseli(1,t)/t) if t else mp.mpf(0)
    q = 36-r*r
    residual = logz(6*beta)-logz(beta*r)-beta*q/12
    assert abs(residual) <= beta*q*q/108+q/18+mp.mpf('1e-50')
    count += 1
print(count, 'high-precision radial diagnostics PASS (not interval certificates)')
