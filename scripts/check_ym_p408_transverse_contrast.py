"""Exact rational checks for the actual transverse-strip Gaussian limit.
Not a continuum Wilson calculation; the compact Laplace argument is in P.408.
"""
from fractions import Fraction as Q
import sympy as sp

checks = 0
D = [1, 6]
for n in range(2, 65):
    D.append(6 * D[-1] - D[-2])
for n in range(1, 17):
    H = sp.diag(*([6] * n))
    for i in range(n-1):
        H[i,i+1] = H[i+1,i] = -1
    K = H.inv()
    for i in range(n):
        for j in range(i,n):
            assert K[i,j] == sp.Rational(D[i]*D[n-1-j],D[n]); checks += 1
            assert 0 < K[i,j] <= sp.Rational(1,4)*sp.Rational(1,3)**(j-i); checks += 1
    assert K[0,0] == sp.Rational(D[n-1],D[n]); checks += 1
    assert sp.Rational(1,4) <= sp.Rational(1,2)-K[0,0] <= sp.Rational(1,3); checks += 1
    # Source at every end, and signed probes D_i=c_i^2/2-c_i X_i.
    xi=sp.Matrix([(-1)**i*(i+1) for i in range(n)])
    mu=K*xi
    assert H*mu==xi; checks += 1
    # Gaussian connected response is diag(xi) K diag(xi), including signs.
    C=sp.diag(*xi)*K*sp.diag(*xi)
    assert C.is_symmetric(); checks += 1
    assert all(C[i,i] > 0 for i in range(n)); checks += n
    for i in range(n-1):
        assert C[i,i+1] < 0; checks += 1
    # Rational quadratic elimination at the first pivot.
    if n>1:
        R=H[1:,1:]-H[1:,:1]*H[:1,1:]/6
        assert R.inv()==K[1:,1:]; checks += 1
assert Q(1,2)-Q(D[0],D[1])==Q(1,3); checks += 1
assert Q(1,2)-Q(D[1],D[2])==Q(23,70); checks += 1
assert Q(23,70)/Q(1,3)==Q(69,70); checks += 1
print(f'{checks} exact rational assertions PASS')
print('first frozen-pivot response = 1/3; two-pivot joint = 23/70; ratio = 69/70')
