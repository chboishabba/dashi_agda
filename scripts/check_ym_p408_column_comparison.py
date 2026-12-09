"""Exact finite controls of the column influence bound, not a 4D mass-gap test."""
from fractions import Fraction as Q
from itertools import product
from random import Random

rng = Random(408)
# Z2 version of an exact compact temporal chain. A bond weight is z**(u*v),
# so rho=tanh(log z)=(z*z-1)/(z*z+1). Arbitrary positive one-site weights.
def marginals(n, z, fields, left=None, right=None):
    total = Q(0)
    num = [Q(0)]*n
    for u in product((-1, 1), repeat=n):
        score = sum(u[i]*u[i+1] for i in range(n-1))
        if left is None:
            score += u[-1]*u[0]
        else:
            score += left*u[0] + right*u[-1]
        w = z**score
        for i in range(n):
            w *= fields[i]**u[i]
        total += w
        for i in range(n):
            if u[i] == 1:
                num[i] += w
    return [x/total for x in num]

checks = 0
for n in (3, 4, 5, 6):
    for z in (Q(1), Q(3, 2), Q(3)):
        rho = (z*z-1)/(z*z+1)
        for _ in range(12):
            f = [rng.choice((Q(1, 3), Q(1), Q(3))) for _ in range(n)]
            # An external spin changes one spatial plaquette contribution.
            # Its log-weight tilt changes by 2*log(s)*u at the updated site.
            s = Q(5, 4)
            delta = (s*s-1)/(s*s+1)
            for k in range(n):
                fp, fm = f[:], f[:]
                fp[k] *= s; fm[k] /= s
                a, b = marginals(n, z, fp), marginals(n, z, fm)
                for t in range(n):
                    d = (t-k) % n
                    ker = Q(1) if d == 0 else rho**d + rho**(n-d)
                    assert abs(a[t]-b[t]) <= delta*ker
                    checks += 1
            # The open bridge, with independent fixed left/right endpoint spins.
            a = marginals(n, z, f, 1, 1)
            b = marginals(n, z, f, -1, 1)
            c = marginals(n, z, f, -1, -1)
            for t in range(n):
                assert abs(a[t]-b[t]) <= rho**(t+1)
                assert abs(b[t]-c[t]) <= rho**(n-t)
                assert abs(a[t]-c[t]) <= rho**(t+1)+rho**(n-t)
                checks += 3

# Weighted cyclic kernel row-sum bound, without double counting t=s.
rows = 0
for n in range(3, 41):
    for rho, w in ((Q(1, 3), Q(3, 2)), (Q(1, 2), Q(4, 3)), (Q(3, 4), Q(6, 5))):
        x = rho*w
        assert x < 1
        row = 1+sum((rho**d+rho**(n-d))*w**min(d,n-d) for d in range(1,n))
        assert row <= (1+x)/(1-x)
        rows += 1
print(f'{checks} exact Z2 cycle/bridge marginal controls; {rows} weighted cyclic row bounds PASS')
