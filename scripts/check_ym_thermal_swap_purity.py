from fractions import Fraction as Q
from itertools import product
from random import Random
from math import sqrt, isclose

rng = Random(369)
exact = numerical = 0
for n, m in [(2, 4), (3, 8), (4, 16), (5, 8)]:
    for _ in range(25):
        H = [[Q(rng.randrange(1, 10), rng.randrange(1, 7)) for z in range(m)] for x in range(n)]
        K = [[sum(H[x][z]*H[y][z] for z in range(m)) for y in range(n)] for x in range(n)]
        Z = sum(K[x][x] for x in range(n))
        Z2 = sum(K[x][y]**2 for x, y in product(range(n), repeat=2))
        defect = 1-Z2/Z**2
        assert 0 <= defect < 1; exact += 1
        swap = Q(0)
        for x, y in product(range(n), repeat=2):
            minor = sum((H[x][z]*H[y][w]-H[x][w]*H[y][z])**2 for z, w in product(range(m), repeat=2))/2
            assert minor == K[x][x]*K[y][y]-K[x][y]**2; exact += 1
            swap += minor/Z**2
            # Prefix conditional Hellinger losses. Numerical only: square roots.
            p = [float(v*v/K[x][x]) for v in H[x]]
            q = [float(v*v/K[y][y]) for v in H[y]]
            d = 0.0
            size = m
            while size > 1:
                for j in range(0, m, size):
                    a, b = sum(p[j:j+size]), sum(q[j:j+size])
                    s = size//2
                    aa, bb = sum(p[j:j+s]), sum(q[j:j+s])
                    local = 1-sqrt(aa*bb/(a*b))-sqrt((a-aa)*(b-bb)/(a*b))
                    assert local >= -1e-13; numerical += 1
                    d += sqrt(a*b)*local
                size //= 2
            affinity = float(K[x][y])/sqrt(float(K[x][x]*K[y][y]))
            assert isclose(d, 1-affinity, abs_tol=2e-13); numerical += 1
        assert swap == defect; exact += 1
        # Exact invariant under any common positive scalar rescaling.
        c = Q(rng.randrange(1, 10), 7)
        assert 1-c**2*Z2/(c*Z)**2 == defect; exact += 1
# Rational sufficient threshold: -log(1-d) <= d/(1-d) <= 1/4097.
for i in range(101):
    d = Q(i, 100*4098)
    assert d/(1-d) <= Q(1, 4097); exact += 1
print(f'{exact} exact rational assertions PASS; {numerical} floating Hellinger controls PASS')
