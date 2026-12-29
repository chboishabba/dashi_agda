"""Exact dense signed separated halo controls (not Wilson integration)."""
from fractions import Fraction as F
from itertools import product
import random


def run():
    rng = random.Random(51)
    checks = 0
    for sides in ((2,2,2),(3,2,2),(3,3,3),(4,3,2)):
        xyz = list(product(*(range(n) for n in sides)))
        dist = lambda x,y: sum(min(abs(a-b),n-abs(a-b)) for a,b,n in zip(x,y,sides))
        for q,L in product((F(1,4), F(1,2), F(3,4)),(7,11)):
            for t in range(1,L):
                rho = min(t,L-t)
                # Arbitrary entry signs and bounded magnitudes; no positivity assumption.
                C = [[q**(rho+dist(x,y))*F(rng.randint(-4,4),4) for y in xyz] for x in xyz]
                R = q**rho*((1+q)/(1-q))**3
                assert all(sum(map(abs,row)) <= R for row in C)
                assert all(sum(abs(row[j]) for row in C) <= R for j in range(len(xyz)))
                checks += 2
                for _ in range(5):
                    u = [(F(rng.randint(-3,3)),F(rng.randint(-3,3))) for x in xyz]
                    v = [(F(rng.randint(-3,3)),F(rng.randint(-3,3))) for x in xyz]
                    re = sum(C[i][j]*(a*c+b*d) for i,(a,b) in enumerate(u) for j,(c,d) in enumerate(v))
                    im = sum(C[i][j]*(a*d-b*c) for i,(a,b) in enumerate(u) for j,(c,d) in enumerate(v))
                    norm = lambda w: sum(a*a+b*b for a,b in w)
                    assert re*re+im*im <= R*R*norm(u)*norm(v)
                    checks += 1
    print(f'{checks} exact assertions PASS')


if __name__ == '__main__':
    run()
