#!/usr/bin/env python3
"""Finite retained-fibre/statistical transport controls; not empirical data."""
from fractions import Fraction as Q
from itertools import product
from math import comb
from random import Random


def push(mu, K):
    return tuple(sum((m * row[j] for m, row in zip(mu, K)), Q(0))
                 for j in range(len(K[0])))


def pull(K, g):
    return tuple(sum((p * v for p, v in zip(row, g)), Q(0)) for row in K)


def dot(a, b):
    return sum((x*y for x,y in zip(a,b)), Q(0))


def norm(a):
    s = sum(a)
    return tuple(Q(x,s) for x in a)


def pmf(n, p):
    return tuple(comb(n,k)*p**k*(1-p)**(n-k) for k in range(n+1))


def accepted(n, p, alpha):
    mass = pmf(n,p)
    return tuple(sum(mass[:k+1]) > alpha/2 and sum(mass[k:]) > alpha/2
                 for k in range(n+1))


def path_coverage(p, looks, alpha):
    live = {0: Q(1)}
    old = 0
    for n in looks:
        keep = accepted(n,p,alpha)
        next_live = {}
        for k,m in live.items():
            for j,q in enumerate(pmf(n-old,p)):
                if keep[k+j]:
                    next_live[k+j] = next_live.get(k+j,Q(0))+m*q
        live,old = next_live,n
    return sum(live.values(),Q(0))


class RetainedFibre:
    """Selected fixed-inventory reference; all source and outcome IDs retained."""
    def __init__(self, mu, rows):
        self.mu = tuple(mu)
        self.rows = list(rows)
        self.mass = push(self.mu, self.rows)
        self.generation = 0

    def read(self, g, generation):
        if generation != self.generation:
            raise ValueError('stale observer generation')
        return dot(g, self.mass)

    def replace_row(self, i, row, generation):
        if generation != self.generation:
            raise ValueError('stale source generation')
        if len(row) != len(self.mass) or min(row) < 0 or sum(row) != 1:
            raise ValueError('invalid stochastic row')
        old = self.rows[i]
        self.mass = tuple(m+self.mu[i]*(b-a)
                          for m,a,b in zip(self.mass,old,row))
        self.rows[i] = tuple(row)
        self.generation += 1


def cache_controls(rng):
    reads = updates = 0
    for _ in range(100):
        mu = norm([rng.randint(1,9) for _ in range(9)])
        rows = tuple(norm([rng.randint(1,9) for _ in range(6)]) for _ in mu)
        packet = RetainedFibre(mu,rows)
        for step in range(4):
            for _ in range(6):
                g = tuple(rng.randint(-3,3) for _ in packet.mass)
                assert packet.read(g,step) == dot(pull(packet.rows,g),mu)
                reads += 1
            if step < 3:
                i = rng.randrange(len(mu))
                row = tuple(Q(j == step) for j in range(6))
                packet.replace_row(i,row,step)
                assert packet.mass == push(mu,packet.rows)
                updates += 1
    packet = RetainedFibre((Q(1),),((Q(1),Q(0)),))
    packet.replace_row(0,(Q(0),Q(1)),0)
    assert packet.mass == (0,1)
    for fn in (lambda: packet.read((0,1),0),
               lambda: packet.replace_row(0,(Q(1),Q(0)),0)):
        try:
            fn()
        except ValueError:
            pass
        else:
            raise AssertionError('stale receipt admitted')
    return reads, updates


def main():
    rng = Random(369)
    tests = 0
    for _ in range(300):
        mu = norm([rng.randint(1,9) for _ in range(4)])
        K = tuple(norm([rng.randint(1,9) for _ in range(5)]) for _ in mu)
        mass = push(mu,K)
        assert sum(mass)==1
        for _ in range(8):
            g = tuple(rng.randint(-3,3) for _ in mass)
            assert dot(g,mass)==dot(pull(K,g),mu)
            tests += 1
    reads, updates = cache_controls(rng)
    # Same shared trit, two deterministic readouts; never clone its mass.
    joint = {(x,x):Q(1,3) for x in range(3)}
    independent = {(x,y):Q(1,9) for x,y in product(range(3),repeat=2)}
    assert sum(p for (x,y),p in joint.items() if x==y)==1
    assert sum(p for (x,y),p in independent.items() if x==y)==Q(1,3)
    # Equal support is not equal distribution, or statistical privacy.
    K = ((Q(1,4),Q(3,4)),(Q(3,4),Q(1,4)))
    assert all(p>0 for row in K for p in row) and K[0]!=K[1]
    assert max(abs(a-b) for a,b in zip(*K))==Q(1,2)
    # Exact equal-tail binomial test inversion at three predeclared looks.
    # Grid is a finite parameter fixture; coverage proof uses tail bounds.
    grid = tuple(Q(k,20) for k in range(21))
    looks = (9,18,27)
    alpha = Q(1,20)
    checks = 0
    for p in grid:
        for n in looks:
            keep = accepted(n,p,alpha/3)
            assert sum(q for q,b in zip(pmf(n,p),keep) if b)>=1-alpha/3
            checks += 1
        assert path_coverage(p,looks,alpha/3)>=1-alpha
    naive = min((path_coverage(p,looks,alpha),p) for p in grid)
    adjusted = min((path_coverage(p,looks,alpha/3),p) for p in grid)
    assert naive[0]<1-alpha
    # Region geometry: centre containment is not failure to show direction.
    regions = lambda t: -1 if t < Q(-1,10) else 1 if t > Q(1,10) else 0
    classify = lambda s: next(iter({regions(t) for t in s})) if s and len({regions(t) for t in s})==1 else None
    assert classify([Q(-1,20),Q(1,20)])==0
    assert classify([Q(-1,5),Q(1,5)]) is None
    assert classify([]) is None
    print(f'PASS {tests} kernel duality comparisons; {checks} marginal coverage checks; {len(grid)} joint look controls; dependence, support and region controls')
    print(f'PASS {reads} retained-fibre reads; {updates} localized row replacements; zero-slot and stale controls')
    print(f'Worst grid coverage unadjusted {float(naive[0]):.8f} at p={naive[1]}; adjusted {float(adjusted[0]):.8f} at p={adjusted[1]}')

if __name__ == '__main__':
    main()
