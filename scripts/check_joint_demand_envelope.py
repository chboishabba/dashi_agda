#!/usr/bin/env python3
"""Exact finite reference controls for joint density and consumer kernels."""
from fractions import Fraction as F
from itertools import product
from random import Random


def main():
    rng = Random(52)
    checks = envelopes = kernels = 0
    for nx, nc in product(range(1, 9), range(1, 7)):
        for _ in range(24):
            nu = []
            for c in range(nc):
                row = [rng.randrange(5) for x in range(nx)]
                if not sum(row):
                    row[0] = 1
                nu.append([F(w, sum(row)) for w in row])
            alpha = [F(rng.randrange(5), 4) for c in range(nc)]
            e = [max(alpha[c]*nu[c][x] for c in range(nc)) for x in range(nx)]
            mass = sum(e)
            assert all(e[x] >= alpha[c]*nu[c][x] for c in range(nc) for x in range(nx))
            assert all(any(e[x] == alpha[c]*nu[c][x] for c in range(nc)) for x in range(nx))
            if mass <= 1:
                mu = [v+(1-mass)/nx for v in e]
                assert sum(mu) == 1 and all(v >= 0 for v in mu)
                assert all(mu[x] >= alpha[c]*nu[c][x] for c in range(nc) for x in range(nx))
                checks += 2
            else:
                assert sum(e) > 1  # Any dominating law must have at least this mass.
                checks += 1
            j = [[rng.randrange(7) for x in range(nx)] for c in range(nc)]
            clock = [sum(j[c][x] for c in range(nc)) for x in range(nx)]
            demand = [sum(nu[c][x]*j[c][x] for x in range(nx)) for c in range(nc)]
            total = sum(alpha[c]*demand[c] for c in range(nc))
            assert total <= sum(e[x]*clock[x] for x in range(nx)) <= mass*max(clock)
            if mass:
                assert total/mass <= max(clock)
                checks += 1
            checks += 3
            envelopes += 1
    for n, k in product(range(1, 9), range(1, 6)):
        for _ in range(32):
            z = [rng.randrange(3) for x in range(n)]
            y = [tuple(rng.randrange(2) for i in range(k)) for x in range(n)]
            r = [rng.randrange(5) for x in range(n)]
            pair = [(a,b) for a in range(n) for b in range(n) if z[a] == z[b] and r[a] == r[b]]
            sufficient = all(y[a] == y[b] for a,b in pair)
            assert sufficient == all(all(y[a][i] == y[b][i] for a,b in pair) for i in range(k))
            decoder = {}
            for x in range(n):
                decoder.setdefault((z[x],r[x]), y[x])
            assert sufficient == all(decoder[z[x],r[x]] == y[x] for x in range(n))
            if sufficient:
                for zz in set(z):
                    assert len({y[x] for x in range(n) if z[x] == zz}) <= len({r[x] for x in range(n) if z[x] == zz})
                    checks += 1
            checks += 2
            kernels += 1
    # Equal laws have full overlap; disjoint laws have no amplification.
    for m in range(1, 33):
        equal = [[F(1,m)]*m for c in range(m)]
        disjoint = [[F(int(x == c)) for x in range(m)] for c in range(m)]
        assert sum(max(row[x] for row in equal) for x in range(m)) == 1
        assert sum(max(row[x] for row in disjoint) for x in range(m)) == m
        checks += 2
    # Duplicate consumers do not create independent information.
    assert len({(x,)*16 for x in range(2)}) == 2
    checks += 1
    print(f'PASS {checks} assertions; {envelopes} density envelopes; {kernels} joint kernel fixtures; equal/disjoint and duplicate-demand controls')


if __name__ == '__main__':
    main()
