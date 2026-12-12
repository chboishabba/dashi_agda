#!/usr/bin/env python3
"""Exact finite controls for shared paid-descent and joint-demand boundaries."""
from fractions import Fraction as F
from itertools import product
from random import Random


def run(step, fuel, state):
    cost = 0
    for _ in range(fuel):
        done, nxt, c = step(state)
        cost += c
        if done:
            return nxt, cost
        state = nxt
    return None


def main():
    rng = Random(51)
    checks = descents = demands = fibres = 0
    # Explicit already-paid transition chains; no search for a valid successor.
    for n in range(65):
        for _ in range(8):
            costs = [rng.randrange(1, 8) for _ in range(n)] + [rng.randrange(8)]
            pot = [sum(costs[i:]) for i in range(n+1)]
            def step(i):
                return (i == n, i if i == n else i+1, costs[i])
            for i in range(n+1):
                if i < n:
                    assert costs[i] > 0 and costs[i]+pot[i+1] == pot[i]
                    checks += 1
                assert run(step,pot[i]+1,i) == (n,pot[i])
                checks += 1
                descents += 1
    # Separate ensembles must be dominated by a common input distribution.
    # Mixture supplies exact density factors; charges are pointwise disjoint.
    for nx, nc in product(range(1,9), range(1,7)):
        for _ in range(12):
            j = [[rng.randrange(8) for _ in range(nx)] for _ in range(nc)]
            clock = [sum(row[x] for row in j)+rng.randrange(5) for x in range(nx)]
            weights = [rng.randrange(1,8) for _ in range(nc)]
            alpha = [F(w,sum(weights)) for w in weights]
            nu = []
            for c in range(nc):
                ws = [rng.randrange(1,8) for _ in range(nx)]
                nu.append([F(w,sum(ws)) for w in ws])
            mu = [sum(alpha[c]*nu[c][x] for c in range(nc)) for x in range(nx)]
            d = [sum(nu[c][x]*j[c][x] for x in range(nx)) for c in range(nc)]
            assert sum(mu) == 1
            assert all(alpha[c]*nu[c][x] <= mu[x] for c in range(nc) for x in range(nx))
            expected = sum(mu[x]*clock[x] for x in range(nx))
            assert sum(alpha[c]*d[c] for c in range(nc)) <= expected <= max(clock)
            checks += 3
            demands += 1
    # A fixed local side-information fibre; only decoded distinct outputs count.
    for _ in range(512):
        rows = [(rng.randrange(4),rng.randrange(8)) for _ in range(32)]
        decoder = [[rng.randrange(5) for _ in range(8)] for _ in range(4)]
        for z in range(4):
            messages = {t for zz,t in rows if zz == z}
            values = {decoder[z][t] for t in messages}
            assert len(values) <= len(messages)
            checks += 1
            fibres += 1
    # Distinct ensembles: each sees a separate expensive cut. No single
    # execution pays their unweighted sum.
    j = [[1,0],[0,1]]
    clock = [1,1]
    assert sum(j[c][c] for c in range(2)) > max(clock)
    assert sum(F(1,2)*j[c][c] for c in range(2)) == 1
    checks += 2
    print(f'PASS {checks} assertions; {descents} paid suffixes; {demands} common-law fixtures; {fibres} decoder fibres; marginal-stacking negative control')


if __name__ == '__main__':
    main()
