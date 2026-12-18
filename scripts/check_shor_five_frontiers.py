#!/usr/bin/env python3
"""Public finite algebra, sampling and resource fixtures, not cryptographic execution."""
from fractions import Fraction as F
from itertools import product
from math import lcm
from random import Random
from sympy import Poly, QQ, Symbol, cyclotomic_poly


def tickets(weights):
    if not weights or any(w < 0 for w in weights) or sum(weights) <= 0:
        raise ValueError('inadmissible weights')
    den = lcm(*(w.denominator for w in weights))
    return [int(w * den) for w in weights]


def select_ticket(counts, u):
    if not 0 <= u < sum(counts):
        return None
    for i, c in enumerate(counts):
        if u < c:
            return i
        u -= c
    raise AssertionError('unreachable')


def sample(weights, randbits, budget):
    """Exact rational law conditional on acceptance, explicit bounded refusal."""
    counts = tickets(weights)
    total = sum(counts)
    bits = (total - 1).bit_length()
    for _ in range(budget):
        u = randbits(bits)
        if u < total:
            return select_ticket(counts, u)
    return None


def main():
    x = Symbol('x')
    checks = 0
    for q in (1, 3, 5, 6, 7, 9, 10, 12, 15):
        p = Poly(cyclotomic_poly(q, x), x, domain=QQ)
        z = Poly(x, x, domain=QQ).rem(p)
        one = Poly(1, x, domain=QQ)
        roots = [Poly(x**k, x, domain=QQ).rem(p) for k in range(q)]
        zero = Poly(0, x, domain=QQ)
        for d in range(1, q):
            r = roots[d]
            w = (r-one).invert(p)
            assert (w*r).rem(p) == w+one
            assert r != one
            checks += 2
        for i, j in product(range(q), repeat=2):
            lhs = sum(((roots[-i*k % q]*roots[j*k % q]).rem(p) for k in range(q)), zero)
            assert lhs.mul_ground(QQ(1,q)) == (one if i == j else zero)
            checks += 1
        assert (z**q).rem(p) == one
        checks += 1
    sampler_cases = 0
    for w in product(range(4), repeat=3):
        if sum(w) == 0:
            continue
        weights = [F(v, 3) for v in w]
        c = tickets(weights)
        total = sum(c)
        bits = (total-1).bit_length()
        radix = 1 << bits
        # Exhaustive bounded random bit strings: each one is equally likely.
        for budget in (1, 2, 3):
            observed = [0]*3
            refused = 0
            for tape in product(range(radix), repeat=budget):
                it = iter(tape)
                out = sample(weights, lambda _: next(it), budget)
                if out is None:
                    refused += 1
                else:
                    observed[out] += 1
            denom = radix**budget
            assert F(refused, denom) == F(radix-total, radix)**budget
            checks += 1
            for j in range(3):
                assert F(observed[j], denom-refused) == F(c[j],total)
                checks += 1
            sampler_cases += 1
    # Independently evaluate a fixed local two-coordinate unitary library
    # using dense matrices and sparse arithmetic on public real amplitudes.
    rng = Random(46)
    trace_cases = 0
    for q in range(2, 7):
        for width in (1, 2, 4):
            table = [[F(rng.randrange(-4, 5)) for _ in range(width)] for _ in range(q)]
            dense = [row[:] for row in table]
            adds = muls = 0
            for _ in range(8):
                i,j = rng.sample(range(q), 2)
                a,b,c,d = F(3,5), F(4,5), F(-4,5), F(3,5)
                M = [[F(int(r==s)) for s in range(q)] for r in range(q)]
                M[i][i],M[i][j],M[j][i],M[j][j] = a,b,c,d
                dense = [[sum(M[r][s]*dense[s][k] for s in range(q)) for k in range(width)] for r in range(q)]
                u,v = table[i][:],table[j][:]
                for k in range(width):
                    table[i][k] = a*u[k]+b*v[k]
                    table[j][k] = c*u[k]+d*v[k]
                    adds += 2
                    muls += 4
                assert table == dense
                checks += 1
            assert adds == 8*width*2 and muls == 8*width*4
            checks += 2
            trace_cases += 1
    print(f'PASS {checks} assertions; 9 cyclotomic dimensions; {sampler_cases} sampler cases; {trace_cases} trace cases')


if __name__ == '__main__':
    main()
