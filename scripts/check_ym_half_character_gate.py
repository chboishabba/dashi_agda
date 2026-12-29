"""Finite GF(2) controls for the P.71 reflected half-character gate.
No Wilson integration or continuum-gap claim.
"""
from itertools import combinations, product
from fractions import Fraction as Q


def span(rows):
    s = {0}
    for r in rows:
        s |= {x ^ r for x in s}
    return s


def parity(x):
    return x.bit_count() & 1


def projected_dual(rows, boundary, source, free):
    # E columns are fixed zero and can be discarded. Source bits collapse to t.
    return {(r & boundary, parity(r & source))
            for r in span(rows) if not (r & free)}


def feasible(rows, y):
    return all(not parity(r & y) for r in rows)


def run():
    # b0,b1 shared; b1 exterior; s0,s1 plus source; u plus free; v minus free.
    B, E, S, U, V = 3, 2, 12, 16, 32
    allowed_plus, allowed_minus = B | S | U, B | V
    rows_p = [i for i in range(64) if i and not i & ~allowed_plus and not parity(i)]
    rows_m = [i for i in range(64) if i and not i & ~allowed_minus and not parity(i)]
    configs_p = [c for n in range(4) for c in combinations(rows_p, n)]
    configs_m = [c for n in range(4) for c in combinations(rows_m, n)]
    n = repaired = 0
    for p, m in product(configs_p, configs_m):
        Lp = projected_dual(p, B & ~E, S, U)
        Lm = {b for b, _ in projected_dual(m, B & ~E, 0, V)}
        odd = {b for b, t in Lp if t}
        obstruction = bool(odd & Lm)
        brute = not any(feasible(p + m, y) and y & S == S and not y & E
                        for y in range(64))
        assert obstruction == brute
        n += 1
        fixed = not feasible(p + m, S)
        assert not obstruction or fixed
        n += 1
        repaired += int(fixed and not obstruction)
        if odd:
            even = {b for b, t in Lp if not t}
            anchor = next(iter(odd))
            assert odd == {anchor ^ b for b in even}
            n += 1
    assert repaired > 0
    # Nonzero boundary compatibility with no direct fixed-switch repair.
    p, m = (1 | 4,), (1 | 32,)
    assert not feasible(p + m, S)
    assert feasible(p + m, S | 1 | 32)
    # Closing the same shared coordinate to exterior causes an actual obstruction.
    assert (0, 1) in projected_dual(p, 0, S, U)
    n += 3
    # Exact rational conditional gate: independent half signature laws, signed
    # source means may cancel; bound the actual gated response, not a probability.
    probs = [Q(1, 4), Q(1, 4), Q(1, 2)]
    plus_odd = [set(), {1}, {0, 1}]
    minus_dual = [{0}, {0, 1}, {0}]
    rates = [sum((w for w, lm in zip(probs, minus_dual) if odd & lm), Q(0))
             for odd in plus_odd]
    assert rates == [0, Q(1, 4), 1]
    n += 1
    for f in product(range(-3, 4), repeat=3):
        j = sum(w * x * r for w, x, r in zip(probs, f, rates))
        jj = sum(w * x * int(bool(o & lm)) * v for w, x, o in zip(probs, f, plus_odd)
                 for v, lm in zip(probs, minus_dual))
        assert j == jj
        assert j*j <= sum(w*r for w,r in zip(probs,rates)) * sum(w*r*x*x for w,r,x in zip(probs,rates,f))
        n += 2
    print(f'{n} exact assertions PASS; {repaired} fixed-switch false obstructions repaired')


if __name__ == '__main__':
    run()
