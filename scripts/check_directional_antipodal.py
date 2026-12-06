"""Exact two-probe and transported-operation checks; not kernel acceptance."""
from fractions import Fraction as Q
from itertools import product


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def neg(x):
    return -x[0], -x[1]


def mul(x, y):
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c-b*d


def coarse(x):
    a, b = x
    values = (a, b, 0)
    _, m, h = sorted(values)
    gap = h-m
    return ((gap, 0), (0, gap), (-gap, -gap))[values.index(h)]


def probes(x):
    return coarse(x), coarse(neg(x))


def decode(p):
    return add(p[0], neg(p[1]))


def lift(op, x, y):
    return probes(op(decode(x), decode(y)))


def main():
    states = list(product([Q(i, 3) for i in range(-12, 13)], repeat=2))
    for x in states:
        assert decode(probes(x)) == x
        assert neg(probes(x)[1]) == add(x, neg(coarse(x)))
    assert len(set(map(probes, states))) == len(states)
    assert len(set(map(coarse, states))) < len(states)
    assert probes((1, 1)) != probes((0, 0))
    small = [probes(x) for x in product(range(-2, 3), repeat=2)]
    for x, y, z in product(small, repeat=3):
        plus = lambda p, q: lift(add, p, q)
        times = lambda p, q: lift(mul, p, q)
        assert plus(plus(x, y), z) == plus(x, plus(y, z))
        assert times(times(x, y), z) == times(x, times(y, z))
        assert times(x, plus(y, z)) == plus(times(x, y), times(x, z))
    print(f"PASS {len(states)} rational antipodal reopenings and residual identities")
    print(f"PASS {len(states)} distinct paired observations; {len(set(map(coarse, states)))} coarse-only codes")
    print(f"PASS {3*len(small)**3} lifted law comparisons")


if __name__ == "__main__":
    main()
