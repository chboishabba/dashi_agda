"""Exact public four-point DFT source controls; no cryptographic instance."""
from fractions import Fraction as F
from itertools import product

ZERO = (F(0), F(0))
ONE = (F(1), F(0))
ALPHA = (F(1, 2), F(0))
ROOTS = (ONE, (F(0), F(1)), (F(-1), F(0)), (F(0), F(-1)))


def add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def mul(a, b):
    return (a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0])


def transform(table, sign):
    q, width = len(table), len(table[0])
    assert q == 4
    out, additions, multiplications = [], 0, 0
    for k in range(q):
        row = []
        for j in range(width):
            value = ZERO
            for x in reversed(range(q)):
                term = mul(ALPHA, mul(ROOTS[(sign*k*x) % q], table[x][j]))
                value = add(term, value)
                additions += 1
                multiplications += 2
            row.append(value)
        out.append(tuple(row))
    return tuple(out), (additions, multiplications)


def energy(table):
    return sum(a*a+b*b for row in table for a, b in row)


def main():
    checks = 0
    for width in (1, 2, 3):
        pulse = tuple(tuple(ONE if x == 0 else ZERO for _ in range(width)) for x in range(4))
        out, counts = transform(pulse, 1)
        assert all(c == ALPHA for row in out for c in row)
        assert counts == (16*width, 32*width)
        checks += 2
        for v in product(ROOTS, repeat=4):
            table = tuple(tuple(mul(v[x], ROOTS[(x+j) % 4]) for j in range(width)) for x in range(4))
            out, counts = transform(table, 1)
            back, counts_back = transform(out, -1)
            assert back == table
            assert energy(out) == energy(table)
            assert counts == counts_back == (16*width, 32*width)
            checks += 3
    print(f'PASS {checks} exact assertions')


if __name__ == '__main__':
    main()
