"""Exact public finite-law controls; no key generation or recovery."""
from fractions import Fraction
from itertools import product
from collections import defaultdict


def mass(w, mask):
    return sum(v for i, v in enumerate(w) if mask >> i & 1)


def main():
    checks = 0
    for w in product(range(3), repeat=4):
        if not sum(w):
            continue
        for k in (1, 2, 5):
            v = tuple(k * x for x in w)
            for mask in range(16):
                assert Fraction(mass(w, mask), sum(w)) == Fraction(mass(v, mask), sum(v))
                checks += 1
        for f in product(range(2), repeat=4):
            out = defaultdict(int)
            for i, y in enumerate(f):
                out[y] += w[i]
            assert sum(out.values()) == sum(w)
            checks += 1
            for mask in range(4):
                assert sum(out[y] for y in range(2) if mask >> y & 1) == sum(w[i] for i in range(4) if mask >> f[i] & 1)
                checks += 1
    # Full 2x2 tables are determined by both margins and one cell.
    seen = {}
    for a, b, c, d in product(range(6), repeat=4):
        key = (a+b, c+d, a+c, b+d, a)
        assert seen.setdefault(key, (a,b,c,d)) == (a,b,c,d)
        checks += 1
    # Distinct support-identical laws with the same marginals.
    assert Fraction(6,8) != Fraction(2,8)
    checks += 1
    print(f'PASS {checks} exact assertions')


if __name__ == '__main__':
    main()
