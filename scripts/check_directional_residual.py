"""Independent exact observer regression; no Agda or reel parity claim."""
from fractions import Fraction as Q
from itertools import product

Z = (0, 0)
U = ((1, 0), (0, 1), (-1, -1))


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def mul(x, y):
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c-b*d


def ray(i, m):
    return tuple(m*t for t in U[i])


def coarse(x):
    a, b = x
    if a <= b:
        if b <= 0:
            return ray(2, -b)
        return ray(1, b if a <= 0 else b-a)
    if a <= 0:
        return ray(2, -a)
    return ray(0, a if b <= 0 else a-b)


def reference(x):
    values = (*x, 0)
    lo, mid, hi = sorted(values)
    return ray(values.index(hi), hi-mid)


def encode(x):
    c = coarse(x)
    return c, sub(x, c)


def decode(p):
    return add(*p)


def lifted(op, x, y):
    return encode(op(decode(x), decode(y)))


def main():
    mags = [Q(i, 2) for i in range(1, 9)]
    rays = [(0, Q(0))] + list(product(range(3), mags))
    pair_count = 0
    for (i, a), (j, b) in product(rays, repeat=2):
        x, y = ray(i, a), ray(j, b)
        expected = ray(i, a+b) if i == j else ray(i, a-b) if a >= b else ray(j, b-a)
        assert coarse(add(x, y)) == expected
        assert mul(x, y) == ray((i+j)%3, a*b)
        pair_count += 1
    states = list(product(range(-4, 5), repeat=2))
    for x in states:
        assert coarse(x) == reference(x)
        assert coarse(coarse(x)) == coarse(x)
        assert decode(encode(x)) == x
    small = [encode(x) for x in product(range(-2, 3), repeat=2)]
    for x, y, z in product(small, repeat=3):
        plus = lambda p, q: lifted(add, p, q)
        times = lambda p, q: lifted(mul, p, q)
        assert plus(plus(x, y), z) == plus(x, plus(y, z))
        assert times(times(x, y), z) == times(x, times(y, z))
        assert times(x, plus(y, z)) == plus(times(x, y), times(x, z))
    a, b, c = U
    assert coarse(add(a, b)) == Z
    assert coarse(add(coarse(add(a, b)), c)) == c
    assert coarse(add(a, coarse(add(b, c)))) == a
    assert add(add(a, b), c) == Z
    # A translation separates the coarse collision; no coarse-only addition descends.
    assert coarse(add(Z, c)) != coarse(add(add(a, b), c))
    print(f"PASS {pair_count} ordered ray pairs (addition and multiplication)")
    print(f"PASS {len(states)} coarse/reference/idempotence/reopening states")
    print(f"PASS {3*len(small)**3} lifted ring-law comparisons; collision negative control")


if __name__ == "__main__":
    main()
