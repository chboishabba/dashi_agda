#!/usr/bin/env python3
"""Exact selected Pleccative/SSP/Golay-message/F4 consumer reference.

The 729 family is all six independent commutative nonzero sign entries,
not the TIN 003 joint addition/multiplication enumeration. Run locally:
python -m scripts.check_pleccative_antipodal_rule_space
No CI, floating arithmetic, or proof-kernel acceptance.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product, permutations
from scripts.r2p2_27x27_orbit365_weighted_convolution import (
    PAIRS, pair_canonical, neg,
)

SIGNS = range(3)
TRITS = (-1, 0, 1)
CELLS = ((0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2))
INDEX = {p: i for i, p in enumerate(CELLS)}
TABLES = tuple(product(SIGNS, repeat=6))
PERMS = tuple(permutations(SIGNS))


def bal(x):
    return (x + 1) % 3 - 1


def opp(x):
    return tuple(-v for v in x)


def orbit(x):
    return min(x, opp(x))


def chart(x):
    a, b = x
    return a - b, a


def reopen(x):
    u, v = x
    return v, v - u


def rotate(x):
    u, v = x
    return -v, u - v


def reduce3(x):
    return tuple(map(bal, x))


def check_chart():
    nine = tuple(product(TRITS, repeat=2))
    assert len({orbit(x) for x in nine}) == 5
    rho = {orbit(x): orbit(reduce3(rotate(x))) for x in nine}
    assert len(rho) == 5
    assert sum(x == y for x, y in rho.items()) == 2
    assert all(rho[rho[rho[x]]] == x for x in rho)
    assert rho[orbit((1, 1))] == orbit((1, 0))
    assert rho[orbit((1, 0))] == orbit((0, 1))
    assert rho[orbit((0, 1))] == orbit((1, 1))
    for x in nine:
        y = reduce3(chart(x))
        assert reduce3(reopen(y)) == x
        assert reduce3(chart(opp(x))) == opp(y)
        assert reduce3(chart(rotate(x))) == reduce3(rotate(chart(x)))
        assert reduce3(rotate(rotate(rotate(x)))) == x
        carry = (chart(x)[0] - y[0]) // 3
        assert chart(x) == (y[0] + 3 * carry, y[1])
        assert carry == {(1, -1): 1, (-1, 1): -1}.get(x, 0)
    for u, v in product((Q(i, 7) for i in range(-9, 10)), repeat=2):
        s, d = (u+v)/2, (u-v)/2
        assert (s+d, s-d) == (u, v)
        assert reopen(chart((u, v))) == (u, v)
    print("PASS 9 original SSP chart cases; 5 quotient classes, 3+1+1 action; 361 rational reconstructions")


def bishop_observe(a, b):
    return ((a + abs(a-b) - abs(b))/2, (b + abs(b-a) - abs(a))/2)


def check_real_chambers():
    chamber_hits = 0
    grid = tuple(Q(i, 7) for i in range(-9, 10))
    for a, b in product(grid, repeat=2):
        actual = bishop_observe(a, b)
        for admitted, expected in (
            (a <= b <= 0, (b, b)),
            (b <= a <= 0, (a, a)),
            (a <= 0 <= b, (0, b)),
            (b <= 0 <= a, (a, 0)),
            (0 <= a <= b, (0, b-a)),
            (0 <= b <= a, (a-b, 0)),
        ):
            if admitted:
                assert actual == expected
                chamber_hits += 1
    rays = ((1, 0), (0, 1), (-1, -1))
    magnitudes = tuple(Q(i, 7) for i in range(10))
    for i, j, p, q in product(SIGNS, SIGNS, magnitudes, magnitudes):
        a, b = tuple(p*x+q*y for x, y in zip(rays[i], rays[j]))
        index, size = (i, p+q) if i == j else ((i, p-q) if p >= q else (j, q-p))
        assert bishop_observe(a, b) == tuple(size*v for v in rays[index])
    print(f"PASS {chamber_hits} weak-order chamber instances including ties, 900 exact directional additions")


def mul(t, a, b):
    return t[INDEX[tuple(sorted((a, b)))]]


def tabulate(f):
    return tuple(f(a, b) for a, b in CELLS)


def assoc(t):
    return all(mul(t, mul(t, a, b), c) == mul(t, a, mul(t, b, c))
               for a, b, c in product(SIGNS, repeat=3))


def latin(t):
    return all({mul(t, a, b) for b in SIGNS} == set(SIGNS) for a in SIGNS)


def unit(t):
    return any(all(mul(t, a, b) == b for b in SIGNS) for a in SIGNS)


def relabel(t, p):
    inv = tuple(p.index(a) for a in SIGNS)
    return tabulate(lambda a, b: p[mul(t, inv[a], inv[b])])


def check_tables():
    assert len(TABLES) == 729
    census = Counter()
    canon = set()
    fixed = Counter()
    latin_set = set()
    for t in TABLES:
        assert tabulate(lambda a, b: mul(t, a, b)) == t
        a, l, u = assoc(t), latin(t), unit(t)
        census.update({"assoc": a, "latin": l,
                       "assoc_latin": a and l, "unital_latin": u and l})
        if l:
            latin_set.add(t)
        rs = tuple(relabel(t, p) for p in PERMS)
        canon.add(min(rs))
        for p, x in zip(PERMS, rs):
            fixed[p] += x == t
            assert (assoc(x), latin(x), unit(x)) == (a, l, u)
            assert relabel(x, tuple(p.index(i) for i in SIGNS)) == t
    assert census == {"assoc": 63, "latin": 6, "assoc_latin": 3, "unital_latin": 3}
    assert latin_set == {tabulate(lambda a, b: (c + e*(a+b)) % 3)
                         for c in SIGNS for e in (-1, 1)}
    assert len(canon) == 129
    assert sorted(fixed.values()) == [9]*5 + [729]
    assert sum(fixed.values()) == 6*len(canon)
    # Output-only antipode is NOT simultaneous permutation conjugation.
    t = tabulate(lambda a, b: (a+b) % 3)
    anti = tuple(-v % 3 for v in t)
    assert assoc(t) and not assoc(anti) and latin(anti)
    # Actual original 27x27 address sorter, with arithmetic balanced labels.
    def pack(t):
        z = tuple(bal(v) for v in t)
        return z[:3], z[3:]
    def unpack(x):
        return tuple(v % 3 for v in x[0]+x[1])
    assert set(map(pack, TABLES)) == set(PAIRS)
    assert all(unpack(pack(t)) == t for t in TABLES)
    reps = [x for x in PAIRS if pair_canonical(x)]
    expanded = []
    for x in reps:
        y = (neg(x[0]), neg(x[1]))
        expanded.append(x)
        if x != y:
            expanded.append(y)
        assert unpack(y) == tuple(-v % 3 for v in unpack(x))
    assert len(reps) == 365 and Counter(expanded) == Counter(PAIRS)
    print("PASS 729 table roundtrips, 4374 relabelings/inverses; 63 associative, 6 Latin, 3 both")
    print("PASS six affine Latin products; S3 Burnside fixed counts 729,9,9,9,9,9 -> 129")
    print("PASS original 365-orbit address readback; output-antipode associativity counterexample")


# Independent F2[X]/(X^2+X+1) polynomial implementation:
# bit 0 = constant, bit 1 = omega; 0,1,2,3 are FIELD elements.
def fm(a, b):
    raw = (a if b & 1 else 0) ^ ((a << 1) if b & 2 else 0)
    return raw ^ 7 if raw & 4 else raw


def sq(a):
    return fm(a, a)


def star(a, b):
    return fm(3, sq(fm(a, b)))


def untwist(a):
    return sq(fm(2, a))


def divide(a, c):
    return fm(sq(a), untwist(c))


def check_f4():
    field = range(4)
    phase = (1, 2, 3)
    supplied = (2, 0, 1, 1, 0, 2)
    for a, b in product(SIGNS, repeat=2):
        assert phase[mul(supplied, a, b)] == star(phase[a], phase[b])
    for a, b in product(field, repeat=2):
        assert star(a, b) == star(b, a)
        assert untwist(star(a, b)) == fm(a, b)
        if a:
            assert star(a, divide(a, b)) == b
            assert divide(a, star(a, b)) == b
            assert sum(star(a, c) == b for c in field) == 1
    for a, b, c in product(field, repeat=3):
        assert star(a, b ^ c) == (star(a, b) ^ star(a, c))
    assert star(star(1, 1), 2) != star(1, star(1, 2))
    assert not any(all(star(a, b) == b for b in field) for a in field)
    print("PASS 9 supplied sign products, 16 isotopy/commutation cases, 12 division pairs both ways, 64 distributivity cases")


if __name__ == "__main__":
    check_chart()
    check_real_chambers()
    check_tables()
    check_f4()
