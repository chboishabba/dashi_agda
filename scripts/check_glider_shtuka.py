"""DASHI extension of the JMD/Conway SSP15 compiler, master 95ecd8fc5e33.
See Docs/proofs/GliderShtuka.md for the GL1 convention and proof.
Run with ordinary Python 3. No dependency outside the repository.
"""
from itertools import product
from collections import Counter
from check_ssp15_life_compiler_20261212 import (
    P, F, G, step, shift, lane, evolve, decode, literal,
)
from ssp15_life_pattern_20261212 import Pattern


def square(a):
    # F_2[z]/(z^4+z+1), low bit first
    b = sum(((a >> i) & 1) << (2*i) for i in range(4))
    while b >= 16:
        b ^= 0b10011 << (b.bit_length()-5)
    return b


def transport(section):
    c, u, v = section  # c t^u (t+1)^v
    return square(c), u+1, v+1


def normal(cells):
    x, y = min(i for i, j in cells), min(j for i, j in cells)
    return frozenset(shift(cells, -x, -y)), x, y


def orbit():
    phases = {}
    cells, c = G, 2
    for r in range(4):
        shape, x, y = normal(cells)
        assert shape not in phases and c not in [p[0] for p in phases.values()]
        phases[shape] = c, r, x, y
        cells, c = step(cells), square(c)
    assert c == 2 and cells == shift(G, 1, 1)
    return phases


PHASES = orbit()


def encode(cells):
    shape, x, y = normal(cells)
    c, r, dx, dy = PHASES[shape]
    return c, 4*(x-dx)+r, 4*(y-dy)+r


def recover(section):
    c, u, v = section
    for shape, (a, r, dx, dy) in PHASES.items():
        if c == a and u % 4 == v % 4 == r:
            return shift(shape, (u-r)//4+dx, (v-r)//4+dy)
    raise ValueError("outside encoded orbit")


def charges(e):
    # Two primitive positive-register conservation laws, plus passive axes.
    a, b, c, d, f, g, h = e[:7]
    return (a+c+f+h, b+d+g+h, *e[7:])


def mul(a, b):
    out = 0
    while b:
        if b & 1:
            out ^= a
        a <<= 1
        b >>= 1
    return out


def divide(a, b):
    assert b
    q = 0
    while a.bit_length() >= b.bit_length():
        j = a.bit_length()-b.bit_length()
        a ^= b << j
        q |= 1 << j
    return q, a


# First 15 irreducibles of degree 2..6 in bit order, coprime to t(t+1).
PLACES = tuple(a for a in range(4, 128)
               if all(divide(a, b)[1] for b in
                      range(2, 1 << (1+(a.bit_length()-1)//2))))[:15]


def register(e):
    assert len(e) == len(PLACES)
    m = 1
    for a, power in zip(PLACES, e):
        for _ in range(power):
            m = mul(m, a)
    return m


def rule_factor(n):
    e = tuple(int(n % q == 0) for q in P)
    from math import prod
    assert prod(q for q, b in zip(P, e) if b) == n
    return register(e)


RULES = tuple((rule_factor(a), rule_factor(b)) for a, b in F)


def guarded(m):
    for r, (a, b) in enumerate(RULES):
        q, rem = divide(m, b)
        if not rem:
            return r, mul(q, a)
    return len(RULES), m


def reopen(r, m):
    if r == len(RULES):
        return m
    a, b = RULES[r]
    q, rem = divide(m, a)
    assert not rem
    return mul(q, b)


def candidates(m):
    """Recompute possible predecessors from output alone, in rule order."""
    for r, (a, b) in enumerate(RULES + ((1, 1),)):
        q, rem = divide(m, a)
        if rem:
            continue
        x = mul(q, b)
        # m is known to have only register factors. Reject repeated factors.
        if any(divide(x, mul(f, f))[1] == 0 for f in PLACES):
            continue
        if guarded(x) == (r, m):
            yield x


def main():
    if not __debug__:
        raise RuntimeError("tests require Python assertions")
    p = Pattern.compile(F)
    width = max(len(t) for t, _ in p.rails)
    assert p.pitch > 2*p.ticks + 12*width + 12
    cells, section = G, encode(G)
    for k in range(p.ticks+1):
        for x, y in [(0, 0), (-103, 9), (7, -111)]:
            placed = shift(cells, x, y)
            c, u, v = section
            assert encode(placed) == (c, u+4*x, v+4*y)
            assert recover(encode(placed)) == placed
            assert transport(encode(placed)) == encode(step(placed))
        cells, section = step(cells), transport(section)
    clock = encode(G)
    for _ in range(p.ticks):
        clock = transport(clock)
    target = recover(clock)
    assert target == evolve(G, p.ticks)
    assert target == shift(G, 92, 92)
    try:
        recover((2, 1, 1))
    except ValueError:
        pass
    else:
        raise AssertionError("wrong phase accepted")

    # Physical table includes leftover reverse gliders. Never test nonemptiness.
    table = {}
    for w in range(width+1):
        term = tuple((i, 1) for i in range(w))
        for mask in product((0, 1), repeat=w):
            end = evolve(lane(term, mask), p.ticks)
            signal = target <= end
            assert signal == all(mask)
            table[mask] = signal

    # Joint macrostep. Store t and t+1 orders separately from register
    # polynomials. Only the last tick includes the selected multiplier.
    assert p.ticks == 368
    before = encode(evolve(G, p.ticks-1))
    counts = Counter()
    fibres = Counter()
    tags = {}
    for bits in product((0, 1), repeat=len(P)):
        signals = [table[tuple(bits[i] == b for i, b in t)] for t, _ in p.rails]
        r, out = decode(p.rails, signals)
        assert (r, out) == literal(bits)
        assert charges(bits) == charges(out)
        m = register(bits)
        ordinal, image = guarded(m)
        assert (transport(before), ordinal, image) == (clock, r, register(out))
        assert reopen(ordinal, image) == m
        choices = tuple(candidates(image))
        trit = choices.index(m)
        assert trit < 3 and (image, trit) not in tags
        tags[image, trit] = m
        fibres[image] += 1
        counts[r] += 1
    # Non-injectivity survives restricting to legal squarefree inputs.
    def read(n):
        return literal(tuple(int(n % q == 0) for q in P))
    assert read(14)[1] == read(65)[1] and read(14)[0] != read(65)[0]
    assert read(10)[1][2] == 2  # outside next Boolean input
    assert len(PLACES) == 15
    assert Counter(fibres.values()) == {1: 23808, 2: 2560, 3: 1280}
    assert tuple(candidates(rule_factor(187))) == tuple(map(rule_factor, (66, 85, 187)))
    for (image, trit), original in tags.items():
        assert tuple(candidates(image))[trit] == original
    print("output multiplicities", sorted(Counter(fibres.values()).items()))
    print("places", PLACES)
    print("phases", len(PHASES), "lane masks", len(table),
          "inputs", sum(counts.values()), "rules and halt", sorted(counts.items()))


if __name__ == "__main__":
    main()
