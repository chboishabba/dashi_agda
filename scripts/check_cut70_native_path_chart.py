#!/usr/bin/env python3
"""Independent exact model of the native cylinder/path chart, not Agda execution."""
from itertools import product
from collections import Counter

DIGITS = (3, 6, 9)
AXIS = {3: 0, 6: 1, 9: 2}


def prepend(a, p):
    if not p:
        return ((), a)
    parent, child = p
    return (prepend(a, parent), child)


def to_radix(p):
    return prepend(AXIS[p[0]], to_radix(p[1:])) if p else ()


def from_radix(p):
    if not p:
        return ()
    parent, child = p
    return from_radix(parent) + (DIGITS[child],)


def flatten(p):
    if not p:
        return ()
    parent, child = p
    return flatten(parent) + (child,)


def neighbours(p):
    # Original balanced grid convention: one coordinate changes by +/-1,
    # never an endpoint wrap. Return the directed neighbouring addresses.
    for i, v in enumerate(p):
        for w in (v-1, v+1):
            if 0 <= w < 3:
                yield p[:i] + (w,) + p[i+1:]


def native_neighbours(p):
    if not p:
        return
    a, b = p
    for q in native_neighbours(a):
        yield (q, b)
    if b == 0:
        yield (a, 1)
    elif b == 1:
        yield (a, 0)
        yield (a, 2)
    else:
        yield (a, 1)


def main():
    sites = edges = refinements = 0
    for d in (0, 1, 3, 6, 9):
        degrees = Counter()
        for p in product(DIGITS, repeat=d):
            native = to_radix(p)
            q = flatten(native)
            assert from_radix(native) == p
            assert q == tuple(AXIS[x] for x in p)
            assert to_radix(from_radix(native)) == native
            a = set(neighbours(q))
            b = {flatten(x) for x in native_neighbours(native)}
            assert a == b
            assert all(sum(abs(x-y) for x,y in zip(q,r)) == 1 for r in b)
            degrees[len(a)] += 1
            edges += len(a)
            sites += 1
            for digit in DIGITS:
                child = to_radix(p + (digit,))
                assert child == (native, AXIS[digit])
                assert child[0] == native
                refinements += 1
        assert sum(k*n for k,n in degrees.items()) == (4*d*3**(d-1) if d else 0)
        print(f'depth={d}: {3**d} sites; {sum(k*n for k,n in degrees.items())} directed edges')
    # Cardinality alone does not identify a path with the cyclic graph.
    assert (2,) not in set(neighbours((0,)))
    assert flatten(to_radix((3,9,6))) == (0,2,1)
    print(f'PASS {sites} sites; {edges} directed edge incidences; {refinements} refinement checks; no-wrap and ordering controls')


if __name__ == '__main__':
    main()
