"""Synthetic observer and disruption controls, not field evidence or kernel acceptance."""
from itertools import product
import json
import sympy as sp


def difference(expected, reported):
    if reported is None:
        return None
    if expected < 0 or reported < 0:
        raise ValueError('negative stock')
    return reported - expected


def reopen(edges, changed):
    affected = {changed}
    while True:
        more = affected | {b for a, b in edges if a in affected}
        if more == affected:
            return affected
        affected = more


def run():
    counts = dict(symbolic=0, signed=0, local=0, missing=0,
                  shock=0, robust=0, reopening=0)
    x, y, g, loss = sp.symbols('x y g loss')
    assert sp.expand((x+g-y-loss).subs(y, x+g-loss)) == 0
    counts['symbolic'] += 1
    for x, y in product(range(65), repeat=2):
        d = difference(x, y)
        gain, loss = max(d, 0), max(-d, 0)
        assert x + gain == y + loss
        assert gain * loss == 0
        assert (d == 0) == (x == y)
        counts['signed'] += 1
    for x, y, a, b in product(range(9), repeat=4):
        ds = (difference(x, a), difference(y, b))
        assert sum(ds) == a+b-x-y
        if x+y == a+b and (x,y) != (a,b):
            assert ds[0] != 0 and ds[1] != 0 and ds[0] == -ds[1]
        counts['local'] += 1
    for x in range(65):
        assert difference(x, None) is None
        assert difference(x, 0) == -x
        counts['missing'] += 1
    # A synthetic external event changes stock regardless of planned permission.
    # Admission labels affect neither preservation of reports nor arithmetic.
    for initial, planned, arrived, documented in product(range(5), range(5), range(5), (False,True)):
        actual = arrived
        receipt = (initial, planned, actual if documented else None)
        assert receipt[2] == (actual if documented else None)
        assert difference(planned, receipt[2]) == (actual-planned if documented else None)
        counts['shock'] += 1
    # Three hypotheses; each has a declared per-coordinate outcome difference.
    # No vacuous success for an empty live set; refinement retains universal
    # no-worse if nonempty, but not necessarily the strict-improvement witness.
    for deltas in product((-1,0,1), repeat=3):
        for old, new in product(range(8), repeat=2):
            if new & ~old:
                continue
            def robust(mask):
                return bool(mask) and all(d >= 0 for j,d in enumerate(deltas) if mask & (1<<j))
            if robust(old) and new:
                assert robust(new)
            assert not robust(0)
            counts['robust'] += 1
    # Enumerate all directed graphs on three artifacts and compare closure
    # with repeated relational composition. No independence inference.
    pairs = tuple(product(range(3), repeat=2))
    for mask in range(512):
        edges = {edge for j,edge in enumerate(pairs) if mask & (1<<j)}
        for source in range(3):
            expected = {source}
            for _ in range(3):
                expected |= {b for a,b in edges if a in expected}
            assert reopen(edges, source) == expected
            counts['reopening'] += 1
    return counts


if __name__ == '__main__':
    print(json.dumps(run(), sort_keys=True))
