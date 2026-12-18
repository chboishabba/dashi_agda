from itertools import product, combinations
from collections import defaultdict
from fractions import Fraction as Q

checks = 0

def check(value):
    global checks
    assert value
    checks += 1


def geometry(lengths, planes):
    sites = list(product(*(range(n) for n in lengths)))
    def step(x, i, s=1):
        y = list(x)
        y[i] = (y[i] + s) % lengths[i]
        return tuple(y)
    def sep(x):
        return any(x[i] in planes[i] for i in range(4))
    def cell(x):
        assert not sep(x)
        return tuple(max((p for p in planes[i] if p < x[i]), default=max(planes[i])) for i in range(4))
    def owner(e):
        x, i = e
        y = step(x, i)
        a = {cell(z) for z in (x, y) if not sep(z)}
        check(len(a) <= 1)
        return next(iter(a), None)
    edges = [(x, i) for x in sites for i in range(4)]
    owners = {e: owner(e) for e in edges}
    pinned = {e for e in edges if owners[e] is not None and sep(e[0])}
    faces = defaultdict(set)
    for e in pinned:
        x, i = e
        check([j for j in range(4) if x[j] in planes[j]] == [i])
        faces[(owners[e], i)].add(e)
    actual = defaultdict(set)
    for x in sites:
        for i, j in combinations(range(4), 2):
            p = [(x, i), (step(x, i), j), (step(x, j), i), (x, j)]
            o = {owners[e] for e in p if owners[e] is not None}
            check(len(o) <= 1)
            active = set(p) & pinned
            check(len(active) <= 2)
            if len(active) == 2:
                e, f = tuple(active)
                check(owners[e] == owners[f])
            for e in active:
                actual[e].add(frozenset(p))
    for e in pinned:
        x, i = e
        check(len(actual[e]) == 6)
        neighbours = []
        for j in range(4):
            if j != i:
                for s in (-1, 1):
                    f = (step(x, j, s), i)
                    if f in pinned:
                        check(owners[e] == owners[f])
                        neighbours.append(f)
                    else:
                        check(owners[f] is None)
                        if s == -1:
                            # At a lower transverse boundary the active edge turns.
                            turn = (step(step(x, j, -1), i), j)
                            check(turn in pinned and owners[turn] == owners[e])
                            neighbours.append(turn)
        found = [next(iter((p & pinned) - {e})) for p in actual[e] if len(p & pinned) == 2]
        check(set(neighbours) == set(found) and len(neighbours) == len(found))
    return len(pinned), len(faces)

for lengths, planes in [
    ((4,4,4,4), ((0,2),)*4),
    ((5,6,4,7), ((0,2),(0,3,5),(0,),(0,2,5))),
    ((3,4,5,6), ((0,1),(0,),(0,2),(0,3))),
    ((5,5,5,5), ((1,3),)*4),
    ((3,3,3,3), ((0,1,2),)*4),
]:
    geometry(lengths, planes)

# Rational dyadic budget: N(t)/n <= C t^(3/2)+b for t>=delta;
# with t=4^-j, each band's trace/size bound N(t)/(t/4).
for J in range(1, 12):
    for K in range(J, 14):
        b = Q(1, 8**K)
        total = sum((4 * (Q(1, 2**j) + b * 4**j) for j in range(J, K+1)), Q(0))
        check(total <= 8 * Q(1, 2**J) + 6 * b * 4**K)

print(f'{checks} exact assertions PASS')
