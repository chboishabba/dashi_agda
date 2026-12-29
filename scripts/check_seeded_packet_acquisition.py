#!/usr/bin/env python3
"""Explicit finite packet acquisition and quotient-lifting reference controls."""
from itertools import product


def prune(sizes, edges, allowed):
    current = tuple(frozenset(s) for s in allowed)
    while True:
        nxt = [set(s) for s in current]
        for a, b, f in edges:
            nxt[a].intersection_update(x for x in current[a] if f[x] in current[b])
            nxt[b].intersection_update(f[x] for x in current[a])
        nxt = tuple(map(frozenset, nxt))
        if nxt == current:
            return nxt
        current = nxt


def viable(p, seed):
    c, x = seed
    return all(p) and x in p[c]


def remove(p, c, x):
    return tuple(s - {x} if d == c else s for d, s in enumerate(p))


def acquire(sizes, edges, seed, allowed):
    greatest = prune(sizes, edges, allowed)
    if not viable(greatest, seed):
        return None
    minimal = greatest
    for c, s in enumerate(greatest):
        for x in sorted(s):
            trial = prune(sizes, edges, remove(minimal, c, x))
            if viable(trial, seed):
                minimal = trial
    mandatory = tuple(frozenset(x for x in s if not viable(
        prune(sizes, edges, remove(greatest, c, x)), seed))
        for c, s in enumerate(greatest))
    return greatest, minimal, mandatory


def subsets(n):
    return [frozenset(x for x in range(n) if mask >> x & 1) for mask in range(1 << n)]


def coherent(edges, p):
    return all(p) and all({f[x] for x in p[a]} == p[b] for a, b, f in edges)


def included(p, q):
    return all(a <= b for a, b in zip(p, q))


cases = feasible = no_least = 0
for sizes, shape in [((3, 2), ((0, 1), (0, 1))),
                     ((2, 2), ((0, 1), (1, 0), (0, 1))),
                     ((2, 2, 2), ((0, 1), (0, 2), (1, 2))),
                     ((2,), ((0, 0), (0, 0)))]:
    universe = tuple(frozenset(range(n)) for n in sizes)
    candidates = list(product(*(subsets(n) for n in sizes)))
    for tables in product(*(product(range(sizes[b]), repeat=sizes[a]) for a,b in shape)):
        edges = [(a,b,f) for (a,b),f in zip(shape,tables)]
        packets = [p for p in candidates if coherent(edges,p)]
        for allowed in candidates:
            for c,n in enumerate(sizes):
                for x in range(n):
                    seed = (c,x)
                    matches = [p for p in packets if included(p,allowed) and viable(p,seed)]
                    out = acquire(sizes,edges,seed,allowed)
                    cases += 1
                    assert (out is not None) == bool(matches)
                    if not matches:
                        continue
                    feasible += 1
                    g,m,k = out
                    assert g == tuple(frozenset.union(*(p[d] for p in matches)) for d in range(len(sizes)))
                    assert m in matches and not any(p != m and included(p,m) for p in matches)
                    assert k == tuple(frozenset.intersection(*(p[d] for p in matches)) for d in range(len(sizes)))
                    least = coherent(edges,k)
                    assert least == any(all(included(p,q) for q in matches) for p in matches)
                    no_least += not least

# Actual two-parallel-send obstruction from AlternativePreimages.
edges = [(0,1,(0,1,1)), (0,1,(1,0,0))]
g,m,k = acquire((3,2),edges,(0,0),({0,1,2},{0,1}))
assert k == (frozenset({0}),frozenset({0,1})) and not coherent(edges,k)

# Exhaustive one-edge commuting quotients with 3 source and 3 target
# fine values, both coarse fibres of size 2. Require surjective observers.
commuting = lifting = pull_checks = failures = 0
for f, p, q, h in product(product(range(3),repeat=3), product(range(2),repeat=3),
                          product(range(2),repeat=3), product(range(2),repeat=2)):
    if len(set(p))!=2 or len(set(q))!=2 or not all(h[p[x]]==q[f[x]] for x in range(3)):
        continue
    commuting += 1
    lift = all(any(p[x]==z and f[x]==y for x in range(3))
               for z,y in product(range(2),range(3)) if h[z]==q[y])
    lifting += lift
    fine_edges=[(0,1,f)]; coarse_edges=[(0,1,h)]
    def pull(s):
        return (frozenset(x for x in range(3) if p[x] in s[0]),
                frozenset(y for y in range(3) if q[y] in s[1]))
    for allowed in product(subsets(2),repeat=2):
        a=prune((3,3),fine_edges,pull(allowed))
        b=pull(prune((2,2),coarse_edges,allowed))
        assert included(a,b)
        if lift:
            assert a==b
            pull_checks += 1
        else:
            failures += a!=b
assert failures > 0 and lifting > 0
# Nontrivial loss control uses a constant observation on conflicting sends.
fine = [(0,1,(0,)),(0,1,(1,))]
assert not any(coherent(fine,p) for p in product(subsets(1),subsets(2)))
assert coherent([(0,1,(0,)),(0,1,(0,))],({0},{0}))
print(f'PASS: {cases} seeded candidate cases; {feasible} feasible; {no_least} without least')
print(f'PASS: {commuting} commuting quotients; {lifting} predecessor-complete; {pull_checks} exact pullback checks; {failures} mismatches without lifting')
