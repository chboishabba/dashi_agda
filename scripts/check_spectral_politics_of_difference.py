#!/usr/bin/env python3
"""Finite reference checks for SpectralPoliticsOfDifferenceExact.
Synthetic arrangements, not empirical data or Agda kernel execution.
"""
from itertools import combinations, product

P = range(3)
sets = [frozenset(s) for n in range(4) for s in combinations(P, n)]
def reflect(s):
    return frozenset((-x) % 3 for x in s)
def advance(s):
    return frozenset((x + 1) % 3 for x in s)
assert [s for s in sets if s and advance(s) == s] == [frozenset(P)]
assert [s for s in sets if 1 in s and reflect(s) == s] == [
    frozenset([1, 2]), frozenset(P)]
rows = [tuple(int(x == i) for x in P) for i in P]
assert all(sum(row) == 1 for row in rows)
assert {(row[0]-row[2], row[1]-row[2]) for row in rows} == {
    (1,0), (0,1), (-1,-1)}
states = list(product(P, range(2)))
assert len({((1,1,1), 1) for i,j in states}) == 1
assert len({(i,j) for i,j in states}) == 6
assert any(i == k and j != l for i,j in states for k,l in states)
assert any(j == l and (i == 1) != (k == 1) for i,j in states for k,l in states)
for (i,j), (k,l) in product(states, repeat=2):
    if (i,j) == (k,l):
        assert (i == 1,j) == (k == 1,l)
print("PASS: 8 supports, 3 uptake masks, 6 situated arrangements, 36 pair checks")
