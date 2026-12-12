#!/usr/bin/env python3
"""Exact finite controls, not participant data or official IBQ scoring."""
from itertools import product
from collections import defaultdict

COUNTS = [101, 126, 146, 100, 115, 26, 15]
N, DOUBLE = 584, 45

for k in range(DOUBLE + 1):
    pairs = [(1, 2)] * k + [(0, 3)] * (DOUBLE - k)
    singles = COUNTS.copy()
    for a, b in pairs:
        singles[a] -= 1
        singles[b] -= 1
    assert min(singles) >= 0
    rows = [(i,) for i, n in enumerate(singles) for _ in range(n)] + pairs
    assert len(rows) == N
    assert sum(len(r) == 2 for r in rows) == DOUBLE
    assert [sum(i in r for r in rows) for i in range(7)] == COUNTS
    assert sum(1 in r and 2 in r for r in rows) == k

# Analytic 3+9 partition of twelve endorsement coordinates;
# not an estimated factor structure or an authorised scoring method.
by_total = defaultdict(set)
for x in product((0, 1), repeat=12):
    by_total[sum(x)].add((sum(x[:3]), sum(x[3:])))
assert len(by_total) == 13
assert sum(len(v) > 1 for v in by_total.values()) == 11
assert sum(map(len, by_total.values())) == 40
assert by_total[3] == {(0, 3), (1, 2), (2, 1), (3, 0)}
print("PASS: 46 aggregate-compatible completions; 4096 binary profiles; 11 ambiguous total classes")
