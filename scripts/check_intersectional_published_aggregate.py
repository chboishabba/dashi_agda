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


# Rounded reported OEF Table 2 metrics: conditional on same denominators
# and conventional binary BA, implied specificity must intersect [0, 1].
from fractions import Fraction as F
oef_rows = [(42,611), (52,639), (62,931), (60,722), (58,561)]
valid = []
for recall, ba in oef_rows:
    lo = 2*F(2*ba-1,2000)-F(2*recall+1,200)
    hi = 2*F(2*ba+1,2000)-F(2*recall-1,200)
    valid.append(lo <= 1 and hi >= 0)
assert valid == [True, True, False, True, True]

checks = 0
for n in range(1,41):
    for m in range(1,n+1):
        for t in range(n+1):
            feasible = [g for g in range(m+1) if 0 <= t-g <= n-m]
            assert feasible == list(range(max(0,t-(n-m)),min(m,t)+1))
            checks += 1
assert checks == 22960

# Synthetic grouped support profiles, not official MSPSS scoring.
support_by_total = defaultdict(set)
for profile in product(range(4),repeat=3):
    support_by_total[sum(profile)].add(profile)
assert len(support_by_total) == 10
assert sum(map(len,support_by_total.values())) == 64
assert sum(len(v)>1 for v in support_by_total.values()) == 8
print("PASS: OEF rounding firewall, 22960 subgroup bounds, 64 support profiles")
