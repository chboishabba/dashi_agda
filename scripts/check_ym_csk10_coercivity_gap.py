#!/usr/bin/env python3
"""Exact negative control for the missing CSK10 coercivity step.

This is an abstract positive-transfer slow family, not a Wilson proof or a
physical counterexample.  It shows that nonzero finite spectral support and
fixed upper moment bounds do not imply a uniform relative lower floor.
"""

from fractions import Fraction as Q


rows = []
for n in range(2, 22):
    q = Q(n - 1, n)          # nonzero finite contrast, q -> 1
    ratio = (1 - q) ** 2 / q  # exact TG142 crossing ratio f(q)
    far_share = Q(1, n)       # nonzero support share, but no uniform share
    rows.append((n, q, ratio, far_share))

assert all(q < 1 and q > 0 and ratio > 0 for _, q, ratio, _ in rows)
assert rows[-1][2] < Q(1, 100)
assert rows[-1][3] < Q(1, 20)

# Every row can satisfy the same harmless fixed upper bound on normalized
# moments; that upper information does not lower-bound ratio or far_share.
upper_moment_bound = Q(1)
assert all(q <= upper_moment_bound for _, q, _, _ in rows)

print(f"{len(rows)} exact slow-family coercivity-gap checks PASS")
print(f"last E/D={rows[-1][2]}, last far-share={rows[-1][3]}")
print("finite support and upper moments do not pay a uniform lower floor")
