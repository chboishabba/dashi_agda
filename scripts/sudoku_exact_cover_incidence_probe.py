#!/usr/bin/env python3
"""Independent arithmetic probe only; not product/solver semantics.
Executed locally 2026-12-08: orders 1,2,3,4; 331776 row-permutation
4x4 boards checked; 288 valid. Does not execute Rust or Agda.
"""
from itertools import permutations, product
from collections import Counter

for order in [1, 2, 3, 4]:
    n = order * order
    m = n * n

    def incidence(r, c, d):
        return (r*n+c, m+r*n+d, 2*m+c*n+d,
                3*m+((r//order)*order+c//order)*n+d)

    counts = Counter(q for r, c, d in product(range(n), repeat=3)
                     for q in incidence(r, c, d))
    assert len(counts) == 4*m and set(counts.values()) == {n}
    print(f"order={order} candidates={n**3} fibres={4*m} incidences={sum(counts.values())}")
    if order == 2:
        ps = list(permutations(range(n)))
        valid = 0
        for rows in product(ps, repeat=n):
            direct = (
                all(len({rows[r][c] for r in range(n)}) == n
                    for c in range(n))
                and all(len({rows[r][c] for r in range(br, br+order)
                             for c in range(bc, bc+order)}) == n
                        for br in range(0, n, order)
                        for bc in range(0, n, order)))
            counter = Counter(q for r, c in product(range(n), repeat=2)
                              for q in incidence(r, c, rows[r][c]))
            cover = len(counter) == 4*m and all(v == 1 for v in counter.values())
            assert direct == cover
            valid += cover
        assert valid == 288
        print(f"4x4 row-permutation boards={len(ps)**n}, exact-cover equivalence verified, valid={valid}")
