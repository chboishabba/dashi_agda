#!/usr/bin/env python3
"""Exact finite regression for the indexed CSK10 producer boundary.

This checks the representation weld only.  It deliberately does not claim a
uniform physical reserve; the witness rows are supplied as exact rationals.
"""

from fractions import Fraction as Q


ROWS = [
    # D, V, E, delta, normalization, moving, normalization, asymptotic
    (Q(5), Q(2), Q(8), Q(1, 5), Q(5), Q(1, 40), Q(1, 40), Q(1, 40)),
    (Q(7), Q(3), Q(13), Q(1, 7), Q(7), Q(1, 56), Q(1, 56), Q(1, 56)),
    (Q(11), Q(5), Q(21), Q(1, 11), Q(11), Q(1, 88), Q(1, 88), Q(1, 88)),
]


def check_row(row):
    D, V, E, delta, normalization, moving, norm_residual, asymptotic = row
    assert D > 0 and delta > 0 and normalization > 0
    assert D == normalization
    assert moving >= 0 and norm_residual >= 0 and asymptotic >= 0
    assert moving + norm_residual + asymptotic <= delta / 2
    assert delta * D <= V
    assert 4 * V <= E
    assert 4 * delta * D <= E


for row in ROWS:
    check_row(row)

# A witness changed only at normalization must not pass the same-object weld.
bad = list(ROWS[0])
bad[4] += 1
try:
    check_row(tuple(bad))
except AssertionError:
    pass
else:
    raise AssertionError("mismatched normalization escaped the weld")

print(f"{len(ROWS)} exact indexed-family projection checks PASS")
print("uniform physical reserve: OPEN (premise intentionally not inferred)")
