#!/usr/bin/env python3
"""Exact regression for the CSK10 L5 signed-budget compiler."""

from fractions import Fraction as Q


ROWS = [
    # D, V, E, gross, moving, normalization, collective, asymptotic
    (Q(5), Q(2), Q(8), Q(1, 5), Q(1, 100), Q(1, 100), Q(1, 100), Q(1, 100)),
    (Q(7), Q(3), Q(13), Q(1, 7), Q(1, 140), Q(1, 140), Q(1, 140), Q(1, 140)),
]


def check(row):
    D, V, E, gross, move, norm, collective, asym = row
    net = gross - move - norm - collective - asym
    assert D > 0 and net > 0
    assert gross * D <= V + (collective + asym) * D
    assert net * D <= V
    assert 4 * V <= E
    assert move + norm + asym <= net / 2


for row in ROWS:
    check(row)

bad = list(ROWS[0])
bad[6] = Q(2)
try:
    check(tuple(bad))
except AssertionError:
    pass
else:
    raise AssertionError("unpaid collective loss escaped the L5 budget")

print(f"{len(ROWS)} exact L5 budget-compilation checks PASS")
print("collective physical margin: OPEN (rawReserve remains an analytical premise)")
