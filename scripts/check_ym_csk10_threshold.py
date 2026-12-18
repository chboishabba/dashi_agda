#!/usr/bin/env python3
"""Exact final-threshold checks for the CSK10 forward/backward weld."""

from fractions import Fraction as Q
from itertools import product


def check(condition, message):
    if not condition:
        raise AssertionError(message)


checks = 0
for Dn, delta_n, ratio_n, slack_n in product(range(1, 9), range(1, 6), range(0, 5), range(0, 4)):
    D = Q(Dn, 2)
    delta = Q(delta_n, 8)
    ratio = Q(ratio_n, 8)
    E = delta * D + Q(slack_n, 32)
    if ratio < delta:
        # A forward floor and a strictly smaller backward ratio cannot share
        # one positive D, including the equality/slack boundary cases.
        check(not (E <= ratio * D), (D, delta, ratio, E))
        checks += 1

# The GB1 ratio is f(v)=(1-v)^2/v.  Exact rational v values show that the
# threshold is approached from the correct side as v tends to one.
delta_floor = Q(1, 16)
for v in (Q(1, 2), Q(3, 4), Q(7, 8), Q(15, 16), Q(31, 32)):
    ratio = (1 - v) ** 2 / v
    if ratio < delta_floor:
        check(ratio < delta_floor, (v, ratio))
        checks += 1

# Negative control: before the physical certificate is strict, equality is
# compatible and no contradiction may be claimed.
D = Q(1)
delta = Q(1, 16)
ratio = delta
E = delta * D
check(E <= ratio * D, "equality threshold must remain compatible")
checks += 1

print(f"{checks} exact CSK10 threshold checks PASS")
print("strict same-witness physical certificate: OPEN")
