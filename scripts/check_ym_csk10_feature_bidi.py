#!/usr/bin/env python3
"""Exact TG141 feature-acquisition -> GB3 forward-floor checks.

The effective cost models m^T C^dagger m.  This script checks only the
composition of the two inequalities on one normalization; it does not claim
the physical feature certificate.
"""

from fractions import Fraction as Q
from itertools import product


def check(condition, message):
    if not condition:
        raise AssertionError(message)


checks = 0
for Dn, dn, costn, slackn in product(range(1, 9), range(1, 5), range(0, 20), range(0, 4)):
    D = Q(Dn, 2)
    delta = Q(dn, 8)
    cost = Q(costn, 16)
    E = 4 * cost + Q(slackn, 32)
    if delta * D <= cost:
        check(4 * delta * D <= E, (D, delta, cost, E))
        checks += 1

# A static additive feature may have the correct signed response while its
# transport cost grows like D^2/E.  This is the exact slow-witness negative
# control: sign alone does not provide a uniform floor.
D = Q(1)
E = Q(1, 100)
static_cost_lower_bound = D * D / E
check(static_cost_lower_bound == Q(100), static_cost_lower_bound)
check(static_cost_lower_bound > Q(10), "static cost should diverge on the slow control")
checks += 2

# Changing the denominator invalidates the same-witness feature certificate.
other_D = Q(2)
effective = Q(1, 4)
delta = Q(1, 4)
check(delta * D <= effective, "own-witness feature certificate")
check(not (4 * delta * other_D <= 4 * effective), "different normalization negative control")
checks += 2

print(f"{checks} exact feature-bidi checks PASS")
print("same-witness TG141 feature certificate: OPEN")
print("static additive transport-cost route: NEGATIVE CONTROL")
