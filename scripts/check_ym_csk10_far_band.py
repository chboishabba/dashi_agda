#!/usr/bin/env python3
"""Exact TG142 far-band-share -> forward-floor checks."""

from fractions import Fraction as Q
from itertools import product


def check(condition, message):
    if not condition:
        raise AssertionError(message)


checks = 0
for Dn, far_n, k_n, Rn, b in product(
    range(1, 9), range(0, 17), range(0, 5), range(2, 7), range(1, 5)
):
    D = Q(Dn, 2)
    Dfar = Q(far_n, 8)
    kappa = Q(k_n, 8)
    R = Q(Rn, 2)
    gain = R**b + Q(1, 1) / R**b - 2
    E = gain * Dfar + Q((Dn + far_n + k_n + b) % 5, 64)
    if kappa * D <= Dfar:
        check(gain * kappa * D <= E, (D, Dfar, kappa, R, b, E))
        checks += 1

# Positive gain is strict for R>1 and b>0.
for R in (Q(3, 2), Q(2), Q(5, 2)):
    for b in (1, 2, 4):
        gain = R**b + Q(1, 1) / R**b - 2
        check(gain > 0, (R, b, gain))
        checks += 1

# The far-share field is the real unpaid input: zero share cannot produce a
# positive floor even though the crossing gain is strictly positive.
D = Q(1)
Dfar = Q(0)
kappa = Q(1, 8)
gain = Q(1, 2)
check(not (kappa * D <= Dfar), "zero far share must fail the certificate")
checks += 1

print(f"{checks} exact TG142 far-band checks PASS")
print("uniform far-band share on the physical slow witness: OPEN")
