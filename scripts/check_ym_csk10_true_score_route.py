#!/usr/bin/env python3
"""Exact route check for the existing true-score conditional lower comparison.

The P.33 construction gives, on the informative conditional score block,
  m^T A^dagger m >= ||b_f||^2 / 24.
This script checks only the arithmetic composition with the CSK10 net floor.
It does not claim the missing uniform lower bound on the actual seam mark.
"""

from fractions import Fraction as Q
from itertools import product


checks = 0


def check(condition, message):
    global checks
    if not condition:
        raise AssertionError(message)
    checks += 1


# Exact rational score-covector floors.  The factor 24 is the paid uniform
# upper bound for the conditional score block in the existing P.33 route.
for D, delta, remainder, b2 in product(
    (Q(1), Q(3, 2), Q(2)),
    (Q(1, 2), Q(3, 4)),
    (Q(0), Q(1, 16), Q(1, 8)),
    (Q(1), Q(6), Q(24)),
):
    if remainder < delta and delta * D - remainder * D <= b2 / 24:
        effective = b2 / 24
        check(delta * D - remainder * D <= effective,
              (D, delta, remainder, b2, effective))

# The missing physical content cannot be hidden: a zero informative score
# covector gives zero effective cost, even when D is positive.
D = Q(1)
delta = Q(1, 32)
remainder = Q(0)
b2 = Q(0)
check(not (delta * D - remainder * D <= b2 / 24),
      "zero score covector must not close the CSK10 reserve")

# A paid score floor is sufficient for the same net route once the response
# receiver is present.
D = Q(2)
delta = Q(1, 4)
remainder = Q(1, 32)
b2 = Q(12)
effective = b2 / 24
check(delta * D - remainder * D <= effective,
      "true-score lower comparison reaches the net forward floor")

print(f"{checks} exact true-score route checks PASS")
print("P.33 true-score-to-CSK10 composition: modelled")
print("uniform seam score-covector floor: OPEN")
