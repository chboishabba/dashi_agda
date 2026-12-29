#!/usr/bin/env python3
"""Exact negative control for the P.408/P.33 quadratic-form junction.

On a four-site periodic cycle, take a mean-zero field in one bond direction
with no transverse components.  Its flat Wilson curl is zero, while its
longitudinal/divergence energy and bond norm are positive.  Therefore a
gauge-augmented P.33/Hodge floor cannot be relabelled as an original-Wilson
Gram floor without a co-closed projection or a Gram that includes the gauge
score.

This is a DASHI control, not a Clay no-go theorem.  It prevents an invalid
same-object identification in the forward BIDI edge.
"""

from fractions import Fraction as Q


checks = 0


def check(value, label):
    global checks
    assert value, label
    checks += 1


# One periodic direction, four sites, one nonzero bond component.
h = (Q(1), Q(-1), Q(1), Q(-1))
zero = (Q(0),) * 4
check(sum(h) == 0, "physical bond component is mean zero")

norm = sum(value * value for value in h)
forward = tuple(h[(i + 1) % 4] - h[i] for i in range(4))
divergence = sum(value * value for value in forward)

# With only one bond direction occupied, every antisymmetric plaquette curl
# is zero.  The longitudinal mode is visible only to the divergence/gauge
# part of the Hodge form.
curl = Q(0)
check(norm == Q(4), "bond norm is positive")
check(divergence == Q(16), "longitudinal divergence energy is positive")
check(curl == 0, "flat Wilson curl energy vanishes")

# The Hodge identity sees curl + divergence, while the original Wilson flat
# quadratic sees curl alone.
hodge = curl + divergence
check(hodge == divergence, "Hodge energy retains the longitudinal term")
check(hodge > Q(0) and curl == Q(0), "the two quadratic forms differ")
check(Q(1, 32) * norm <= hodge, "a P.33-style Hodge floor can hold")
check(not (Q(1, 32) * norm <= curl),
      "the same P.33 floor cannot be routed to the Wilson curl Gram")

print(f"P408 total-Hessian versus Wilson-Gram negative control: {checks} exact checks PASS")
print("scope: mean-zero longitudinal mode on the periodic side-four carrier")
print("required repair: co-closed physical projection or a gauge-augmented same Gram")
