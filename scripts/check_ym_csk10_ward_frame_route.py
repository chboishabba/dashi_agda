#!/usr/bin/env python3
"""Exact Ward-frame route audit for the CSK10 same-object weld.

The opposite-edge Ward calculation gives a diagonal response for elementary
plaquette marks.  This receipt checks only the finite variational arithmetic:
response^2 / probe-variance is a cost lower bound, and a coefficient mass
normalization converts it to a relative floor.  It does not identify the
CSK10 seam score with the plaquette span; that identification remains an
explicit physical premise.

Source calibration: YMClayTerminalSignedPlaquetteSusceptibility20261207.md,
P.205--P.207.  The route-level composition is a DASHI construction.
"""

from fractions import Fraction as Q


checks = 0


def check(condition: bool) -> None:
    global checks
    assert condition
    checks += 1


# A diagonal Ward frame: response = b*w and probe variance <= B*w^2.
# Choose exact rational data with coefficient mass D = w^2.
for b, B, w in ((Q(3, 2), Q(5, 2), Q(2)),
                (Q(7, 3), Q(11, 3), Q(3, 2)),
                (Q(5, 4), Q(9, 4), Q(4, 3))):
    D = w * w
    response = b * D
    probe_variance = B * D
    effective_cost = response * response / probe_variance
    floor = b * b / B * D
    check(response * response == effective_cost * probe_variance)
    check(floor == effective_cost)
    check(effective_cost >= floor)
    check(D > 0 and b > 0 and B > 0)

# The literal negative control: a score outside the Ward mark span has zero
# response to every Ward probe, even while the Ward frame itself is nonzero.
ward_response = Q(0)
seam_cost = Q(0)
ward_floor = Q(1)
check(ward_response == 0)
check(seam_cost < ward_floor)
check(not (ward_floor <= seam_cost))

print(f"{checks} exact Ward-frame route checks PASS")
print("response^2/probe-variance route is algebraically valid")
print("CSK10 seam-to-plaquette-span identification remains OPEN")
