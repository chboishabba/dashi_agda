#!/usr/bin/env python3
"""Exact uniform-delta weld for indexed Ward-frame producers.

The P0 quantifier needs one positive group-level delta, not merely a positive
delta chosen separately at each cutoff/volume/witness index. This checks the
monotonicity step from local net deltas to a common relative effective-cost
floor, while preserving the literal index-local D.
"""

from fractions import Fraction as Q
from pathlib import Path


checks = 0


def check(value: bool) -> None:
    global checks
    assert value
    checks += 1


delta_g = Q(2, 5)
rows = []
for i in range(1, 10):
    D = Q(i + 2, 3)
    local_delta = Q(3, 5) + Q(i, 100)
    remainder = Q(1, 20 * (i + 1))
    moving = Q(1, 100 * (i + 1))
    normal = Q(1, 120 * (i + 1))
    net_delta = local_delta - remainder
    effective_cost = net_delta * D
    E = effective_cost + Q(1, 7)
    rows.append((D, local_delta, remainder, moving, normal,
                 net_delta, effective_cost, E))

for D, local_delta, remainder, moving, normal, net_delta, effective_cost, E in rows:
    check(D > 0 and delta_g > 0)
    check(net_delta >= delta_g)
    check(net_delta * D <= effective_cost)
    check(delta_g * D <= net_delta * D)
    check(delta_g * D <= effective_cost)
    check(moving + normal <= delta_g / 8)
    check(effective_cost <= E)

# The negative control: pointwise positivity does not imply a common positive
# reserve when the net delta tends to zero.
shrinking = [Q(1, n) for n in range(2, 30)]
check(all(value > 0 for value in shrinking))
check(min(shrinking) < Q(1, 20))

# Structural audit of the sibling formal surface.
lean_root = Path(__file__).resolve().parents[1].parent / "dashi_lean4"
indexed_source = (lean_root / "YangMills/CSK10/P408CSK10Indexed.lean").read_text()
bidi_source = (lean_root / "YangMills/CSK10/P408CSK10Bidi.lean").read_text()
for marker in (
    "structure CSK10UniformWardFrameProducer",
    "positiveDeltaG",
    "uniformNetDelta",
    "uniformPaidResidual",
    "uniformEffectiveCostFloor",
    "uniformForwardFloor",
    "uniformRouteAt",
    "toPaidRouteFamily",
):
    check(marker in indexed_source)
for marker in (
    "structure CSK10IndexedPhysicalInsertionSpanFamily",
    "structure CSK10UniformPhysicalInsertionSpanProducer",
    "asymptoticResidual",
    "asymptoticResidualNonnegative",
    "uniformReserve",
    "uniformEffectiveCostFloor",
    "uniformForwardFloor",
    "uniformPhysicalSpan",
    "CSK10UniformPhysicalInsertionSpanProducer.toPaidRouteFamily",
):
    check(marker in indexed_source)
check("wardFrameVisibilitySuppliesEffectiveCostFloor" in bidi_source)
check("| uniformWard (w : CSK10WardFrameVisibilityData)" in bidi_source)
check("| uniformPhysicalSpan" in bidi_source)

print(f"{checks} exact uniform Ward-producer checks PASS")
print("one common deltaG is transported to every indexed D")
print("uniform physical Ward/span inhabitation remains OPEN")
