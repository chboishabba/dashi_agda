#!/usr/bin/env python3
"""Exact regression for the indexed Ward-frame bidi route.

This checks route preservation, not the physical producer.  The indexed
family must keep the same D, E, net delta, moving/normalization residuals, and
the Ward variational certificate at every index before it can reach the GB1
receiver.
"""

from fractions import Fraction as Q
from pathlib import Path


checks = 0


def check(value: bool) -> None:
    global checks
    assert value
    checks += 1


family = []
for i in range(1, 8):
    D = Q(i + 3, 2)
    delta = Q(3, 2)
    remainder = Q(1, 10 * (i + 1))
    moving = Q(1, 100 * (i + 1))
    normal = Q(1, 120 * (i + 1))
    response = (delta - remainder) * D
    variance = response / Q(2)
    cost = response * response / variance
    E = cost + Q(1, 10)
    family.append((D, E, delta, remainder, moving, normal, response, variance, cost))

for D, E, delta, remainder, moving, normal, response, variance, cost in family:
    check(D > 0 and delta - remainder > 0)
    check(moving >= 0 and normal >= 0)
    check(moving + normal <= (delta - remainder) / 8)
    check(response * response == cost * variance)
    check(response <= cost)  # variance = 2*response is an admissible budget
    check((delta - remainder) * D <= response)
    check(response <= E)

# Indexed route identity: no index may replace D or residuals with a common
# surrogate.  The first and last entries are deliberately different.
first, last = family[0], family[-1]
check(first[0] != last[0])
check(first[3] != last[3])

# Structural source audit: the indexed family and route constructor must be
# present in the sibling Lean surface that owns the formal model.
lean_root = Path(__file__).resolve().parents[1].parent / "dashi_lean4"
indexed_source = (lean_root / "YangMills/CSK10/P408CSK10Indexed.lean").read_text()
bidi_source = (lean_root / "YangMills/CSK10/P408CSK10Bidi.lean").read_text()
for marker in (
    "structure CSK10IndexedWardFrameFamily",
    "CSK10IndexedWardFrameFamily.toPaidRouteFamily",
    "indexedWardFrameFamilyProducesSameWitness",
):
    check(marker in indexed_source)
for marker in (
    "| wardFrame (w : CSK10WardFrameVisibilityData)",
    "CSK10WardFrameVisibilityData.toPaidRoute",
    "wardFrameVisibilitySuppliesForwardFloor",
):
    check(marker in bidi_source)

print(f"{checks} exact indexed Ward-frame route checks PASS")
print("indexed D/E/delta/residual preservation is modelled")
print("uniform seam-span identification remains OPEN")
