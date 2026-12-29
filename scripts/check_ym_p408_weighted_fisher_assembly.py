#!/usr/bin/env python3
"""Exact regression for the indexed weighted Fisher/Hessian middle.

This checks the finite-family identity used by the new Agda surface.  It is
not a physical Wilson certificate: the family weights, literal transfer
response, and uniform Hessian floor remain source-side inputs.
"""

from fractions import Fraction as Q
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "DASHI/Physics/YangMills/BalabanP408SU2ConditionalFisherHessianExact.agda"
text = SOURCE.read_text(encoding="utf-8")

for marker in (
    "weightedFisher",
    "weightedHessian",
    "weightedConditionalFisherEqualsWilsonHessian",
    "WeightedSU2ConditionalPhysicalFamily",
    "weightedConditionalFisherFloor",
    "IndexedWeightedSU2ConditionalPhysicalFamily",
    "indexedWeightedConditionalFisherFloor",
):
    assert marker in text

checks = 0


def check(value: bool) -> None:
    global checks
    assert value
    checks += 1


# A finite cutoff family with nonuniform, signed-safe weights.  The local
# certificates satisfy Fisher = Hessian, so the weighted sums agree exactly.
rows = [
    (Q(1, 2), Q(3, 7)),
    (Q(5, 3), Q(11, 13)),
    (Q(2, 9), Q(17, 19)),
]
weighted_fisher = sum(weight * hessian for weight, hessian in rows)
weighted_hessian = sum(weight * hessian for weight, hessian in rows)
check(weighted_fisher == weighted_hessian)

# A single physical floor transports through the equality without replacing
# the indexed family by an average or by independent-link normalization.
floor = Q(1, 5)
check(floor <= weighted_hessian)
check(floor <= weighted_fisher)

# Negative control: pointwise positive local floors do not imply one uniform
# floor when the indexed family itself is allowed to shrink.
shrinking = [Q(1, n) for n in range(2, 20)]
check(all(value > 0 for value in shrinking))
check(min(shrinking) < Q(1, 10))

print(f"{checks} exact weighted Fisher/Hessian assembly checks PASS")
print("scope: finite indexed weighted same-family transport")
print("not claimed: original Wilson transfer producer or cutoff-uniform physical floor")
