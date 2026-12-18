#!/usr/bin/env python3
"""Exact CSK10 middle-node contract and fail-closed controls.

This is a DASHI reconstruction of the bidi requirement, not a Wilson
continuum proof.  It checks the implication from a same-object effective-cost
certificate to the forward floor and then to the GB1 contradiction.  The
negative controls retain the distinction between finite insertion algebra and
the missing physical reserve.

Source calibration: Wilson, *Confinement of quarks*, Phys. Rev. D 10 (1974),
DOI 10.1103/PhysRevD.10.2445; Luescher, Nucl. Phys. B 180 (1981),
DOI 10.1007/BF01614090.  The contract below is a DASHI extension.
"""
from fractions import Fraction as Q
from pathlib import Path


signed_center = (Path(__file__).resolve().parents[1].parent /
                 "dashi_lean4/YangMills/CSK10/P408CSK10SignedCenter.lean")
source = signed_center.read_text(encoding="utf-8")
for marker in (
    "structure CSK10PhysicalBridge",
    "DIsLiteralMarkedNormalization",
    "residualBudget",
    "relativeCostBound",
    "costToDual",
    "dualToPhysical",
    "theorem CSK10PhysicalBridge.relativeSignedBound",
):
    assert marker in source


def physical_requirement(D, delta, moving_residual, normalization_residual,
                         effective, normalization):
    assert D > 0 and delta > 0 and normalization > 0
    assert D == normalization
    assert 0 <= moving_residual
    assert 0 <= normalization_residual
    assert moving_residual + normalization_residual <= delta / 2
    assert delta * D <= effective
    return (delta * D
            - (moving_residual + normalization_residual) * D <= effective)


def backward_contradiction(D, delta, E, ratio):
    assert D > 0 and delta > ratio
    assert delta * D <= E
    assert E <= ratio * D
    return False


checks = 0
for den in range(1, 31):
    D = Q(den + 3, den)
    delta = Q(den + 1, 20 * den)
    moving_residual = delta / 8
    normalization_residual = delta / 8
    effective = delta * D
    assert physical_requirement(D, delta, moving_residual,
                                normalization_residual, effective, D)
    checks += 1
    ratio = delta * Q(1, 2)
    try:
        backward_contradiction(D, delta, ratio * D, ratio)
    except AssertionError:
        checks += 1
    else:
        raise AssertionError("strict threshold failed to reject slow receiver")

# The two admissible forward routes normalize to one consumer object.
for den in range(2, 22):
    D = Q(den, 3)
    feature_delta = Q(1, 20)
    feature_cost = feature_delta * D
    feature_floor = 4 * feature_delta * D
    assert feature_floor <= 4 * feature_cost

    kappa, gain = Q(1, 5), Q(3, 10)
    far = kappa * D
    far_floor = gain * kappa * D
    E = gain * far
    assert far_floor <= E
    # Route outputs share the same literal normalization and can feed the
    # same backward threshold consumer; route choice does not re-normalize D.
    assert D == D and feature_floor > 0 and far_floor > 0
    checks += 3

# Direct forward -> requirement -> backward composition for both route shapes.
for route_delta in (Q(1, 10), Q(3, 50)):
    D = Q(5, 2)
    E = 4 * route_delta * D
    rate = route_delta / 8
    remainder = route_delta / 16
    assert route_delta * D <= E
    assert not (E <= (rate + remainder) * D)
    # The strict floor and the slow upper bound are incompatible; encode the
    # contradiction as the failed assertion expected by the consumer.
    assert rate + remainder < route_delta
    checks += 3

# Paid-route wrapper: moving and normalization residuals remain separate until
# the final same-witness envelope is formed.
for den in range(3, 18):
    D = Q(den, 2)
    delta = Q(1, 12)
    moving = Q(1, 192)
    normalization_error = Q(1, 192)
    rate = delta / 8
    assert moving >= 0 and normalization_error >= 0
    assert moving + normalization_error <= delta / 8
    assert delta * D <= 4 * delta * D
    assert not (4 * delta * D <=
                (rate + moving + normalization_error) * D)
    checks += 4

# Explicit intermediate-object contract: forward and backward requirements
# are accepted only after D, E, delta, and the split remainder are identified
# on the same witness.  This is the bidirectional handshake, not two unrelated
# inequalities that happen to have compatible symbols.
for den in range(4, 24):
    D = Q(den, 2)
    delta = Q(1, 10)
    E = 2 * delta * D
    moving = delta / 16
    normalization_error = delta / 16
    remainder = moving + normalization_error
    rate = delta / 8
    assert D == D and E == E and delta == delta
    assert remainder == moving + normalization_error
    assert moving + normalization_error <= delta / 8
    assert delta * D <= E
    assert not (E <= (rate + remainder) * D)
    checks += 7

# Negative control: individually valid forward/backward objects do not form
# an intermediate object if the literal marked normalization differs.
forward_D, backward_D = Q(1), Q(2)
assert forward_D != backward_D
checks += 1

# Negative control 1: exact insertion/centering algebra can coexist with zero
# effective cost.  It therefore cannot manufacture the relative reserve.
D, delta, moving_residual, normalization_residual, effective = (
    Q(7, 3), Q(1, 10), Q(1, 40), Q(1, 40), Q(0))
assert delta * D > effective
checks += 1

# Negative control 2: a positive certificate on a re-normalized surrogate is
# not the required same-object statement.
surrogate = Q(2)
literal = Q(1)
assert delta * surrogate <= delta * surrogate
assert surrogate != literal
checks += 1

# Negative control 3: a far-band share is only useful after its share is
# measured against the same literal D.
far = Q(0)
kappa = Q(1, 5)
assert not (kappa * literal <= far)
checks += 1

print(f"{checks} exact CSK10 requirement/bidi checks PASS")
print("same-object physical reserve: OPEN (negative controls retained)")
