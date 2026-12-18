#!/usr/bin/env python3
"""Exact regression for the indexed feature/far-band/P33 route weld.

The arithmetic checks the common consumer contract only.  It does not claim
that either the feature reserve or the far-band share is physically proved.
"""

from fractions import Fraction as Q
from pathlib import Path


if "__file__" in globals():
    lean = Path(__file__).resolve().parents[1].parent / "dashi_lean4/YangMills/CSK10/P408CSK10Indexed.lean"
else:
    lean = Path("/content/dashi_lean4/YangMills/CSK10/P408CSK10Indexed.lean")
source = lean.read_text(encoding="utf-8")
assert "structure CSK10IndexedPaidRouteFamily" in source
assert "indexedPaidRouteFamilyContradictsBackward" in source
assert "toPaidRouteFamily" in source
assert "| p33 (w : CSK10P33ForwardData)" in lean.parent.joinpath("P408CSK10Bidi.lean").read_text(encoding="utf-8")
assert "| uniformP33 (w : CSK10P33ForwardData)" in lean.parent.joinpath("P408CSK10Bidi.lean").read_text(encoding="utf-8")
assert "| uniformFarBand (w : CSK10FarBandData)" in lean.parent.joinpath("P408CSK10Bidi.lean").read_text(encoding="utf-8")
assert "| uniformFeature (w : CSK10SameObjectFeatureVisibilityData)" in lean.parent.joinpath("P408CSK10Bidi.lean").read_text(encoding="utf-8")
assert "structure CSK10IndexedP33Family" in source
assert "CSK10IndexedP33Family.toPaidRouteFamily" in source
assert "indexedP33FamilyProducesSameWitness" in source
assert "p33HessianToResponse" in source
assert "structure CSK10IndexedSameObjectFeatureFamily" in source
assert "CSK10IndexedSameObjectFeatureFamily.toPaidRouteFamily" in source
assert "indexedSameObjectFeatureFamilyProducesSameWitness" in source
assert "sameObjectFeature (w.at i)" in source
assert "structure CSK10UniformP33Producer" in source
assert "uniformLocalDelta : ∀ i, deltaG ≤ (family.delta i)" in source
assert "uniformPaidResidual : ∀ i," in source
assert "theorem CSK10UniformP33Producer.uniformFloor" in source
assert "def CSK10UniformP33Producer.uniformRouteAt" in source
assert "def CSK10UniformP33Producer.toPaidRouteFamily" in source
assert "structure CSK10IndexedFarBandFamily" in source
assert "structure CSK10UniformFarBandProducer" in source
assert "def CSK10IndexedFarBandFamily.localDelta" in source
assert "asymptoticResidual : ι → ℝ" in source
assert "asymptoticResidualNonnegative : ∀ i, 0 ≤ asymptoticResidual i" in source
assert "uniformLocalDelta : ∀ i, deltaG ≤ family.localDelta i" in source
assert "def CSK10UniformFarBandProducer.uniformRouteAt" in source
assert "def CSK10UniformFarBandProducer.toPaidRouteFamily" in source
assert "theorem CSK10UniformFarBandProducer.contradictsBackward" in source
assert "def CSK10IndexedPaidRouteFamily.toIntermediateAt" in source
assert "theorem CSK10IndexedPaidRouteFamily.intermediateContradicts" in source
assert "theorem CSK10IndexedPaidRouteFamily.intermediateFamilyContradicts" in source
assert "structure CSK10BidiIntermediateFamily" in source
assert "theorem CSK10BidiIntermediateFamily.contradicts" in source
assert "def CSK10IndexedPaidRouteFamily.toIntermediateFamily" in source
assert "structure CSK10IndexedGB1Receiver" in source
assert "rateEnvelope : ∀ i," in source
assert "def CSK10IndexedGB1Receiver.backwardAt" in source
assert "def CSK10IndexedGB1Receiver.thresholdAt" in source
assert "theorem CSK10IndexedGB1Receiver.thresholdContradicts" in source
assert "theorem CSK10IndexedGB1Receiver.thresholdFamilyContradicts" in source
assert "def CSK10IndexedGB1Receiver.toIntermediateFamily" in source
assert "theorem CSK10IndexedGB1Receiver.contradicts" in source
assert "CSK10BidiIntermediate" in source
assert "structure CSK10UniformSameObjectFeatureProducer" in source
assert "uniformNetDelta : ∀ i," in source
assert "def CSK10UniformSameObjectFeatureProducer.uniformRouteAt" in source
assert "def CSK10UniformSameObjectFeatureProducer.toPaidRouteFamily" in source
assert "structure CSK10UniformP33BondProducer" in source
assert "uniformBondFloor : ∀ i," in source
assert "def CSK10UniformP33BondProducer.p33At" in source
assert "def CSK10UniformP33BondProducer.toPaidRouteFamily" in source


def check_route(D, E, delta, move, norm, rate):
    assert D > 0 and delta > 0
    assert move >= 0 and norm >= 0
    assert move + norm <= delta / 8
    assert rate <= delta / 4
    assert delta * D <= E
    # The GB1 upper edge would require E <= upper.  The route budgets make
    # upper strictly smaller than the forward floor, so the pair is rejected.
    upper = (rate + move + norm) * D
    assert upper < delta * D


rows = [
    # Feature route: its effective-cost certificate has already been folded
    # into the forward floor by the CSK10 consumer.
    (Q(9), Q(4), Q(1, 3), Q(1, 100), Q(1, 100), Q(1, 20)),
    # Far-band route: gain*kappa is the common forward-floor coefficient.
    (Q(11), Q(6), Q(2, 5), Q(1, 200), Q(1, 200), Q(1, 20)),
    # P33 route: direct Wilson Hessian floor, without a TG141 relabelling.
    (Q(14), Q(9), Q(1, 5), Q(1, 300), Q(1, 300), Q(1, 100)),
]

for row in rows:
    check_route(*row)

# Net-delta same-object route: the Gram/dual chain pays the residual before
# the route enters the common consumer.  The separate residual remains on the
# backward edge; no gross-floor substitution is accepted here.
for D, delta, residual, response in (
    (Q(9), Q(1, 3), Q(1, 100), Q(4)),
    (Q(11), Q(2, 5), Q(1, 200), Q(6)),
):
    assert 0 < delta - residual
    assert (delta - residual) * D <= response
    assert residual <= (delta - residual) / 8

# Uniform P33 producer: one common deltaG must be below every local floor,
# while one common residual budget is paid before the GB1 consumer.
uniform_rows = (
    (Q(14), Q(1, 5), Q(1, 4), Q(1, 200), Q(1, 200), Q(1, 200)),
    (Q(18), Q(3, 10), Q(2, 5), Q(1, 200), Q(1, 200), Q(1, 200)),
)
for D, deltaG, localDelta, move, norm, asymptotic in uniform_rows:
    assert D > 0 and deltaG > 0 and localDelta >= deltaG
    assert move >= 0 and norm >= 0 and asymptotic >= 0
    assert move + norm + asymptotic <= deltaG / 8
    assert deltaG * D <= localDelta * D

# Negative control: pointwise-positive P33 floors do not imply a common
# positive deltaG as the index runs to the late regime.
shrinking = (Q(1, 10), Q(1, 100), Q(1, 1000))
assert min(shrinking) > 0
assert min(shrinking) < Q(1, 100)

# Uniform far-band producer: common gain-times-share coefficient and the same
# residual budget are consumed by the dedicated uniform route.
far_rows = (
    (Q(20), Q(1, 4), Q(3, 4), Q(1, 200), Q(1, 200), Q(1, 200)),
    (Q(23), Q(2, 5), Q(1, 2), Q(1, 200), Q(1, 200), Q(1, 200)),
)
for D, deltaG, localDelta, move, norm, asymptotic in far_rows:
    assert D > 0 and deltaG > 0 and localDelta >= deltaG
    assert move >= 0 and norm >= 0 and asymptotic >= 0
    assert move + norm + asymptotic <= deltaG / 8
    assert deltaG * D <= localDelta * D

# Negative control: positive pointwise far-band coefficients can still shrink
# to zero, so the common producer cannot be inferred from local positivity.
shrinking_far = (Q(1, 8), Q(1, 80), Q(1, 800))
assert min(shrinking_far) > 0
assert min(shrinking_far) < Q(1, 100)

# Uniform same-object feature producer: the common net delta is below every
# local signed-centering floor, and the ordered-limit residual is paid on the
# same literal marked normalization.
feature_rows = (
    (Q(17), Q(1, 5), Q(1, 4), Q(1, 200), Q(1, 200), Q(1, 200)),
    (Q(19), Q(3, 10), Q(2, 5), Q(1, 200), Q(1, 200), Q(1, 200)),
)
for D, deltaG, localNet, move, norm, asymptotic in feature_rows:
    assert D > 0 and deltaG > 0 and localNet >= deltaG
    assert move >= 0 and norm >= 0 and asymptotic >= 0
    assert move + norm + asymptotic <= deltaG / 8
    assert deltaG * D <= localNet * D

# Negative control: local signed-centering visibility can remain positive
# while its net coefficient shrinks, so pointwise positivity is insufficient.
shrinking_feature = (Q(1, 9), Q(1, 90), Q(1, 900))
assert min(shrinking_feature) > 0
assert min(shrinking_feature) < Q(1, 100)

# Source-shaped P33 adapter: the common Hessian floor is stated against the
# physical bond norm, then transported through bond >= literal-D.
bond_rows = (
    (Q(1, 3), Q(1, 10), Q(1, 2), Q(1, 4), Q(1, 300), Q(1, 300), Q(1, 300)),
    (Q(2, 5), Q(1, 8), Q(3, 5), Q(1, 3), Q(1, 300), Q(1, 300), Q(1, 300)),
)
for D, deltaG, bond, hessian_ratio, move, norm, asymptotic in bond_rows:
    assert D > 0 and deltaG > 0 and bond >= D
    assert hessian_ratio >= deltaG
    assert move >= 0 and norm >= 0 and asymptotic >= 0
    assert move + norm + asymptotic <= deltaG / 8
    assert deltaG * bond <= hessian_ratio * bond
    assert deltaG * D <= deltaG * bond

# Negative control: a bond-relative floor is not transportable in the wrong
# direction when the literal marked normalization exceeds the bond norm.
assert Q(5) > Q(4)
assert not (Q(1, 4) * Q(5) <= Q(1, 4) * Q(4))

# Indexed middle-node weld: equalities are required before the backward edge
# can be consumed; matching field names alone are not accepted.
middle = {"D": Q(7, 2), "E": Q(9, 1), "delta": Q(1, 5)}
backward = {"D": Q(7, 2), "E": Q(9, 1), "delta": Q(1, 5)}
assert middle == backward
assert Q(1, 100) + Q(1, 100) == Q(1, 50)
bad_backward = dict(backward, D=Q(8, 1))
assert middle != bad_backward

# Family lift: same-index middle objects are required at every ordered-limit
# index before the nonempty-family witness is selected.
family_rows = (
    (Q(3), Q(7), Q(1, 5), Q(1, 100), Q(1, 100)),
    (Q(4), Q(9), Q(1, 6), Q(1, 120), Q(1, 120)),
)
for D, E, delta, move, norm in family_rows:
    assert D > 0 and delta > 0 and E >= delta * D
    assert move >= 0 and norm >= 0
    assert move + norm <= delta / 8
assert family_rows[0][:3] != family_rows[1][:3]

# GB1-shaped backward edge: the ratio envelope and ordered-limit residual are
# retained, while the actual backward inequality is generated on each route's
# own D/E/delta fields.
gb1_rows = (
    (Q(9), Q(1, 5), Q(1, 100), Q(1, 100)),
    (Q(11), Q(1, 6), Q(1, 120), Q(1, 120)),
)
for D, delta, rateResidual, move in gb1_rows:
    v = Q(9, 10)
    ratio = (1 - v) ** 2 / v
    rate = ratio + rateResidual
    assert 0 < v < 1 and D > 0 and delta > 0
    assert rateResidual >= 0 and move >= 0
    assert rate <= ratio + rateResidual
    assert rate + move < delta

# Threshold object: rate plus both paid residuals is strictly below the same
# route delta, so the named scalar threshold consumer can close each index.
threshold_rows = (
    (Q(1, 3), Q(1, 10), Q(1, 100), Q(1, 100)),
    (Q(2, 5), Q(1, 8), Q(1, 120), Q(1, 120)),
)
for delta, rate, move, norm in threshold_rows:
    assert delta > 0 and rate >= 0 and move >= 0 and norm >= 0
    assert rate + move + norm < delta

print(f"{len(rows) + 2} exact indexed feature/far-band/P33/same-object route checks PASS")
print(f"{len(uniform_rows)} exact uniform-P33 common-delta/residual checks PASS")
print(f"{len(far_rows)} exact uniform-far-band common-delta/residual checks PASS")
print(f"{len(feature_rows)} exact uniform-feature common-delta/residual checks PASS")
print(f"{len(bond_rows)} exact source-shaped P33 bond-floor checks PASS")
print(f"{len(family_rows)} exact indexed-middle family checks PASS")
print(f"{len(gb1_rows)} exact indexed-GB1 receiver checks PASS")
print(f"{len(threshold_rows)} exact indexed-threshold checks PASS")
print("common D/E/delta/residual consumer preserved; physical producers OPEN")

