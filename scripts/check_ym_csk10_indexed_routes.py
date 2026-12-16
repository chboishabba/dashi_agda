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
assert "structure CSK10IndexedP33Family" in source
assert "CSK10IndexedP33Family.toPaidRouteFamily" in source
assert "indexedP33FamilyProducesSameWitness" in source
assert "p33HessianToResponse" in source
assert "structure CSK10IndexedSameObjectFeatureFamily" in source
assert "CSK10IndexedSameObjectFeatureFamily.toPaidRouteFamily" in source
assert "indexedSameObjectFeatureFamilyProducesSameWitness" in source
assert "sameObjectFeature (w.at i)" in source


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

print(f"{len(rows) + 2} exact indexed feature/far-band/P33/same-object route checks PASS")
print("common D/E/delta/residual consumer preserved; physical producers OPEN")

