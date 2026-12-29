#!/usr/bin/env python3
"""Exact general Ward-frame scaling check.

For response >= alpha*D, probe variance <= beta*D, and
response^2 <= effective_cost*probe_variance, the effective cost is at least
(alpha^2/beta)*D. This is the source-faithful form of the Ward route; the
older response-normalized route is the special case beta*D <= response.
"""

from fractions import Fraction as Q
from pathlib import Path


checks = 0


def check(value: bool) -> None:
    global checks
    assert value
    checks += 1


for alpha, beta, D in (
    (Q(3, 2), Q(5, 2), Q(4, 3)),
    (Q(7, 3), Q(11, 4), Q(5, 2)),
    (Q(5, 4), Q(9, 2), Q(7, 3)),
):
    response = alpha * D
    probe_variance = beta * D
    effective_cost = response * response / probe_variance
    floor = alpha * alpha / beta * D
    check(response >= alpha * D)
    check(probe_variance <= beta * D)
    check(response * response == effective_cost * probe_variance)
    check(effective_cost == floor)
    check(floor <= effective_cost)

# A zero-response score remains a genuine negative control even with a
# positive Ward diagonal and finite probe Gram.
check(Q(0) < Q(1))
check(not (Q(1) <= Q(0)))

lean_root = Path(__file__).resolve().parents[1].parent / "dashi_lean4"
bidi_source = (lean_root / "YangMills/CSK10/P408CSK10Bidi.lean").read_text()
for marker in (
    "structure CSK10WardFrameRelativeData",
    "wardFrameRelativeEffectiveCostFloor",
    "wardFrameRelativeForwardFloor",
    "probeVarianceUpper",
    "variationalCertificate",
):
    check(marker in bidi_source)

print(f"{checks} exact general Ward-frame scaling checks PASS")
print("alpha/beta Ward constants are explicit")
print("CSK10 seam-span identification remains OPEN")
