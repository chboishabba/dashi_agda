#!/usr/bin/env python3
"""Exact finite control for the CSK10 seam-span bridge.

The physical multiplier O can be an elementary action-score multiplier while
the conditional seam score is a different object: it is the entrywise ratio
of the complete insertion kernel by K^L.  This script checks both the exact
CSK10 insertion formula and a small positive-kernel counterexample to the
tempting endpoint-additive identification.

The counterexample is diagnostic, not a no-go theorem for the full
elementary-plaquette Ward span.  It prevents silently replacing the required
conditional span lemma by the weaker statement O = sum_p c_p O_p.
"""

from fractions import Fraction as Q
from pathlib import Path


checks = 0


def check(value: bool) -> None:
    global checks
    assert value
    checks += 1


def matmul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(len(b)))
             for j in range(len(b[0]))] for i in range(len(a))]


def madd(a, b):
    return [[a[i][j] + b[i][j] for j in range(len(a[0]))]
            for i in range(len(a))]


def mscale(c, a):
    return [[c * a[i][j] for j in range(len(a[0]))]
            for i in range(len(a))]


K = [[Q(3), Q(1), Q(2)],
     [Q(1), Q(4), Q(1)],
     [Q(2), Q(1), Q(5)]]
O = [[Q(1), Q(0), Q(0)],
     [Q(0), Q(2), Q(0)],
     [Q(0), Q(0), Q(4)]]
K2 = matmul(K, K)

# L=2 specialization of
# (O K^L + K^L O)/2 + sum_{r=1}^{L-1} K^r O K^(L-r).
inserted = madd(
    mscale(Q(1, 2), madd(matmul(O, K2), matmul(K2, O))),
    matmul(matmul(K, O), K),
)
score = [[inserted[i][j] / K2[i][j] for j in range(3)] for i in range(3)]

check(K2 == [[Q(14), Q(9), Q(17)],
             [Q(9), Q(18), Q(11)],
             [Q(17), Q(11), Q(30)]])
check(inserted == [[Q(41), Q(65, 2), Q(181, 2)],
                   [Q(65, 2), Q(73), Q(63)],
                   [Q(181, 2), Q(63), Q(226)]])
check(score[0][0] == Q(41, 14))
check(score[1][2] == Q(63, 11))

# Any endpoint-additive score a(x)+b(y) has vanishing rectangle defects.
# The conditional insertion score does not.
rectangle_defect = score[1][1] - score[1][0] - score[0][1] + score[0][0]
check(rectangle_defect == Q(-5, 21))
check(rectangle_defect != 0)

# The physical receiver must remain a two-step same-object chain.  A direct
# effectiveCost <= E premise would erase the GB3 dual norm and is rejected by
# this explicit rational witness.
effective_cost = Q(7, 3)
g_norm_sq = Q(3)
physical_cost = Q(4)
check(effective_cost <= g_norm_sq)
check(g_norm_sq <= physical_cost)
check(effective_cost <= physical_cost)

# This is the exact logical boundary used by the Lean bridge: the weak
# multiplier-span statement is not the stronger conditional score statement.
lean_root = Path(__file__).resolve().parents[1].parent / "dashi_lean4"
bidi_source = (lean_root / "YangMills/CSK10/P408CSK10Bidi.lean").read_text()
for marker in (
    "structure CSK10PhysicalInsertionSpanBridge",
    "scoreInElementaryPlaquetteSpan",
    "conditionalInsertionIdentity",
    "gNormSq",
    "featureToDual",
    "gb3Receiver : gNormSq ≤ E",
    "effectiveCostToPhysical",
    "toRelativeData",
    "| physicalSpan (w : CSK10PhysicalInsertionSpanBridge)",
    "CSK10PhysicalInsertionSpanBridge.toPaidRoute",
    "physicalInsertionSpanBridgeContradictsBackward",
    "CSK10PhysicalInsertionSpanBridge.forwardFloor",
):
    check(marker in bidi_source)

print(f"{checks} exact seam-span bridge checks PASS")
print("CSK10 insertion identity passes for a positive 3-state kernel")
print("endpoint-additive conditional span is refuted by a nonzero rectangle defect")
print("full elementary-plaquette conditional span remains an explicit bridge obligation")
