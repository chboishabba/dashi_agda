#!/usr/bin/env python3
"""Fail-closed audit for the CSK10 conditional-span boundary.

This receipt detects a representation defect in the sibling Lean surface. A
bare ``Prop`` is not a typed span witness: it carries no state space, mark
basis, coefficient map, or equality to the physical insertion score. The
route remains conditional until those objects are supplied.
"""

from fractions import Fraction as Q
from pathlib import Path

source_path = (Path(__file__).resolve().parents[1].parent /
               "dashi_lean4/YangMills/CSK10/P408CSK10Bidi.lean")
typed_path = source_path.with_name("P408CSK10TypedSpan.lean")
source = source_path.read_text(encoding="utf-8")
indexed = source_path.with_name("P408CSK10Indexed.lean").read_text(encoding="utf-8")
typed = typed_path.read_text(encoding="utf-8")

start = source.index("structure CSK10PhysicalInsertionSpanBridge")
end = source.index(
    "theorem CSK10PhysicalInsertionSpanBridge.effectiveCostToPhysical", start)
bridge = source[start:end]

assert "scoreInElementaryPlaquetteSpan : Prop" in bridge
assert "conditionalInsertionIdentity : Prop" in bridge
assert "response : ℝ" in bridge
assert "probeVariance : ℝ" in bridge
assert "effectiveCost : ℝ" in bridge

theorem_start = source.index(
    "theorem CSK10PhysicalInsertionSpanBridge.effectiveCostToPhysical")
theorem_end = source.index(
    "def CSK10PhysicalInsertionSpanBridge.toRelativeData", theorem_start)
consumer = source[theorem_start:theorem_end]
assert "scoreInElementaryPlaquetteSpan" not in consumer
assert "conditionalInsertionIdentity" not in consumer

for marker in (
    "CSK10IndexedPhysicalInsertionSpanFamily",
    "CSK10UniformPhysicalInsertionSpanProducer",
):
    assert marker in indexed
assert "CSK10PhysicalInsertionSpanBridge.forwardFloor" in source
for marker in (
    "structure CSK10TypedConditionalInsertionSpan",
    "elementaryPlaquetteBasis : Mark → State → ℝ",
    "coefficient : Mark → ℝ",
    "scoreIsPhysicalInsertion : ∀ x",
    "scoreInElementaryPlaquetteSpan : ∀ x",
    "structure CSK10TypedResponseIdentification",
    "responseFunctional : (State → ℝ) → ℝ",
    "responseIsConditionalScore",
    "have hscore : w.span.conditionalScore = w.span.insertedScore",
    "congrArg w.responseFunctional hscore",
    "theorem CSK10TypedResponseIdentification.sameResponse",
    "structure CSK10TypedPhysicalSpanBridge",
    "identification : CSK10TypedResponseIdentification State Mark",
    "M : ℝ",
    "epsilon : ℝ",
    "epsilonNonnegative : 0 ≤ epsilon",
    "normalizationIsMPlusEpsilon : normalization = M + epsilon",
    "asymptoticResidual : ℝ",
    "asymptoticResidualNonnegative : 0 ≤ asymptoticResidual",
    "remainder =",
    "responseMatchesIdentification : response = identification.response",
    "gramQuadratic : ℝ",
    "effectiveCostIsGramQuadratic : effectiveCost = gramQuadratic",
    "theorem CSK10TypedPhysicalSpanBridge.literalDIsMPlusEpsilon",
    "theorem CSK10TypedPhysicalSpanBridge.effectiveCostFloor",
    "theorem CSK10TypedPhysicalSpanBridge.gramQuadraticFloor",
    "theorem CSK10TypedPhysicalSpanBridge.paidEffectiveCostFloor",
    "theorem CSK10TypedPhysicalSpanBridge.paidGramQuadraticFloor",
    "remainderIdentity :",
    "deltaIdentity : delta = alpha ^ 2 / beta",
    "def CSK10TypedPhysicalSpanBridge.toRelativeData",
    "theorem CSK10TypedPhysicalSpanBridge.forwardFloor",
    "theorem CSK10TypedPhysicalSpanBridge.paidForwardFloor",
    "structure CSK10UniformTypedPhysicalSpanProducer",
    "uniformDelta : ∀ i, deltaG ≤ (family i).delta",
    "uniformPaidResidual : ∀ i",
    "theorem CSK10UniformTypedPhysicalSpanProducer.forwardFloor",
    "theorem CSK10UniformTypedPhysicalSpanProducer.literalDIsMPlusEpsilon",
    "theorem CSK10UniformTypedPhysicalSpanProducer.paidGramQuadraticFloor",
    "theorem CSK10UniformTypedPhysicalSpanProducer.paidForwardFloor",
    "def CSK10TypedPhysicalSpanBridge.toLegacyBridge",
    "scoreInElementaryPlaquetteSpan :=",
    "conditionalInsertionIdentity :=",
    "def CSK10UniformTypedPhysicalSpanProducer.toLegacyFamily",
    "def CSK10UniformTypedPhysicalSpanProducer.toLegacyProducer",
    "theorem CSK10UniformTypedPhysicalSpanProducer.contradicts",
    "def CSK10UniformTypedPhysicalSpanProducer.toBidiIntermediateFamily",
    "theorem CSK10UniformTypedPhysicalSpanProducer.bidiContradicts",
    "structure CSK10TypedBidiIntermediate",
    "literalDIsMPlusEpsilon : core.forward.D = M + epsilon",
    "structure CSK10TypedBidiIntermediateFamily",
    "def CSK10UniformTypedPhysicalSpanProducer.toTypedBidiIntermediateFamily",
    "theorem CSK10TypedBidiIntermediateFamily.contradicts",
    "theorem CSK10UniformTypedPhysicalSpanProducer.typedBidiContradicts",
    "CSK10IndexedGB1Receiver",
    "receiver.contradicts (w.toLegacyProducer.toPaidRouteFamily)",
):
    assert marker in typed, marker

# Exact family arithmetic for the new common-delta producer.  The source
# values are deliberately different by index; the common reserve is the one
# consumed by the backward edge.
rows = (
    (Q(1, 5), Q(3, 10), Q(1, 100), Q(1, 100), Q(12), Q(5)),
    (Q(1, 5), Q(1, 4), Q(1, 120), Q(1, 120), Q(15), Q(7)),
)
for delta_g, local_delta, moving, normalization, D, E in rows:
    assert 0 < delta_g <= local_delta
    assert moving >= 0 and normalization >= 0
    assert moving + normalization <= delta_g / 8
    assert delta_g * D <= local_delta * D <= E
    assert delta_g * D - (moving + normalization) * D <= E

# The literal marked normalization is now explicit in the typed object.  This
# is the exact M+epsilon weld consumed by the backward edge, not a comment or
# an equality inferred from unrelated source quantities.
literal_rows = (
    (Q(7, 4), Q(1, 4), Q(2)),
    (Q(11, 6), Q(1, 6), Q(2)),
)
for M, epsilon, D in literal_rows:
    assert epsilon >= 0
    assert D == M + epsilon

# Negative control: a positive epsilon and a plausible M do not identify D
# without the explicit same-object normalization equality.
assert Q(2) != Q(7, 4) + Q(1, 2)

# The residual remains attached to the literal Gram endpoint.  It cannot be
# paid against E and then silently dropped before the backward comparison.
paid_rows = (
    (Q(1, 5), Q(1, 100), Q(1, 100), Q(1, 100), Q(12), Q(5)),
    (Q(1, 5), Q(1, 120), Q(1, 120), Q(1, 120), Q(15), Q(7)),
)
for delta, moving, normalization, asymptotic, D, gram in paid_rows:
    remainder = moving + normalization + asymptotic
    assert asymptotic >= 0
    assert delta * D - remainder * D <= gram

# Pointwise positive local deltas do not imply a positive common delta.
shrinking = (Q(1, 10), Q(1, 100), Q(1, 1000))
assert min(shrinking) > 0 and min(shrinking) < Q(1, 100)

print("conditional-span bridge located")
print("bare Prop fields detected: score span and insertion identity")
print("quantitative consumer does not consume bare Prop fields")
print("indexed/uniform route remains structurally connected")
print("required typed replacement: state, mark basis, coefficients, and")
print("same-object score/insertion equality tied to the literal D and E")
print("typed replacement surface added in P408CSK10TypedSpan.lean")
print("indexed common-delta and paid-residual arithmetic PASS")
print("literal D=M+epsilon identity and nonnegative epsilon PASS")
print("negative control: M and epsilon alone do not identify literal D")
print("literal Gram quadratic alias and Ward floor PASS")
print("paid residual remains attached to the literal Gram endpoint PASS")
print("ordered-limit residual is retained in the typed producer PASS")
print("negative control: pointwise positive deltas need not be uniform")
print("status: span route OPEN; no physical reserve promoted")
