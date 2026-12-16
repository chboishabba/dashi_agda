#!/usr/bin/env python3
"""Fail-closed audit for the CSK10 conditional-span boundary.

This receipt detects a representation defect in the sibling Lean surface. A
bare ``Prop`` is not a typed span witness: it carries no state space, mark
basis, coefficient map, or equality to the physical insertion score. The
route remains conditional until those objects are supplied.
"""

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
    "responseMatchesIdentification : response = identification.response",
    "remainderIdentity :",
    "deltaIdentity : delta = alpha ^ 2 / beta",
    "def CSK10TypedPhysicalSpanBridge.toRelativeData",
    "theorem CSK10TypedPhysicalSpanBridge.forwardFloor",
    "theorem CSK10TypedPhysicalSpanBridge.paidForwardFloor",
):
    assert marker in typed, marker

print("conditional-span bridge located")
print("bare Prop fields detected: score span and insertion identity")
print("quantitative consumer does not consume bare Prop fields")
print("indexed/uniform route remains structurally connected")
print("required typed replacement: state, mark basis, coefficients, and")
print("same-object score/insertion equality tied to the literal D and E")
print("typed replacement surface added in P408CSK10TypedSpan.lean")
print("status: span route OPEN; no physical reserve promoted")
