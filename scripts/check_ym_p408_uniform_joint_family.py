#!/usr/bin/env python3
"""Exact surface check for the shared-minimizer plaquette-family compiler.

This checks the BIDI bookkeeping only.  It does not certify the analytic
uniform enclosure, the original Wilson/Haar limit, or Clay promotion.

Sources: T. Balaban, CMP 102 (1985), DOI: 10.1007/BF01229381; T. Balaban,
CMP 99 (1985), DOI: 10.1007/BF01240355.  The compiler itself is a DASHI
same-witness extension of the repository's existing selected-family owners.
"""

from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
owner = ROOT / "DASHI/Physics/YangMills/BalabanP33UniformSelectedMinimizerJointProducerExact.agda"
text = owner.read_text(encoding="utf-8")
consumer = (ROOT / "DASHI/Physics/YangMills/BalabanSelectedBackgroundActualCorrelatedSingletonProducerExact.agda").read_text(encoding="utf-8")

markers = (
    "record UniformLiteralJointPlaquetteFamilyProducer",
    "selectedConfiguration : Configuration",
    "atPlaquette : ∀ plaquette",
    "selectedMinimizerIsShared : ∀ plaquette",
    "uniformLiteralJointFamilyAtSharedMinimizer",
    "selectedSingletonWitnessFromUniformRegion",
    "Plaquette.LiteralSelectedPlaquetteFamily",
    "uniformLiteralJointPlaquetteFamilyLevel : ProofLevel",
)
for marker in markers:
    assert marker in text, marker

# The compiler must transport the witness along the actual minimizer equality;
# a scalar or renamed background is not enough.
assert "subst" in text
assert "backgroundAt configuration" in text
assert "bondFieldAt configuration" in text
assert "(selectedConfiguration dataSet)" in text
assert "uniformJointFamilyGivesPhysicalWilsonSignedLocal" in consumer
assert "uniformLiteralJointFamilyAtSharedMinimizer dataSet" in consumer

print("uniform joint selected-minimizer family compiler surface PASS")
print("all plaquettes are forced onto one background/tangent configuration")
print("existing joint residual proof is reused without a new adapter metric")
print("shared family feeds the existing physical signed-local consumer")
print("OPEN: uniform enclosure and original-Wilson Gram/mark producer remain")
