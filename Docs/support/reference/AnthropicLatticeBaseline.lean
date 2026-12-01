/-!
DASHI upstream reference adapter, not a new algorithm.
Anthropic, PBC (2026), Apache-2.0, formal-math/lattices
revision 487d55985d80f85f6b749248c513ec43eae38336.
Upstream LICENSE and NOTICE apply to the upstream work.
Use the upstream Lake environment, not DASHI's Agda kernel.
This adapter targets the non-secret Gram geometry comparison.
No Challenge imports or new axioms.
-/
import QL.Named.MinimalRotation
import QL.Named.MinimalGram

namespace DASHI.AnthropicLatticeBaseline

open QL.Minimal

-- Retain the named upstream programs, not existentially selected substitutes.
abbrev rotationProgram := basisFinder
abbrev rotationTimeExponent := basisFinderExponent
abbrev rotationOutputDegree := basisFinderDegree
abbrev unitVectorProgram := gramUnitFinder
abbrev unitVectorTimeExponent := gramUnitFinderExponent
abbrev unitVectorOutputDegree := gramUnitFinderDegree

-- Inference retains the exact source quantifiers, success predicate,
-- finite input/output encoding and resource bound for each named program.
theorem rotationBaseline := basisFinder_solves
theorem unitVectorBaseline := gramUnitFinder_solves

-- Same theorem endpoints, no strengthened bound or changed model.
theorem rotationEndpoint : RotationTheorem := rotationTheorem
theorem unitVectorEndpoint : UnitVectorsFromGramTheorem := unitVectorsFromGram_named

#print axioms rotationBaseline
#print axioms unitVectorBaseline
#print axioms rotationEndpoint
#print axioms unitVectorEndpoint

end DASHI.AnthropicLatticeBaseline
