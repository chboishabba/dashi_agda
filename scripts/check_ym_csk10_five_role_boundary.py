#!/usr/bin/env python3
"""Fail-closed audit for the five-role Clay handoff.

This checks the existing Agda compiler surface, not the physical theorem.  The
five records must quantify over the same construction ``Y`` and every group
``G``; the final compiler must consume all five roles.  The audit also keeps
the physical instantiation conditional, so a typed compiler is not mistaken
for an inhabited Clay solution.

Source attribution: the role vocabulary is the repository's reconstruction of
the Clay Yang--Mills requirements.  The compiler is
``YangMillsClayTopDownFiveTheoremClosureExact.agda``; no external theorem is
claimed by this receipt.
"""

from pathlib import Path


root = Path(__file__).resolve().parents[1]
source = (root /
          "DASHI/Physics/YangMills/"
          "YangMillsClayTopDownFiveTheoremClosureExact.agda").read_text(
              encoding="utf-8")

records = {
    "LiteralClayStructuralBase": (
        "compactSimple", "fourDimensionalEuclidean",
        "compactSimpleParameterization"),
    "LiteralWeakCouplingRGConstruction": (
        "finiteVolumeCutoffMeasure", "reflectionPositiveRegularization",
        "ultravioletYangMillsNormalization",
        "asymptoticallyFreeScaleTrajectory", "gaugeSymmetryPreserved",
        "localityPreserved", "euclideanCovariancePreserved",
        "reflectionPositivityPreserved", "positivityNormalizationPreserved",
        "volumeCutoffCompatibility"),
    "CutoffUniformPhysicalMassGap": (
        "vacuumSectorAndPositiveEnergyComplement",
        "strictlyPositiveFiniteMassGap", "physicalScaleLowerBoundUniform",
        "noSpectralPollutionBelowGap", "gapAndClusteringDerived"),
    "UnifiedContinuumYMConstruction": (
        "continuumLimit", "schwingerBelongsToContinuumMeasure",
        "acceptedWightmanOrOSAxioms", "reconstructedHilbertSpace",
        "positiveSelfAdjointHamiltonian"),
    "ContinuumLocalFieldOPEStressWard": (
        "gaugeInvariantLocalObservable", "curvatureOperatorCorrespondence",
        "curvatureOperatorsGaugeInvariant", "curvatureOperatorsLocal",
        "shortDistanceAsymptoticFreedom", "stressTensorAndOPE",
        "physicalOPECoefficient", "physicalOPERemainder"),
    "InteractingContinuumNontriviality": (
        "nontrivialQuantumYangMills", "nontrivialityPreservedInLimit"),
}

for record, fields in records.items():
    assert f"record {record}" in source, record
    for field in fields:
        assert field in source, (record, field)

# Same-object discipline: all five records are parameterized by one literal Y.
assert source.count(
    "(Y : Top.LiteralYangMillsConstruction C S) : Set₁ where") >= 6
assert source.count("∀ G →") >= 20

# Compiler consumes all five roles and emits the official endpoint type.
for marker in (
    "preconditionsFromFive",
    "postconditionsFromFive",
    "invariantsFromFive",
    "literalClayEvidenceFromFiveTheorems",
    "literalClaySolutionFromFiveTheorems",
    "Top.LiteralClayEvidence Y",
    "Clay.ClayYangMillsSolution",
):
    assert marker in source, marker

# Fail closed: the role compiler is present, but no physical instantiation is
# silently promoted in this repository state.
assert "physicalTopDownFiveTheoremInstantiationLevel : ProofLevel" in source
assert "physicalTopDownFiveTheoremInstantiationLevel = conditional" in source

print(f"{len(records)} five-role records and {sum(map(len, records.values()))} fields PASS")
print("same-Y/all-group compiler boundary PASS")
print("physical five-role instantiation remains CONDITIONAL (fail-closed)")
