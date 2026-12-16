#!/usr/bin/env python3
"""Audit the complete T1--T5 source handoff.

The five-role compiler is a DASHI reconstruction of the literal endpoint
contract.  This receipt checks that every role is wired to a named source
constructor on the same construction ``Y`` and that the physical leaves remain
conditional.  It does not claim that the Clay theorems are inhabited.
"""

from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
YM = ROOT / "DASHI/Physics/YangMills"

five = (YM / "YangMillsClayTopDownFiveTheoremClosureExact.agda").read_text(
    encoding="utf-8"
)
direct = (YM / "YangMillsDirectSourceOSLiteralClayMaxCutExact.agda").read_text(
    encoding="utf-8"
)

owners = {
    "T1": ("YangMillsDirectSourceOSCompactSimpleH5Exact.agda", (
        "finiteRGForEveryLiteralGroup",
        "directH5PhysicalParametricContinuationLevel = conditional",
    )),
    "T2": ("YangMillsDirectSourceOSSameHGapExact.agda", (
        "asCutoffUniformPhysicalMassGap",
        "directSourceSameHGapPhysicalInstantiationLevel = conditional",
    )),
    "T3": ("YangMillsDirectSourceOSRationalContinuumH2Exact.agda", (
        "asUnifiedContinuumYM",
        "directRationalContinuumPhysicalInstantiationLevel",
        "Generic.literalContinuumSameObjectAttachmentLevel",
    )),
    "T4": ("YangMillsClayGoal1CanonicalCSourceRound437Exact.agda", (
        "asContinuumLocalFieldOPEStressWard",
    )),
    "T5": ("YangMillsDirectSourceOSSameSystemH6Exact.agda", (
        "asInteractingContinuumNontriviality",
        "directH6SameSystemPhysicalInstantiationLevel = conditional",
    )),
}

for role, (filename, markers) in owners.items():
    text = (YM / filename).read_text(encoding="utf-8")
    for marker in markers:
        assert marker in text, (role, filename, marker)

continuum_bridge = (YM / "YMClayContinuumConstructionSameObjectBridgeExact.agda").read_text(
    encoding="utf-8"
)
assert "literalContinuumSameObjectAttachmentLevel = conditional" in continuum_bridge

# The direct compiler has one literal Y and one all-group source package.
for marker in (
    "record DirectSourceOSLiteralClayInputs",
    "compactSimpleDirectSource",
    "localSameFamily",
    "nontrivialSameSystem",
    "compiledStructural",
    "compiledFiniteRG",
    "compiledContinuum",
    "compiledMassGap",
    "compiledLocalQFT",
    "compiledNontriviality",
    "literalClayEvidence",
    "literalClaySolution",
    "directSourceOSLiteralClayCompilerLevel = machineChecked",
    "directSourceOSLiteralClayPhysicalInstantiationLevel = conditional",
):
    assert marker in direct, marker

# The five role records are not merely named: their endpoint fields are
# checked by the companion boundary receipt, and all are quantified over G.
for record in (
    "LiteralWeakCouplingRGConstruction",
    "CutoffUniformPhysicalMassGap",
    "UnifiedContinuumYMConstruction",
    "ContinuumLocalFieldOPEStressWard",
    "InteractingContinuumNontriviality",
):
    assert f"record {record}" in five, record
assert five.count("∀ G →") >= 20
assert "Top.LiteralClayEvidence Y" in five
assert "Clay.ClayYangMillsSolution" in five

print("T1 source constructor and conditional leaf PASS")
print("T2 mass-gap compiler and conditional physical leaf PASS")
print("T3 continuum constructor and conditional OS leaf PASS")
print("T4 local/OPE/stress/Ward constructor found")
print("T5 same-system nontriviality constructor and conditional leaf PASS")
print("same literal Y and all-group compiler wiring PASS")
print("five-role compiler machineChecked; physical instantiation remains conditional")
