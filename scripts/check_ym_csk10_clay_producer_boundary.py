#!/usr/bin/env python3
"""Guard the CSK10 -> Clay boundary against conditional-record promotion.

This is a repository-structure audit, not a proof of the physical reserve.
It checks that the Clay endpoint still receives its mass-gap certificate as an
input and that the CSK10 bridge names the same-witness reserve explicitly.
"""

from pathlib import Path


if "__file__" in globals():
    ROOT = Path(__file__).resolve().parents[1]
elif (Path.cwd() / "DASHI/Physics/YangMills").exists():
    ROOT = Path.cwd()
elif Path("/content/DASHI/Physics/YangMills").exists():
    ROOT = Path("/content")
else:
    raise RuntimeError("repository sources are not available in this runtime")


def read(rel):
    return (ROOT / rel).read_text(encoding="utf-8")


endpoint = read(
    "DASHI/Physics/YangMills/YangMillsDirectSourceOSLiteralClayMaxCutExact.agda"
)
pinned = read("DASHI/Physics/YangMills/YangMillsClayPinnedPhysicalConstructionExact.agda")
roadmap = read("Docs/roadmaps/YMClayP408CSK10RoundPlan20261216.md")

# The direct endpoint must consume the physical same-H certificate; a compiler
# adapter is not allowed to manufacture it from finite algebra.
assert "sameHGapForEveryLiteralGroup" in endpoint
assert "compiledMassGap inputs" in endpoint
assert "directSourceOSLiteralClayPhysicalInstantiationLevel" in endpoint
assert "= conditional" in endpoint

# The pinned construction retains the physical gap as a field of the pinned
# object.  This catches accidental claims that the surrounding projections are
# an inhabited construction.
assert "record PinnedPhysicalMassGap" in pinned
assert "record PinnedYangMillsConstruction" in pinned
assert "gap : PinnedPhysicalMassGap" in pinned

# The canonical plan must state the actual same-object producer obligation and
# the fail-closed promotion status.
for phrase in (
    "same-witness",
    "M+ε",
    "relative reserve",
    "openState",
):
    assert phrase in roadmap

print("CSK10 Clay producer-boundary audit PASS")
print("endpoint mass-gap certificate remains an explicit physical input")
print("same-witness M+epsilon reserve remains openState")

