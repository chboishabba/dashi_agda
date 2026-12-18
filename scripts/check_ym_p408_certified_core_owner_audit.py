#!/usr/bin/env python3
"""Fail-closed audit of the selected P.33/P.408 physical source leaf.

This checks that the certified correlated-singleton and signed five-block
constructors are wired to the existing consumers, while refusing to treat
their input records or the synthetic Round-40 coefficient fixture as a
physical Wilson proof.

Sources: Balaban, DOI 10.1007/BF01229381 and DOI 10.1007/BF01240355;
Wilson, DOI 10.1103/PhysRevD.10.2445.  The owner/compiler surfaces are
DASHI reconstructions and remain distinct from the source claims.
"""

from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
CORE = ROOT / (
    "DASHI/Physics/YangMills/"
    "BalabanSelectedCorrelatedSingletonCertifiedCoreExact.agda"
)
FIVE = ROOT / (
    "DASHI/Physics/YangMills/"
    "BalabanSelectedRegionFiveBlockSignedG2Exact.agda"
)
PRODUCER = ROOT / (
    "DASHI/Physics/YangMills/"
    "BalabanSelectedBackgroundActualCorrelatedSingletonProducerExact.agda"
)
FIXTURE = ROOT / "scripts/fixtures/ym_round40_singleton_budget_candidates.json"


def require(text: str, needle: str) -> None:
    if needle not in text:
        raise AssertionError(f"missing required owner surface: {needle}")


def main() -> None:
    core = CORE.read_text(encoding="utf-8")
    five = FIVE.read_text(encoding="utf-8")
    producer = PRODUCER.read_text(encoding="utf-8")
    fixture = FIXTURE.read_text(encoding="utf-8")

    for needle in (
        "record CorrelatedSingletonExtractionCore",
        "record CertifiedCorrelatedSingletonCore",
        "intervalCertificate",
        "certifiedCoreToLiteralWitness",
        "record CertifiedCorrelatedSingletonCoreFamily",
        "certifiedCoreFamilyToLiteralFamily",
        "certifiedCoreOwnerBudgetAttachmentLevel = machineChecked",
    ):
        require(core, needle)

    for needle in (
        "record FiveBlockChargeRelativeG2Data",
        "raw1RelativeSound",
        "raw2RelativeSound",
        "raw3RelativeSound",
        "raw4RelativeSound",
        "green11RelativeLowerSound",
        "fiveBlockCoefficientFits",
        "fiveBlockRegionCloses",
        "physicalFiveBlockSignedG2Level = conditional",
    ):
        require(five, needle)

    for needle in (
        "selectedPhysicalConstraintTangentSignedCurlReserveToP33",
        "uniformJointFamilyGivesPhysicalWilsonSignedLocal",
        "selectedActualCorrelatedSingletonFamilyProducerLevel = conditional",
    ):
        require(producer, needle)

    # The only numeric candidate file is deliberately marked synthetic.  A
    # physical owner must not be promoted from this fixture.
    require(fixture, '"synthetic_checker_fixture": true')

    print("P408 certified-core owner audit: PASS")
    print("owned: core -> certified owner budgets -> literal plaquette family")
    print("owned: five-block signed residual compiler and P33 reserve consumer")
    print("open: physical coreAt / interval enclosures on the selected Wilson witness")
    print("open: physical R1-R4 upper bounds and G11 lower bound")
    print("open: transfer-feature response/Gram identification and M+epsilon reserve")
    print("guard: Round-40 coefficient fixture is synthetic, not physical evidence")


if __name__ == "__main__":
    main()
