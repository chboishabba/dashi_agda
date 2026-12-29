#!/usr/bin/env python3
"""Exact audit for the selected-tangent physical Wilson reserve route.

Source calibration:
  T. Balaban, ``Propagators for Lattice Gauge Theories in a Background
  Field'', Commun. Math. Phys. 99 (1985), DOI: 10.1007/BF01240355.
  K. G. Wilson, ``Confinement of Quarks'', Phys. Rev. D 10 (1974),
  DOI: 10.1103/PhysRevD.10.2445.

DASHI extension: checks the exact rational margin and the source-written
same-witness constructor surface.  This is not an Agda kernel check.
"""

from fractions import Fraction
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
AGDA = ROOT / "DASHI/Physics/YangMills/BalabanSelectedBackgroundActualCorrelatedSingletonProducerExact.agda"
SIGNED = ROOT / "DASHI/Physics/YangMills/BalabanP408WilsonSignedCurlReserveExact.agda"


def require(text: str, needle: str) -> None:
    if needle not in text:
        raise AssertionError(f"missing required surface: {needle}")


def main() -> None:
    source = AGDA.read_text()
    signed = SIGNED.read_text()

    for needle in (
        "selectedPhysicalConstraintTangentGaugeEnergyZero",
        "selectedPhysicalConstraintTangentSignedCurlReserveInput",
        "selectedPhysicalConstraintTangentSignedCurlReserveToP33",
        "Tangent.gaugeFirstZero",
        "GaugeResidual.backgroundGaugeResidualFirstNormIsEnergy",
        "SignedCurl.physicalWilsonGaugeKernelReserveImpliesP33",
        "actualCorrelatedSingletonFamilyGivesPhysicalWilsonSignedLocal",
    ):
        require(source, needle)
    require(signed, "physicalWilsonGaugeKernelReserveImpliesP33")

    rho = Fraction(1, 8192)
    curl_floor = Fraction(7, 128)
    defect_budget = Fraction(13, 24) * rho
    margin = curl_floor - defect_budget
    assert defect_budget == Fraction(13, 196608)
    assert margin == Fraction(10739, 196608)
    assert margin > 0

    print("selected-tangent signed physical reserve surface PASS")
    print(f"curl floor: {curl_floor}")
    print(f"sharp Wilson defect budget: {defect_budget}")
    print(f"positive reserve margin: {margin}")
    print("same witness: selected background + physical field + gauge-zero tangent + W-local")
    print("OPEN: transfer-feature/curl response and Gram equality on this witness")


if __name__ == "__main__":
    main()
