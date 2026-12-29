#!/usr/bin/env python3
"""Fail-closed audit of the discrete-to-wave route into YM H5.

This is a source-surface regression, not an analytic proof.  It verifies the
strongest claims made by the existing discrete-to-wave modules and guards the
boundary at which they may be used by the original-Wilson H5 consumer.

External calibration: K. G. Wilson, "Confinement of Quarks", Phys. Rev. D 10
(1974), DOI 10.1103/PhysRevD.10.2445.  The checked modules are DASHI
reconstructions and their non-promotion statements are repository claims.
"""

from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]


def read(relative: str) -> str:
    text = (ROOT / relative).read_text(encoding="utf-8")
    assert text, relative
    return text


def require(text: str, *needles: str) -> None:
    for needle in needles:
        assert needle in text, f"missing {needle!r}"


def main() -> None:
    coding = read("DASHI/Foundations/Base369WaveContinuousSymbolicCodingExact.agda")
    wave = read("DASHI/Physics/ShiftDiscreteWaveStep.agda")
    seam = read("DASHI/Physics/ShiftWaveRefinementSeam.agda")
    scaling = read("DASHI/Physics/ShiftWaveScalingInterface.agda")
    targets = read("DASHI/Physics/DiscreteContinuumKernelTargets.agda")
    crosswalk = read(
        "Docs/physics/YMClaySUNDiscreteWaveExistingProducerCrosswalk20261123.md"
    )
    h5 = read(
        "DASHI/Physics/YangMills/YangMillsDirectSourceOSCompactSimpleH5Exact.agda"
    )
    middle = read(
        "DASHI/Physics/YangMills/YMClayRouteSBidiSharedMiddleExact.agda"
    )

    # The wave coding genuinely retains the payload and has exact finite
    # decode-after-encode and refinement/transport identities.
    require(
        coding,
        "record EncodedState",
        "exactState : Carrier",
        "decodeAfterEncode",
        "record SymbolicFlow",
    )
    require(
        wave,
        "record DiscreteWave",
        "re : ℤ",
        "im : ℤ",
        "Euler-style finite packaging only",
        "No unitarity, self-adjointness, Hilbert space, or continuum PDE claim",
    )
    require(
        seam,
        "projectFineAgreement-witness",
        "coarseTransportCompatibility-witness",
        "fineTransportCompatibility-witness",
        "record ShiftWaveRefinementSeam",
    )
    require(
        scaling,
        "shiftStepCompatibility",
        "coarse/fine currently reuse the same carrier",
        "No limit, topology, derivative, or PDE claim is implied",
    )

    # The generic discrete-to-continuum surface exposes the needed analytic
    # targets only as theorem-facing fields; the repository's own depth
    # boundary records that generic convergence is not yet proved.
    require(
        targets,
        "record DiscreteContinuumTheorem",
        "stabilityEstimate : Set",
        "generatorIdentification : Set",
        "convergence : Set",
        "continuumConvergenceProvedGenericallyIsFalse",
        "reversibleAndDissipativeOperatorsIdentifiedIsFalse",
    )

    # The crosswalk is the source-of-truth semantic guard: finite wave data
    # may support a same-carrier BIDI edge, but not the H5 analytic producer.
    require(
        crosswalk,
        "exact payload retained",
        "Do NOT assert without an actual theorem",
        "changing-mesh gauge-equivariant discretisation",
        "continuum generator convergence",
        "OS same-source representation",
        "spectral noncollapse",
    )

    # H5 consumes the original physical continuation directly.  No wave module
    # is allowed to silently fill it through the existing shared middle.
    require(
        h5,
        "record LiteralCompactSimpleDirectSourceContinuation",
        "continueLiteralDirectSource",
        "directH5PhysicalParametricContinuationLevel = conditional",
    )
    require(
        middle,
        "record RouteSSameHPhysicalWeld",
        "uniformCMP116WilsonLocalizationWitness",
        "sameFamilyTailWitness",
        "transferSpectrumIdentificationWitness",
        "routeSSameHPhysicalPromotion = false",
    )

    # Negative controls: finite wave or refinement terms must not be mistaken
    # for the H5 continuation or for an already-promoted BIDI middle.
    assert "continueLiteralDirectSource = record" not in h5
    assert "routeSSameHPhysicalPromotion = true" not in middle
    assert "continuumConvergenceProvedGenerically = true" not in targets
    assert "reversibleAndDissipativeOperatorsIdentified = true" not in targets

    print("YM discrete-to-wave H5 boundary: PASS")
    print("paid: exact payload retention and finite refinement/transport laws")
    print("guarded: continuum generator, Wilson measure, OS transfer, spectrum")
    print("result: discrete-to-wave is a finite same-carrier component, not H5 closure")


if __name__ == "__main__":
    main()
