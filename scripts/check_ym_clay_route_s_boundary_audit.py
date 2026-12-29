#!/usr/bin/env python3
"""Audit the actual Route-S Clay completion boundary.

This is a source/owner regression, not a mathematical proof.  It prevents a
finite P.408/P.33 same-witness weld from being promoted as the full
Yang--Mills completion while the canonical Route-S physical inputs remain
uninhabited.

Source calibration: Wilson, *Confinement of Quarks*, Phys. Rev. D 10 (1974),
DOI 10.1103/PhysRevD.10.2445.  The owner classification and promotion guard
are DASHI constructions.
"""

from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]


def read(relative: str) -> str:
    return (ROOT / relative).read_text(encoding="utf-8")


def require(text: str, marker: str) -> None:
    assert marker in text, marker


def main() -> None:
    boundary = read(
        "DASHI/Physics/YangMills/YMClayLiteralWilsonRouteSThreeInputBoundaryExact.agda"
    )
    donor = read(
        "DASHI/Physics/YangMills/YMClayAristotleRouteSLiteralWilsonDonorExact.agda"
    )
    conclusion = read(
        "DASHI/Physics/YangMills/YMClayCanonicalMassGapConclusionExact.agda"
    )
    frontier = read(
        "DASHI/Physics/YangMills/YMClayOutstandingPhysicalFrontierExact.agda"
    )
    p408 = read(
        "DASHI/Physics/YangMills/YMClayP408P33SameObjectWeldExact.agda"
    )
    wext_completion = read(
        "DASHI/Physics/YangMills/YangMillsSourceFirstWilsonWEXTCompletionRound574Exact.agda"
    )
    preferred_wext = read(
        "DASHI/Physics/YangMills/YangMillsPreferredWilsonWEXTSourceRound576Exact.agda"
    )
    same_h = read(
        "DASHI/Physics/YangMills/YangMillsPreferredSameHamiltonianTransferRound577Exact.agda"
    )
    actual_group = read(
        "DASHI/Physics/YangMills/YangMillsActualGroupSourceFirstCompleteRound571Exact.agda"
    )
    critical_path = read(
        "DASHI/Physics/YangMills/YangMillsClayCriticalPathRound558Exact.agda"
    )
    p1 = read(
        "DASHI/Physics/YangMills/YMClayLiteralWilsonP1FiniteClusteringExact.agda"
    )
    p2 = read(
        "DASHI/Physics/YangMills/YMClayLiteralWilsonP2ExpectationConvergenceExact.agda"
    )
    p2_native = read(
        "DASHI/Physics/YangMills/YMClayLiteralWilsonP2NativeMeasureExact.agda"
    )
    p3 = read(
        "DASHI/Physics/YangMills/YMClayLiteralWilsonP3SameOSCorrelationExact.agda"
    )
    p1_source = read(
        "DASHI/Physics/YangMills/BalabanCMP116SelectedJCommonDomainRound327Exact.agda"
    )
    h3 = read(
        "DASHI/Physics/YangMills/YangMillsDirectSourceOSReconstructedSpectrumH3Exact.agda"
    )
    h3_real = read(
        "DASHI/Physics/YangMills/YangMillsClayCMP119RealSameOSH3Exact.agda"
    )
    h5 = read(
        "DASHI/Physics/YangMills/YangMillsDirectSourceOSCompactSimpleH5Exact.agda"
    )
    r445 = read(
        "DASHI/Physics/YangMills/BalabanClayT5MarkedPreferredExpectationRound445Exact.agda"
    )
    native_measure = read(
        "DASHI/Physics/YangMills/BalabanLiteralWilsonNativePhysicalMeasureExact.agda"
    )
    native_thermo = read(
        "DASHI/Physics/YangMills/BalabanLiteralWilsonNativeThermodynamicProducerExact.agda"
    )
    source_first_jet = read(
        "DASHI/Physics/YangMills/BalabanLiteralTwoWilsonSourceFirstJetLocalizationExact.agda"
    )
    pinned_carrier = read(
        "DASHI/Physics/YangMills/YangMillsClayPinnedCMP119CovarianceCarrierExact.agda"
    )
    real_clustering = read(
        "DASHI/Physics/YangMills/YangMillsClayPinnedCMP119RealCMP116ClusteringExact.agda"
    )
    real_upper = read(
        "DASHI/Physics/YangMills/YangMillsClayPinnedCMP119RealCMP116PhysicalUpperExact.agda"
    )
    real_wilson = read(
        "DASHI/Physics/YangMills/YangMillsClayCMP119RealSelectedWilsonH2Exact.agda"
    )
    original_real = read(
        "DASHI/Physics/YangMills/YMClayD1OriginalRealCMP116VariableCutoffExact.agda"
    )
    original_full = read(
        "DASHI/Physics/YangMills/YMClayD1OriginalFullWilsonSmallLargeFieldExact.agda"
    )
    all_times = read(
        "DASHI/Physics/YangMills/YMClayOriginalWilsonMarkedOS1AllTimesProducerWeldExact.agda"
    )
    jet_source = read(
        "DASHI/Physics/YangMills/BalabanLiteralTwoWilsonSourceFirstJetLocalizationExact.agda"
    )
    tail_source = read(
        "DASHI/Physics/YangMills/BalabanLiteralTwoWilsonCMP116ConnectingTailExact.agda"
    )
    six_factor = read(
        "DASHI/Physics/YangMills/BalabanClayT2LiteralWilsonSixFactorProducerExact.agda"
    )
    r413_owner = read(
        "DASHI/Physics/YangMills/BalabanLiteralTwoWilsonR413FourStageConstructorExact.agda"
    )
    r415_owner = read(
        "DASHI/Physics/YangMills/BalabanLiteralTwoWilsonR415CompletionExact.agda"
    )
    r556_owner = read(
        "DASHI/Physics/YangMills/BalabanLiteralTwoWilsonR556CompletionExact.agda"
    )

    # Route-S terminal input classes are exactly the three named fields.
    for marker in (
        "FiniteLiteralWilsonClustering : Set",
        "ThreeLiteralWilsonExpectationLimits : Set",
        "SameOSCorrelationIsContinuumCovariance : Set",
        "exactlyThreePhysicalInputClasses = true",
        "threePhysicalInputsAreAutomaticallyInhabited = false",
        "physicalThreeInputBoundaryLevel : ProofLevel",
        "physicalThreeInputBoundaryLevel = conditional",
        "clayPromotion = false",
    ):
        require(boundary, marker)

    # The imported Lean donor pays its compiler surface but explicitly does
    # not manufacture the physical inputs.
    for marker in (
        "routeSLeanKernelRevalidatedAtSuppliedProject = true",
        "routeSLeanTheoremIsAgdaKernelProof = false",
        "routeSLeanTheoremManufacturesPhysicalInputs = false",
        "terminalRouteSAssemblyLeanPaid = true",
        "clayPromotion = false",
    ):
        require(donor, marker)

    # The Agda canonical endpoint is still a conditional assembly from the
    # vacuum-gap datum; a type-shaped conclusion is not a physical witness.
    for marker in (
        "canonicalEndgameCompilerPresent",
        "canonicalConclusionAssemblyLevel = conditional",
        "canonicalConclusionVacuumSectorAnalyticsLevel = standardImported",
    ):
        require(conclusion, marker)

    # The broader F1/F3/F4 frontier remains a record of required physical
    # witnesses, not a constructed inhabitant.
    for marker in (
        "f1LiteralWilsonUniformGap : LiteralWilsonUniformGapTrajectory",
        "f3PhysicalContinuumLimit : PhysicalContinuumLimitWitness",
        "f1Level : ProofLevel",
        "f1Level = conditional",
        "varyingCarrierEmbeddingsRemainF3Data = true",
    ):
        require(frontier, marker)

    # The P.408 weld is real progress but has the same explicit conditional
    # boundary; it cannot be counted as Route-S completion.
    require(p408, "record P33SameObjectProducer")
    require(p408, "markedNormalizationToBondAt")
    require(p408, "p33SameObjectBidiMiddleIdentity")

    # The later source-first path is the preferred terminal-facing route.  Its
    # compiler arrows are present, but its physical leaves remain fail-closed.
    for marker in (
        "finalWilsonShellCompilerLevel : ProofLevel",
        "sourceFirstWilsonWEXTCompletionLevel = conditional",
        "finalShellBoundStoredAsPhysicalInput = false",
    ):
        require(wext_completion, marker)

    for marker in (
        "round576PreferredWEXTCompilerLevel = machineChecked",
        "round576MagnitudeCalibrationPhysicalInputRequired = false",
        "wilsonMixedLogClusterExpansionLevel",
        "wilsonConnectingWeightTailLevel",
    ):
        require(preferred_wext, marker)

    for marker in (
        "selectedHamiltonianIsReconstructedByConstruction = true",
        "postHocHamiltonianEqualityRequired = false",
        "literalRound577TransferCoordinateOfReconstructedHamiltonianLevel =",
    ):
        require(same_h, marker)

    for marker in (
        "literalRound571ActualCompactSimpleWitnessLevel =",
        "literalRound571ActualQuantitativeBoundsLevel =",
        "literalRound571FiveBlockPhysicalDataLevel =",
        "literalRound571SourceFirstActualGroupCompleteLevel = conditional",
    ):
        require(actual_group, marker)

    for marker in (
        "criticalFamilyCount = 7",
        "b1SourceFirstWilsonWEXT",
        "b2SameHamiltonian",
        "g1ActualCompactSimple",
        "h6MinimalWardNontriviality",
        "fullCLayerRetainedForConservativeClayExistence = true",
    ):
        require(critical_path, marker)

    # The three Route-S inputs have a sharper owner cut than the boundary
    # record alone exposes. P1 and P2 are compiler surfaces after their
    # source-family inputs; P3 retains only the actual OS-spectrum equality.
    for marker in (
        "newFiniteClusteringInequalityRequiredAfterR320 = false",
        "selectedR320LocalizationStillPhysical = true",
        "literalWilsonSameCarrierPresentationStillPhysical = true",
        "p1FiniteLiteralWilsonClusteringCompilerLevel : ProofLevel",
    ):
        require(p1, marker)

    for marker in (
        "threeExpectationLimitsIndependentPhysicalLeaves = false",
        "sameCarrierWilsonPresentationStillPhysical = true",
        "p2ExpectationConvergenceCompilerLevel : ProofLevel",
    ):
        require(p2, marker)

    # The TOE/R556 imports must retain their theorem-bearing owners.  Empty
    # modules here create a false terminal surface even before the physical
    # Route-S leaves are considered.
    for text, markers in (
        (
            r413_owner,
            ("record LiteralTwoWilsonR413FourStageSource", "asCanonicalTwiceMarkedFourStage"),
        ),
        (
            r415_owner,
            ("record LiteralTwoWilsonR415Source", "literalTwoWilsonFiniteCovarianceDecay"),
        ),
        (
            r556_owner,
            ("record LiteralTwoWilsonQuarterDyadicFamily", "finiteCovarianceBelowCanonicalDyadicShell"),
        ),
    ):
        for marker in markers:
            require(text, marker)

    for marker in (
        "p2NativeIndependentMomentSelectionRequired = false",
        "p2CanonicalMarkedSourceCompilerLevel = conditional",
        "nativeWilsonP2Limits",
    ):
        require(p2_native, marker)

    # Native Wilson algebra is a real same-object compiler surface, but it
    # consumes the R445 tail/moment witnesses; it does not create them.
    for marker in (
        "nativeWilsonThermodynamicCompilerLevel = machineChecked",
        "NativeWilsonThermodynamicInputs",
    ):
        require(native_thermo, marker)
    for marker in (
        "nativeWilsonPhysicalMeasureData",
        "nativeWilsonR445MarkedPreferredCompilerLevel = conditional",
        "nativeWilsonR445PhysicalTailInputsLevel",
    ):
        require(native_measure, marker)

    # The source-first jet route reaches the exact R556 carrier without a
    # representation adapter, while its analytic/localization fields remain
    # the actual P1 physical leaves.
    for marker in (
        "sourceFirstLiteralWilsonJetsCompileToR556",
        "literalSourceFirstClusterBidegree11GermLevel",
        "literalPointwiseWilsonJetLocalizationLevel = conditional",
        "literalLocalizedWilsonShellChargeSumLevel = conditional",
    ):
        require(source_first_jet, marker)

    for marker in (
        "postHocCorrelationIdentityStillPhysical = false",
        "sameReconstructedHamiltonianSpectrumStillPhysical = true",
        "p3SameReconstructedHamiltonianSpectrumLevel = conditional",
    ):
        require(p3, marker)

    for marker in (
        "selectedPhysicalJEqualsCMP116SourceCoordinateStillSameObjectDebt",
        "publishedLocalizationApplicationStillRequired",
        "commonDomainPackageCompilesDirectlyToR320",
    ):
        require(p1_source, marker)

    # H3/H5 have the correct terminal consumers and compiler arrows. Their
    # physical fields must not be mistaken for inhabited spectrum/group data.
    for marker in (
        "directH3SameOSCompilerLevel : ProofLevel",
        "directH3SameOSPhysicalInstantiationLevel = conditional",
    ):
        require(h3, marker)

    for marker in (
        "cmp119RealSameHCompilerLevel : ProofLevel",
        "cmp119RealSameHPhysicalSpectrumLevel : ProofLevel",
        "cmp119RealSameHPhysicalSpectrumLevel = conditional",
    ):
        require(h3_real, marker)

    for marker in (
        "constructionForEveryLiteralCompactSimpleGroup",
        "directH5PhysicalParametricContinuationLevel = conditional",
    ):
        require(h5, marker)

    # P2's native endpoint is real compiler machinery, but R445 still needs
    # its same-family tail/UI input. The pinned CMP119 carrier is a separate
    # real-valued configuration carrier and cannot be silently substituted for
    # the native rational Wilson carrier.
    for marker in (
        "momentRealization :",
        "boundedObservableTail :",
        "weakConvergencePlusUniformIntegrability :",
        "round445BoundedTailInputsLevel = conditional",
    ):
        require(r445, marker)
    for marker in (
        "nativeWilsonPreferredFromMarked",
        "nativeWilsonR445PhysicalTailInputsLevel",
        "nativeWilsonR445MarkedPreferredCompilerLevel = conditional",
    ):
        require(native_measure, marker)
    for marker in (
        "cmp119PhysicalMeasureConvergenceDataFromFamily",
        "ExpectationMeasure : Set → Set",
        "finiteExpectation family cutoff observable",
    ):
        require(pinned_carrier, marker)
    # The rational native/R445 route is conditional, but the repository also
    # contains a separate real CMP119 carrier. On that carrier R278 proves the
    # three selected expectation limits directly; only the same-object Wilson
    # presentation remains physical. This is an admissible P2 bypass, not a
    # reason to import R445 into the real carrier.
    for marker in (
        "record CMP119RealSelectedExpectationLimits",
        "leftExpectationConverges :",
        "rightExpectationConverges :",
        "productExpectationConverges :",
        "selectedExpectationLimits :",
        "cmp119RealSelectedWilsonH2CompilerLevel : ProofLevel",
        "cmp119RealSelectedWilsonH2PhysicalPresentationLevel = conditional",
    ):
        require(real_wilson, marker)

    # Preferred P1 source-first owner on the actual real CMP119 family.
    # Finite/continuum transport is compiled; source applicability and
    # source-envelope calibration remain theorem-bearing fields.
    for marker in (
        "sourceMagnitudeIsFinitePhysicalCovariance :",
        "literalRealCMP116FinitePhysicalApplicationLevel = conditional",
        "literalRealCMP116PhysicalRateCalibrationLevel = conditional",
        "literalRealCMP116ContinuumClusteringCompilerLevel = machineChecked",
    ):
        require(real_clustering, marker)
    for marker in (
        "literalRealCMP116PhysicalUpperCompilerLevel : ProofLevel",
        "literalRealCMP116PhysicalUpperCalibrationLevel : ProofLevel",
        "literalRealCMP116PhysicalUpperCalibrationLevel = conditional",
    ):
        require(real_upper, marker)

    # The direct original-Wilson route is a stronger existing middle than the
    # pinned real carrier. It compiles the actual changing-cutoff covariance
    # into the geometric shell, but deliberately leaves the source estimate
    # and physical decay calibration as fields of the same object.
    for marker in (
        "sourceResponseIsActualOriginalWilsonJet :",
        "uniformSourceEnvelope :",
        "upperHasUniformGeometricRate :",
        "originalWilsonRealCovarianceGeometricBound :",
    ):
        require(original_real, marker)
    for marker in (
        "realCMP116SelectionProvidesOriginalSmallLargeSource :",
        "originalFullWilsonUniformGeometricClustering :",
        "realCMP116SelectionProvidesOriginalFullWilsonUniformGeometricClustering :",
        "Neither A nor C is asserted as an established result here.",
    ):
        require(original_full, marker)

    # The all-times BIDI object is the canonical shared middle for the
    # continuum and OS consumers. It supplies the quantifier discipline and
    # carrier reuse, but its literal W1/W3 source and same-H endpoint remain
    # theorem-bearing inputs.
    for marker in (
        "originalMarkedOS1CompilesToR556",
        "originalMarkedOS1ContinuumWilsonClustering",
        "originalMarkedOS1AllPairsTimes",
        "originalMarkedOS1SameSpectrumClustering",
        "OriginalWilsonMarkedOS1PhysicalInputs",
        "LiteralWilsonMarkedLocalizationSource",
        "Terminal gap NOT proved here.",
    ):
        require(all_times, marker)

    # The P1 source is also decomposed into the actual literal two-Wilson
    # producer. These are the source fields, not extra interfaces: the jet
    # identity/localization and CMP116 charge tail feed the WEXT consumer,
    # while the six-factor package is the activity bound underneath them.
    for marker in (
        "SourceFirstLiteralWilsonJetLocalization",
        "normalizedJetAt :",
        "pointwiseLiteralWilsonJetLocalization :",
        "localizedLiteralShellChargeSum :",
        "literalPointwiseWilsonJetLocalizationLevel = conditional",
        "literalLocalizedWilsonShellChargeSumLevel = conditional",
    ):
        require(jet_source, marker)
    for marker in (
        "TwoWilsonCMP116PhysicalShellPayment",
        "chargeSumBelowPhysicalRootedShell :",
        "twoWilsonPointwiseCMP116ChargeLevel = conditional",
        "twoWilsonChargeSumBelowRootedTailLevel = conditional",
        "twoWilsonSignedCovarianceSameObjectLevel = conditional",
    ):
        require(tail_source, marker)
    for marker in (
        "LiteralWilsonSixFactorData",
        "physicalFactorProductBelowOneSixteenth :",
        "literalSixComponentAnalyticInputsLevel = conditional",
    ):
        require(six_factor, marker)

    print("YM Route-S boundary audit: PASS")
    print("terminal compiler surface: paid/imported")
    print("physical Route-S inputs: exactly three, still conditional")
    print("P.408/P.33 weld: present, but not a Route-S completion witness")
    print("preferred source-first path: compiler arrows present; W1/W3, B2, G1/H6 physical leaves remain")
    print("Route-S min-cut: P1 direct CMP116 envelope/rate OR literal W1/W3 localization, P2 real-carrier Wilson presentation OR rational R445/native inputs, P3 OS-spectrum identification")
    print("terminal owner audit: H3 compiler present; physical H3 and all-group continuation remain conditional")
    print("P2 carrier audit: real CMP119 expectation limits compile directly; real Wilson presentation remains conditional; rational R445 tail/UI remains conditional")
    print("P1 carrier audit: real CMP119 finite-to-continuum compiler present; source applicability/calibration remain conditional")
    print("direct original-Wilson audit: changing-cutoff covariance-to-shell compiler present; source estimate and physical decay remain conditional")
    print("all-times BIDI audit: one shared Wilson/R556/R551/R281 carrier present; literal W1/W3 and same-H endpoint remain conditional")
    print("P1 source-owner audit: literal jet/CMP116 tail/six-factor compilers present; pointwise localization, charge tail, and six-component inputs remain conditional")


if __name__ == "__main__":
    main()
