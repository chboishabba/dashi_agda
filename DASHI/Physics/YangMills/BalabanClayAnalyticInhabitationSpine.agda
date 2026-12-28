module DASHI.Physics.YangMills.BalabanClayAnalyticInhabitationSpine where

open import Agda.Builtin.Bool using (Bool; false)
open import DASHI.Physics.YangMills.CompactLieProofLevel

import DASHI.Physics.YangMills.BalabanConcreteFiniteBackgroundCutset
import DASHI.Physics.YangMills.BalabanPatchTransferAnalyticReduction
import DASHI.Physics.YangMills.BalabanExactPatchTransferCalculus
import DASHI.Physics.YangMills.BalabanClayAnalyticConcreteDefinitions
import DASHI.Physics.YangMills.BalabanBulkPropagatorAnalyticInhabitation
import DASHI.Physics.YangMills.BalabanFiniteFourierHodgeReduction
import DASHI.Physics.YangMills.BalabanPeriodicTorus4Carrier
import DASHI.Physics.YangMills.BalabanPeriodicTorus4Fourier
import DASHI.Physics.YangMills.BalabanPeriodicDifferenceSymbols
import DASHI.Physics.YangMills.BalabanPeriodicBlockSymbolGap
import DASHI.Physics.YangMills.BalabanPeriodicFiniteFourierHodgeCertificate
import DASHI.Physics.YangMills.BalabanPeriodicFourierNormalizationMatching
import DASHI.Physics.YangMills.BalabanPeriodicPhysicalConstraintMatching
import DASHI.Physics.YangMills.BalabanBoolean4BlockPoincareExact
import DASHI.Physics.YangMills.BalabanBoolean4PhysicalBlockLiftExact
import DASHI.Physics.YangMills.BalabanPath3PoincareExact
import DASHI.Physics.YangMills.BalabanRationalLDLCertificate
import DASHI.Physics.YangMills.BalabanPath4GeneratedLDLCertificate
import DASHI.Physics.YangMills.BalabanPhysicalBlockFibreCarrier
import DASHI.Physics.YangMills.BalabanPhysicalBlockFibreSumsExact
import DASHI.Physics.YangMills.BalabanPath4PhysicalFibreMatchExact
import DASHI.Physics.YangMills.BalabanPath4AxisAverageExact
import DASHI.Physics.YangMills.BalabanFourAxisMartingaleExact
import DASHI.Physics.YangMills.BalabanFourDimensionalLDLTensorization
import DASHI.Physics.YangMills.BalabanFourDimensionalHaloOverlapExact
import DASHI.Physics.YangMills.BalabanSU2AdjointTransportExact
import DASHI.Physics.YangMills.BalabanSU2AdjointOrderedReduction
import DASHI.Physics.YangMills.BalabanSU2AdjointRadiusSquared
import DASHI.Physics.YangMills.BalabanSU2TransportTelescopingExact
import DASHI.Physics.YangMills.BalabanSU2TransportPathNormBound
import DASHI.Physics.YangMills.BalabanDyadicQuantitativeRegionExact
import DASHI.Physics.YangMills.BalabanWilsonRGCoefficientCombinatoricsExact
import DASHI.Physics.YangMills.BalabanNonlinearDifferenceIdentitiesExact
import DASHI.Physics.YangMills.BalabanQuadraticOperatorPerturbationExact
import DASHI.Physics.YangMills.BalabanMultilinearLipschitzCalculus
import DASHI.Physics.YangMills.BalabanCollarPatchResidualBudgetExact
import DASHI.Physics.YangMills.BalabanDyadicTerminalScaleExact
import DASHI.Physics.YangMills.BalabanRunningCouplingIterationExact
import DASHI.Physics.YangMills.BalabanRootedPolymerWordEntropyExact
import DASHI.Physics.YangMills.BalabanTraceKoteckyPreissGeometricExact
import DASHI.Physics.YangMills.BalabanTerminalScalePhysicalClustering
import DASHI.Physics.YangMills.BalabanTerminalKPPhysicalScaleAssembly
import DASHI.Physics.YangMills.BalabanPeriodicLocalBlockGapInhabitation
import DASHI.Physics.YangMills.BalabanPeriodicBulkHessianGreenClosure
import DASHI.Physics.YangMills.BalabanPeriodicPatchGreenTransfer
import DASHI.Physics.YangMills.BalabanPeriodicConstructiveCompletionSpine
import DASHI.Physics.YangMills.BalabanPublishedAnalyticAuthorities
import DASHI.Physics.YangMills.BalabanPublishedAuthorityAdapters
import DASHI.Physics.YangMills.BalabanPublishedSourceTheoremAuthorities
import DASHI.Physics.YangMills.BalabanExactPublishedCarrierMatching
import DASHI.Physics.YangMills.BalabanPublishedSourceToDashi
import DASHI.Physics.YangMills.BalabanOneStepAllScaleAnalyticInhabitation
import DASHI.Physics.YangMills.BalabanThermodynamicContinuumOSAnalyticInhabitation
import DASHI.Physics.YangMills.BalabanUniformPhysicalMassGapAnalyticInhabitation
import DASHI.Physics.YangMills.BalabanUnconditionalSolutionCertificate
import DASHI.Physics.YangMills.YMClayOriginalWilsonLiteralSupportProducerExact
import DASHI.Physics.YangMills.BalabanSu3SingleBlockWeakCouplingActivityExact
import DASHI.Physics.YangMills.YMClaySU3CenterSectorSplitExact as YMClaySU3CenterSectorSplitExact

------------------------------------------------------------------------
-- One fail-closed status ledger for the complete mathematical cutset.
------------------------------------------------------------------------

bulkFiniteBackgroundAssemblyLevel : ProofLevel
bulkFiniteBackgroundAssemblyLevel = machineChecked

periodicTorus4CarrierLevel : ProofLevel
periodicTorus4CarrierLevel = machineChecked

periodicFiniteFourierDefinitionLevel : ProofLevel
periodicFiniteFourierDefinitionLevel = machineChecked

periodicFiniteAbelianFourierAuthorityLevel : ProofLevel
periodicFiniteAbelianFourierAuthorityLevel = standardImported

periodicFourierNormalizationMatchingLevel : ProofLevel
periodicFourierNormalizationMatchingLevel = machineChecked

periodicDifferenceDefinitionLevel : ProofLevel
periodicDifferenceDefinitionLevel = machineChecked

periodicDifferenceFourierAuthorityLevel : ProofLevel
periodicDifferenceFourierAuthorityLevel = standardImported

periodicConstraintRemovalAssemblyLevel : ProofLevel
periodicConstraintRemovalAssemblyLevel = machineChecked

periodicPhysicalConstraintAdapterLevel : ProofLevel
periodicPhysicalConstraintAdapterLevel = machineChecked

periodicPhysicalConstraintFourierInputLevel : ProofLevel
periodicPhysicalConstraintFourierInputLevel = conditional

periodicLocalBlockGapAssemblyLevel : ProofLevel
periodicLocalBlockGapAssemblyLevel = machineChecked

periodicHighFrequencyTrigonometricInputLevel : ProofLevel
periodicHighFrequencyTrigonometricInputLevel = standardImported

periodicLocalBlockGapInputLevel : ProofLevel
periodicLocalBlockGapInputLevel = conditional

boolean4ExactLocalGapLevel : ProofLevel
boolean4ExactLocalGapLevel = machineChecked

boolean4TranslatedHaloHodgeLiftLevel : ProofLevel
boolean4TranslatedHaloHodgeLiftLevel = machineChecked

boolean4PhysicalSpacingNormalizationLevel : ProofLevel
boolean4PhysicalSpacingNormalizationLevel = machineChecked

path3ExactOneDimensionalGapLevel : ProofLevel
path3ExactOneDimensionalGapLevel = machineChecked

arbitraryLengthLDLCertificateConsumerLevel : ProofLevel
arbitraryLengthLDLCertificateConsumerLevel = machineChecked

path4GeneratedLDLConsumptionLevel : ProofLevel
path4GeneratedLDLConsumptionLevel = machineChecked

physicalBlockSiteAndEdgeCarrierLevel : ProofLevel
physicalBlockSiteAndEdgeCarrierLevel = machineChecked

physicalAxisFibreCarrierLevel : ProofLevel
physicalAxisFibreCarrierLevel = machineChecked

physicalFibreScaledMeanZeroLevel : ProofLevel
physicalFibreScaledMeanZeroLevel = machineChecked

physicalFibreEnergyIdentificationLevel : ProofLevel
physicalFibreEnergyIdentificationLevel = machineChecked

physicalFibreScaledVarianceIdentityLevel : ProofLevel
physicalFibreScaledVarianceIdentityLevel = machineChecked

path4PhysicalFibreLDLMatchLevel : ProofLevel
path4PhysicalFibreLDLMatchLevel = machineChecked

path4PhysicalFibrePoincareLevel : ProofLevel
path4PhysicalFibrePoincareLevel = machineChecked

path4AxisAverageIdempotenceLevel : ProofLevel
path4AxisAverageIdempotenceLevel = computed

path4AxisAverageCommutationLevel : ProofLevel
path4AxisAverageCommutationLevel = computed

path4AxisCenteringMeanZeroLevel : ProofLevel
path4AxisCenteringMeanZeroLevel = machineChecked

path4MartingaleDecompositionLevel : ProofLevel
path4MartingaleDecompositionLevel = machineChecked

fourAxisVarianceFromOrthogonalityLevel : ProofLevel
fourAxisVarianceFromOrthogonalityLevel = machineChecked

fourDimensionalLDLTensorizationAssemblyLevel : ProofLevel
fourDimensionalLDLTensorizationAssemblyLevel = machineChecked

physicalFourDimensionalFibreDecompositionLevel : ProofLevel
physicalFourDimensionalFibreDecompositionLevel = conditional

physicalFourAxisMartingaleOrthogonalityLevel : ProofLevel
physicalFourAxisMartingaleOrthogonalityLevel = conditional

arbitraryFixedSideTensorizationLevel : ProofLevel
arbitraryFixedSideTensorizationLevel = conditional

physicalBlockEnumerationDuplicateFreeLevel : ProofLevel
physicalBlockEnumerationDuplicateFreeLevel = conditional

regularFourDimensionalHaloOverlapCountLevel : ProofLevel
regularFourDimensionalHaloOverlapCountLevel = machineChecked

physicalBlockOriginOffsetBijectionLevel : ProofLevel
physicalBlockOriginOffsetBijectionLevel = conditional

physicalHaloOverlapCountingLevel : ProofLevel
physicalHaloOverlapCountingLevel = conditional

periodicFiniteFourierHodgeAdapterLevel : ProofLevel
periodicFiniteFourierHodgeAdapterLevel = machineChecked

su2AdjointExactDisplacementLevel : ProofLevel
su2AdjointExactDisplacementLevel = machineChecked

su2AdjointDiscardedSquareIdentityLevel : ProofLevel
su2AdjointDiscardedSquareIdentityLevel = computed

su2AdjointOrderedSquareReductionLevel : ProofLevel
su2AdjointOrderedSquareReductionLevel = machineChecked

su2AdjointSquaredRadiusConsequenceLevel : ProofLevel
su2AdjointSquaredRadiusConsequenceLevel = machineChecked

su2ExponentialImaginaryRadiusMatchLevel : ProofLevel
su2ExponentialImaginaryRadiusMatchLevel = conditional

su2ImaginaryPartAndNormPassageLevel : ProofLevel
su2ImaginaryPartAndNormPassageLevel = conditional

su2TransportTelescopingLevel : ProofLevel
su2TransportTelescopingLevel = machineChecked

su2TransportPathLengthAssemblyLevel : ProofLevel
su2TransportPathLengthAssemblyLevel = machineChecked

su2OneLinkOrderedRadiusLevel : ProofLevel
su2OneLinkOrderedRadiusLevel = conditional

candidateDyadicQuantitativeRegionLevel : ProofLevel
candidateDyadicQuantitativeRegionLevel = computed

wilsonRGIncidenceCoefficientArithmeticLevel : ProofLevel
wilsonRGIncidenceCoefficientArithmeticLevel = computed

fiveAndSevenCanonicalCoefficientLevel : ProofLevel
fiveAndSevenCanonicalCoefficientLevel = computed

quadraticOperatorPerturbationAlgebraLevel : ProofLevel
quadraticOperatorPerturbationAlgebraLevel = machineChecked

bilinearLipschitzReductionLevel : ProofLevel
bilinearLipschitzReductionLevel = machineChecked

trilinearLipschitzReductionLevel : ProofLevel
trilinearLipschitzReductionLevel = machineChecked

literalWilsonRGOperatorCoefficientEstimateLevel : ProofLevel
literalWilsonRGOperatorCoefficientEstimateLevel = conditional

physicalHessianCoefficientDerivationLevel : ProofLevel
physicalHessianCoefficientDerivationLevel = conditional

literalSevenComponentMapInstantiationsLevel : ProofLevel
literalSevenComponentMapInstantiationsLevel = conditional

physicalSevenNonlinearCoefficientDerivationLevel : ProofLevel
physicalSevenNonlinearCoefficientDerivationLevel = conditional

candidateCollarResidualArithmeticLevel : ProofLevel
candidateCollarResidualArithmeticLevel = computed

physicalCollarSchurDerivationLevel : ProofLevel
physicalCollarSchurDerivationLevel = conditional

periodicFivePerturbationAssemblyLevel : ProofLevel
periodicFivePerturbationAssemblyLevel = machineChecked

periodicFivePerturbationInputLevel : ProofLevel
periodicFivePerturbationInputLevel = conditional

periodicFullHessianCoercivityAssemblyLevel : ProofLevel
periodicFullHessianCoercivityAssemblyLevel = machineChecked

periodicFiniteCoerciveInverseInputLevel : ProofLevel
periodicFiniteCoerciveInverseInputLevel = standardImported

periodicBulkGreenKernelInputLevel : ProofLevel
periodicBulkGreenKernelInputLevel = standardImported

periodicPatchTransferAssemblyLevel : ProofLevel
periodicPatchTransferAssemblyLevel = machineChecked

periodicConcretePatchGeometryInputLevel : ProofLevel
periodicConcretePatchGeometryInputLevel = conditional

periodicConstructiveCompletionSpineAssemblyLevel : ProofLevel
periodicConstructiveCompletionSpineAssemblyLevel = machineChecked

periodicPatchResidualInputLevel : ProofLevel
periodicPatchResidualInputLevel = conditional

periodicOneStepAllScaleInputLevel : ProofLevel
periodicOneStepAllScaleInputLevel = conditional

rootedTraceWordEnumerationLevel : ProofLevel
rootedTraceWordEnumerationLevel = machineChecked

rootedTraceEntropyCountLevel : ProofLevel
rootedTraceEntropyCountLevel = machineChecked

traceSuppressionBeatsBranchingLevel : ProofLevel
traceSuppressionBeatsBranchingLevel = computed

finiteTraceKoteckyPreissBoundLevel : ProofLevel
finiteTraceKoteckyPreissBoundLevel = machineChecked

physicalPolymerTraceEncodingLevel : ProofLevel
physicalPolymerTraceEncodingLevel = conditional

literalWilsonSupportProducerLevel : ProofLevel
literalWilsonSupportProducerLevel = machineChecked

literalWilsonSupportCoverageLevel : ProofLevel
literalWilsonSupportCoverageLevel = machineChecked

literalWilsonSupportDepthBoundLevel : ProofLevel
literalWilsonSupportDepthBoundLevel = machineChecked

singleBlockWeakCouplingActivityLevel : ProofLevel
singleBlockWeakCouplingActivityLevel =
  BalabanSu3SingleBlockWeakCouplingActivityExact.singleBlockActivityProofLevel

singleBlockLocalChartLevel : ProofLevel
singleBlockLocalChartLevel =
  BalabanSu3SingleBlockWeakCouplingActivityExact.singleBlockUsesLocalChartLevel

singleBlockGaussianCompletionLevel : ProofLevel
singleBlockGaussianCompletionLevel =
  BalabanSu3SingleBlockWeakCouplingActivityExact.singleBlockUsesGaussianCompletionLevel

singleBlockPeierlsBranchLevel : ProofLevel
singleBlockPeierlsBranchLevel =
  BalabanSu3SingleBlockWeakCouplingActivityExact.singleBlockUsesPeierlsBranchLevel



physicalKoteckyPreissGeometricSumLevel : ProofLevel
physicalKoteckyPreissGeometricSumLevel = conditional

normalizedDyadicTerminalSpacingLevel : ProofLevel
normalizedDyadicTerminalSpacingLevel = machineChecked

runningCouplingFiniteIterationLevel : ProofLevel
runningCouplingFiniteIterationLevel = machineChecked

terminalOffsetSpacingFactorizationLevel : ProofLevel
terminalOffsetSpacingFactorizationLevel = machineChecked

finiteRGTransmutationInvarianceAssemblyLevel : ProofLevel
finiteRGTransmutationInvarianceAssemblyLevel = machineChecked

physicalBetaRemainderEstimateLevel : ProofLevel
physicalBetaRemainderEstimateLevel = conditional

physicalRunningCouplingScaleMatchingLevel : ProofLevel
physicalRunningCouplingScaleMatchingLevel = conditional

physicalTerminalOffsetBoundLevel : ProofLevel
physicalTerminalOffsetBoundLevel = conjectural

dimensionalTransmutationScaleMatchingLevel : ProofLevel
dimensionalTransmutationScaleMatchingLevel = conjectural

terminalKPPhysicalScaleAssemblyLevel : ProofLevel
terminalKPPhysicalScaleAssemblyLevel = machineChecked

terminalStepVClusterCarrierMatchingLevel : ProofLevel
terminalStepVClusterCarrierMatchingLevel = conditional

terminalPhysicalClusteringAssemblyLevel : ProofLevel
terminalPhysicalClusteringAssemblyLevel = machineChecked

terminalPolymerClusteringInputLevel : ProofLevel
terminalPolymerClusteringInputLevel = conditional

terminalPhysicalScaleComparisonInputLevel : ProofLevel
terminalPhysicalScaleComparisonInputLevel = conditional

periodicThermodynamicContinuumInputLevel : ProofLevel
periodicThermodynamicContinuumInputLevel = conjectural

periodicPhysicalGapInputLevel : ProofLevel
periodicPhysicalGapInputLevel = conjectural

finiteFourierHodgeReductionLevel : ProofLevel
finiteFourierHodgeReductionLevel = machineChecked

finiteFourierAndSymbolGapInputLevel : ProofLevel
finiteFourierAndSymbolGapInputLevel = conditional

bulkFiniteBackgroundInputLevel : ProofLevel
bulkFiniteBackgroundInputLevel = conditional

publishedPropagatorAndVariationalTheoremsLevel : ProofLevel
publishedPropagatorAndVariationalTheoremsLevel = standardImported

publishedSourceTheoremStatementLevel : ProofLevel
publishedSourceTheoremStatementLevel = standardImported

publishedSourceAuthorityConversionLevel : ProofLevel
publishedSourceAuthorityConversionLevel = machineChecked

publishedCarrierAdapterLevel : ProofLevel
publishedCarrierAdapterLevel = machineChecked

exactPublishedCarrierAdapterLevel : ProofLevel
exactPublishedCarrierAdapterLevel = machineChecked

publishedSourceToDashiAdapterLevel : ProofLevel
publishedSourceToDashiAdapterLevel = machineChecked

publishedCarrierMatchingLevel : ProofLevel
publishedCarrierMatchingLevel = conditional

patchTransferAssemblyLevel : ProofLevel
patchTransferAssemblyLevel = machineChecked

patchTransferInputLevel : ProofLevel
patchTransferInputLevel = conditional

oneStepAndAllScaleAssemblyLevel : ProofLevel
oneStepAndAllScaleAssemblyLevel = machineChecked

oneStepAndAllScaleInputLevel : ProofLevel
oneStepAndAllScaleInputLevel = conditional

thermodynamicAssemblyLevel : ProofLevel
thermodynamicAssemblyLevel = machineChecked

thermodynamicInputLevel : ProofLevel
thermodynamicInputLevel = conditional

continuumOSAssemblyLevel : ProofLevel
continuumOSAssemblyLevel = machineChecked

continuumOSInputLevel : ProofLevel
continuumOSInputLevel = conjectural

physicalMassGapAssemblyLevel : ProofLevel
physicalMassGapAssemblyLevel = machineChecked

physicalMassGapInputLevel : ProofLevel
physicalMassGapInputLevel = conjectural

unconditionalSolutionGateLevel : ProofLevel
unconditionalSolutionGateLevel = machineChecked

unconditionalSolutionInhabitationLevel : ProofLevel
unconditionalSolutionInhabitationLevel = conjectural

-- The nullary repository status remains false. The separate proof-relevant
-- `clayYangMillsSubmissionPromotion` function can return true only after an
-- `UnconditionalYangMillsSolution` value has actually been constructed.
clayYangMillsSubmissionPromoted : Bool
clayYangMillsSubmissionPromoted = false

------------------------------------------------------------------------
-- SU(3) discrete centre fibre / sector-local Wilson boundary.
------------------------------------------------------------------------

centerSectorCarrierLevel : ProofLevel
centerSectorCarrierLevel =
  YMClaySU3CenterSectorSplitExact.centerSectorCarrierLevel

centerSectorGroupLawLevel : ProofLevel
centerSectorGroupLawLevel =
  YMClaySU3CenterSectorSplitExact.centerSectorGroupLawLevel

centerSectorLocalChartArchitectureLevel : ProofLevel
centerSectorLocalChartArchitectureLevel =
  YMClaySU3CenterSectorSplitExact.centerSectorLocalChartArchitectureLevel

centerSectorLiteralEmbeddingLevel : ProofLevel
centerSectorLiteralEmbeddingLevel =
  YMClaySU3CenterSectorSplitExact.centerSectorLiteralEmbeddingLevel

centerSectorWilsonSumLevel : ProofLevel
centerSectorWilsonSumLevel =
  YMClaySU3CenterSectorSplitExact.centerSectorWilsonSumLevel

centerSectorWilsonKPBoundLevel : ProofLevel
centerSectorWilsonKPBoundLevel =
  YMClaySU3CenterSectorSplitExact.centerSectorWilsonKPBoundLevel

import DASHI.Physics.YangMills.YMClaySU3GellMann136BindingExact
import DASHI.Physics.YangMills.BalabanSu3SingleBlockPhase2AClosureExact as Phase2A
import DASHI.Physics.YangMills.BalabanSu3MultiScaleRGInductionExact as Phase2B
import DASHI.Physics.YangMills.YMClayD1VolumeUniformPolymerFactorizationExact as D1


------------------------------------------------------------------------
-- Unified Phase 2A composition owner.
------------------------------------------------------------------------

singleBlockPhase2ACompositionLevel : ProofLevel
singleBlockPhase2ACompositionLevel =
  Phase2A.finitePhase2ACompositionLevel

singleBlockPhase2AFiniteCentreLevel : ProofLevel
singleBlockPhase2AFiniteCentreLevel =
  Phase2A.finiteCentreSectorAlgebraLevel

singleBlockPhase2AFiniteGellMannLevel : ProofLevel
singleBlockPhase2AFiniteGellMannLevel =
  Phase2A.finiteGellMannSupportLevel

singleBlockPhase2AFinite136Level : ProofLevel
singleBlockPhase2AFinite136Level =
  Phase2A.finite136MultiplicityLevel

singleBlockPhase2ALiteralGateLevel : ProofLevel
singleBlockPhase2ALiteralGateLevel =
  Phase2A.literalMatrixTheoryLevel


------------------------------------------------------------------------
-- Unified Phase 2B finite scale induction owner.
------------------------------------------------------------------------

finiteDyadicRGInductionLevel : ProofLevel
finiteDyadicRGInductionLevel =
  Phase2B.finiteDyadicRGInductionLevel

phase2BPhysicalBetaRemainderLevel : ProofLevel
phase2BPhysicalBetaRemainderLevel =
  Phase2B.physicalBetaRemainderLevel

phase2BUniformActivityLevel : ProofLevel
phase2BUniformActivityLevel =
  Phase2B.allScaleUniformActivityLevel

phase2BInfraredContinuationLevel : ProofLevel
phase2BInfraredContinuationLevel =
  Phase2B.infraredContinuationLevel


------------------------------------------------------------------------
-- D1 retained-residual factorization owner.
------------------------------------------------------------------------

d1FiniteFactorizationLevel : ProofLevel
d1FiniteFactorizationLevel = D1.d1FiniteFactorizationLevel

d1LiteralWilsonIndependenceLevel : ProofLevel
d1LiteralWilsonIndependenceLevel = D1.d1LiteralWilsonIndependenceLevel

d1VolumeUniformKPLevel : ProofLevel
d1VolumeUniformKPLevel = D1.d1VolumeUniformKPLevel

d1AllScaleCompositionLevel : ProofLevel
d1AllScaleCompositionLevel = D1.d1AllScaleCompositionLevel


------------------------------------------------------------------------
-- E1 / D1 / D2 / N1 same-object continuation owner.
------------------------------------------------------------------------

import DASHI.Physics.YangMills.YMClayE1D1D2N1ContinuationExact as E1D1D2N1

e1D1D2N1SameObjectAssemblyLevel : ProofLevel
e1D1D2N1SameObjectAssemblyLevel =
  E1D1D2N1.e1D1D2N1SameObjectAssemblyLevel

e1OriginalFiniteSourceLevel : ProofLevel
e1OriginalFiniteSourceLevel =
  E1D1D2N1.e1OriginalFiniteSourceLevel

e1PhysicalContinuumLimitLevel : ProofLevel
e1PhysicalContinuumLimitLevel =
  E1D1D2N1.e1PhysicalContinuumLimitLevel

d1FiniteRetainedResidualLevel : ProofLevel
d1FiniteRetainedResidualLevel =
  E1D1D2N1.d1FiniteRetainedResidualLevel

d1PhysicalFullWilsonClusteringLevel : ProofLevel
d1PhysicalFullWilsonClusteringLevel =
  E1D1D2N1.d1PhysicalFullWilsonClusteringLevel

d2SameE1HamiltonianAssemblyLevel : ProofLevel
d2SameE1HamiltonianAssemblyLevel =
  E1D1D2N1.d2SameE1HamiltonianAssemblyLevel

d2PhysicalSpectralExclusionLevel : ProofLevel
d2PhysicalSpectralExclusionLevel =
  E1D1D2N1.d2PhysicalSpectralExclusionLevel

n1SameE1ObservableAssemblyLevel : ProofLevel
n1SameE1ObservableAssemblyLevel =
  E1D1D2N1.n1SameE1ObservableAssemblyLevel

n1PhysicalNoncollapseLevel : ProofLevel
n1PhysicalNoncollapseLevel =
  E1D1D2N1.n1PhysicalNoncollapseLevel

------------------------------------------------------------------------
-- The spine keeps the global promotion flag false.
------------------------------------------------------------------------

clayYangMillsSubmissionPromotedAfterE1D1D2N1 : Bool
clayYangMillsSubmissionPromotedAfterE1D1D2N1 = false


e1SelectedConvergenceCompilerLevel : ProofLevel
e1SelectedConvergenceCompilerLevel =
  E1D1D2N1.e1SelectedConvergenceCompilerLevel


e1D1D2N1PhysicalCompilerLevel : ProofLevel
e1D1D2N1PhysicalCompilerLevel =
  E1D1D2N1.e1D1D2N1PhysicalCompilerLevel

e1D1D2N1PhysicalPaymentLevel : ProofLevel
e1D1D2N1PhysicalPaymentLevel =
  E1D1D2N1.e1D1D2N1PhysicalPaymentLevel
