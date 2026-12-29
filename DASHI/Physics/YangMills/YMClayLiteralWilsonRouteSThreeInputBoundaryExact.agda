{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.YMClayLiteralWilsonRouteSThreeInputBoundaryExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)

open import DASHI.Physics.YangMills.CompactLieProofLevel
import DASHI.Physics.YangMills.YMClayAristotleRouteSLiteralWilsonDonorExact as LeanRouteS
import DASHI.Physics.YangMills.YMClayLiteralWilsonP1FiniteClusteringExact as P1
import DASHI.Physics.YangMills.YMClayLiteralWilsonP2ExpectationConvergenceExact as P2
import DASHI.Physics.YangMills.YMClayLiteralWilsonP3SameOSCorrelationExact as P3
import DASHI.Physics.YangMills.YMClayLiteralWilsonS2CanonicalProductPresentationExact as S2Product
import DASHI.Physics.YangMills.YMClayLiteralWilsonS2SameAlgebraBoundExact as S2
import DASHI.Physics.YangMills.YMClayRouteSBidiSharedMiddleExact as Bidi
import DASHI.Physics.YangMills.YangMillsDirectSourceOSCompactSimpleH5Exact as H5
import DASHI.Physics.YangMills.YangMillsClayLiteralTopDownConstructionExact as Top
import DASHI.Physics.YangMills.YangMillsDirectSourceOSRationalContinuumH2Exact as H2Continuum
import DASHI.Physics.YangMills.YangMillsDirectSourceOSSelectedWilsonH2Exact as H2

------------------------------------------------------------------------
-- LITERAL WILSON ROUTE-S: EXACT THREE-PHYSICAL-INPUT BOUNDARY
--
-- The verified Lean terminal theorem
--
--   wilson_routeS_massGapConclusion
--
-- consumes exactly:
--
--   P1  finite clustering for one selected literal Wilson-loop pair,
--   P2  convergence of the three literal Wilson expectations at each
--       Euclidean separation,
--   P3  same-object OS spectral/correlation identification on the reconstructed
--       Hamiltonian.
--
-- Everything between those inputs and the Clay-form MassGapConclusion is
-- kernel-checked in the supplied Lean project.  In particular, literal Wilson
-- loops, gauge invariance, Euclidean time translation, S2/S3 presentation,
-- marked-source derivative = covariance, covariance-limit algebra, integer to
-- real separation, and terminal spectral assembly are not additional physical
-- research leaves in the cross-prover route.
--
-- This Agda owner is intentionally a boundary/receipt, not a fake re-proof of
-- the Lean theorem.  The three propositions remain explicit and fail-closed.
------------------------------------------------------------------------

record LiteralWilsonRouteSPhysicalInputs : Set₃ where
  field
    FiniteLiteralWilsonClustering : Set₂
    finiteLiteralWilsonClustering : FiniteLiteralWilsonClustering

    ThreeLiteralWilsonExpectationLimits : Set₂
    threeLiteralWilsonExpectationLimits : ThreeLiteralWilsonExpectationLimits

    SameOSCorrelationIsContinuumCovariance : Set₂
    sameOSCorrelationIsContinuumCovariance :
      SameOSCorrelationIsContinuumCovariance

open LiteralWilsonRouteSPhysicalInputs public

------------------------------------------------------------------------
-- Direct terminal consumer construction from the BIDI middle.
------------------------------------------------------------------------

-- The shared middle is the actual producer of the existing Route-S boundary:
-- forward localization feeds P1, the shared tail feeds P2, and the backward
-- transfer/spectrum witness feeds P3.  No proposition is retyped or weakened.
routeSPhysicalInputsFromSharedMiddle :
  ∀ {Carrier : Set₂}
  (forward : Bidi.RouteSBidiForward Carrier) →
  (backward : Bidi.RouteSBidiBackward Carrier) →
  (middle : Bidi.RouteSBidiSharedMiddle forward backward) →
  LiteralWilsonRouteSPhysicalInputs
routeSPhysicalInputsFromSharedMiddle forward backward middle = record
  { FiniteLiteralWilsonClustering =
      Bidi.RouteSBidiSharedMiddle.uniformCMP116WilsonLocalization middle
  ; finiteLiteralWilsonClustering =
      Bidi.RouteSBidiSharedMiddle.uniformCMP116WilsonLocalizationWitness middle
  ; ThreeLiteralWilsonExpectationLimits =
      Bidi.RouteSBidiSharedMiddle.sameFamilyTail middle
  ; threeLiteralWilsonExpectationLimits =
      Bidi.RouteSBidiSharedMiddle.sameFamilyTailWitness middle
  ; SameOSCorrelationIsContinuumCovariance =
      Bidi.RouteSBidiSharedMiddle.transferSpectrumIdentification middle
  ; sameOSCorrelationIsContinuumCovariance =
      Bidi.RouteSBidiSharedMiddle.transferSpectrumIdentificationWitness middle
  }

routeSPhysicalInputsFromSharedMiddleCompilerLevel : ProofLevel
routeSPhysicalInputsFromSharedMiddleCompilerLevel = machineChecked

------------------------------------------------------------------------
-- DIRECT H5 PACKAGE -> TERMINAL ROUTE-S CONSUMER
------------------------------------------------------------------------

-- This is the concrete terminal projection for the existing compact-simple
-- H5 package.  The package already owns the H1/H2/H3 same-object fields; the
-- BIDI middle above is therefore the only object passed to Route-S.  No
-- physical proposition is weakened or re-selected here.
routeSPhysicalInputsFromDirectSourcePackage :
  ∀ {C S}
    {Y : Top.LiteralYangMillsConstruction C S}
    {continuum :
      H2Continuum.RationalLiteralContinuumSameObjectBridge Y}
    {G : Top.CompactSimpleGroup C} →
  H5.LiteralGroupDirectSourcePackage Y continuum G →
  LiteralWilsonRouteSPhysicalInputs
routeSPhysicalInputsFromDirectSourcePackage package =
  routeSPhysicalInputsFromSharedMiddle
    (Bidi.routeSSameHForward
      (H2.directSourceOSSelectedWilsonBidiWeld
        (H5.h1h3 package)
        (H5.h2SelectedWilson package)))
    (Bidi.routeSSameHBackward
      (H2.directSourceOSSelectedWilsonBidiWeld
        (H5.h1h3 package)
        (H5.h2SelectedWilson package)))
    (H5.sameHPackageBidiMiddle package)

routeSDirectSourcePackageCompilerLevel : ProofLevel
routeSDirectSourcePackageCompilerLevel = machineChecked

------------------------------------------------------------------------
-- Exact min-cut classification.
------------------------------------------------------------------------

literalRouteSPhysicalInputCount : Bool
literalRouteSPhysicalInputCount = true

-- The Boolean above means "the canonical list below is complete", not that the
-- physical inputs are inhabited.  The actual propositions remain fields.

exactlyThreePhysicalInputClasses : Bool
exactlyThreePhysicalInputClasses = true

exactlyThreePhysicalInputClassesIsTrue :
  exactlyThreePhysicalInputClasses ≡ true
exactlyThreePhysicalInputClassesIsTrue = refl

literalWilsonLoopConstructionIndependentPhysicalLeaf : Bool
literalWilsonLoopConstructionIndependentPhysicalLeaf = false

literalEuclideanTimeSemanticsIndependentPhysicalLeaf : Bool
literalEuclideanTimeSemanticsIndependentPhysicalLeaf = false

literalWilsonPresentationIndependentPhysicalLeaf : Bool
literalWilsonPresentationIndependentPhysicalLeaf = false

markedSourceCovarianceIdentityIndependentPhysicalLeaf : Bool
markedSourceCovarianceIdentityIndependentPhysicalLeaf = false

covarianceLimitAlgebraIndependentPhysicalLeaf : Bool
covarianceLimitAlgebraIndependentPhysicalLeaf = false

integerToRealSeparationIndependentPhysicalLeaf : Bool
integerToRealSeparationIndependentPhysicalLeaf = false

terminalSpectralAssemblyIndependentPhysicalLeaf : Bool
terminalSpectralAssemblyIndependentPhysicalLeaf = false

literalWilsonLoopConstructionIndependentPhysicalLeafIsFalse :
  literalWilsonLoopConstructionIndependentPhysicalLeaf ≡ false
literalWilsonLoopConstructionIndependentPhysicalLeafIsFalse = refl

literalEuclideanTimeSemanticsIndependentPhysicalLeafIsFalse :
  literalEuclideanTimeSemanticsIndependentPhysicalLeaf ≡ false
literalEuclideanTimeSemanticsIndependentPhysicalLeafIsFalse = refl

literalWilsonPresentationIndependentPhysicalLeafIsFalse :
  literalWilsonPresentationIndependentPhysicalLeaf ≡ false
literalWilsonPresentationIndependentPhysicalLeafIsFalse = refl

markedSourceCovarianceIdentityIndependentPhysicalLeafIsFalse :
  markedSourceCovarianceIdentityIndependentPhysicalLeaf ≡ false
markedSourceCovarianceIdentityIndependentPhysicalLeafIsFalse = refl

covarianceLimitAlgebraIndependentPhysicalLeafIsFalse :
  covarianceLimitAlgebraIndependentPhysicalLeaf ≡ false
covarianceLimitAlgebraIndependentPhysicalLeafIsFalse = refl

integerToRealSeparationIndependentPhysicalLeafIsFalse :
  integerToRealSeparationIndependentPhysicalLeaf ≡ false
integerToRealSeparationIndependentPhysicalLeafIsFalse = refl

terminalSpectralAssemblyIndependentPhysicalLeafIsFalse :
  terminalSpectralAssemblyIndependentPhysicalLeaf ≡ false
terminalSpectralAssemblyIndependentPhysicalLeafIsFalse = refl

------------------------------------------------------------------------
-- The three remaining physical classes really remain open.
------------------------------------------------------------------------

finiteLiteralWilsonClusteringStillPhysical : Bool
finiteLiteralWilsonClusteringStillPhysical = true

threeLiteralWilsonExpectationLimitsStillPhysical : Bool
threeLiteralWilsonExpectationLimitsStillPhysical = true

sameOSCorrelationIdentificationStillPhysical : Bool
sameOSCorrelationIdentificationStillPhysical = true

finiteLiteralWilsonClusteringStillPhysicalIsTrue :
  finiteLiteralWilsonClusteringStillPhysical ≡ true
finiteLiteralWilsonClusteringStillPhysicalIsTrue = refl

threeLiteralWilsonExpectationLimitsStillPhysicalIsTrue :
  threeLiteralWilsonExpectationLimitsStillPhysical ≡ true
threeLiteralWilsonExpectationLimitsStillPhysicalIsTrue = refl

sameOSCorrelationIdentificationStillPhysicalIsTrue :
  sameOSCorrelationIdentificationStillPhysical ≡ true
sameOSCorrelationIdentificationStillPhysicalIsTrue = refl


------------------------------------------------------------------------
-- 2026-09-19 theorem-proof reduction of the three Lean hypotheses.
--
-- Important distinction:
--
--   * the Lean terminal theorem still has three displayed hypothesis classes;
--   * those classes are no longer three independent Agda physical theorems.
--
-- P1 is compiler output from R320 plus the same-carrier Wilson/T5 presentation.
-- P2's three expectation limits are compiler output from that same Wilson
-- presentation and PhysicalMeasureConvergenceData.
-- P3's continuum covariance = spectrum-correlation equality is definitional in
-- R281; the physical residue is only that this R281 spectrum is the spectrum of
-- the actual OS-reconstructed Hamiltonian.
------------------------------------------------------------------------

p1NeedsNewClusteringAnalysisAfterR320 : Bool
p1NeedsNewClusteringAnalysisAfterR320 =
  P1.newFiniteClusteringInequalityRequiredAfterR320

p1NeedsNewClusteringAnalysisAfterR320IsFalse :
  p1NeedsNewClusteringAnalysisAfterR320 ≡ false
p1NeedsNewClusteringAnalysisAfterR320IsFalse =
  P1.newFiniteClusteringInequalityRequiredAfterR320IsFalse

p2ThreeLimitsIndependentPhysicalTheorems : Bool
p2ThreeLimitsIndependentPhysicalTheorems =
  P2.threeExpectationLimitsIndependentPhysicalLeaves

p2ThreeLimitsIndependentPhysicalTheoremsIsFalse :
  p2ThreeLimitsIndependentPhysicalTheorems ≡ false
p2ThreeLimitsIndependentPhysicalTheoremsIsFalse =
  P2.threeExpectationLimitsIndependentPhysicalLeavesIsFalse

p3PostHocCovarianceCorrelationIdentityStillPhysical : Bool
p3PostHocCovarianceCorrelationIdentityStillPhysical =
  P3.postHocCorrelationIdentityStillPhysical

p3PostHocCovarianceCorrelationIdentityStillPhysicalIsFalse :
  p3PostHocCovarianceCorrelationIdentityStillPhysical ≡ false
p3PostHocCovarianceCorrelationIdentityStillPhysicalIsFalse =
  P3.postHocCorrelationIdentityStillPhysicalIsFalse

p3SameReconstructedHamiltonianSpectrumStillPhysical : Bool
p3SameReconstructedHamiltonianSpectrumStillPhysical =
  P3.sameReconstructedHamiltonianSpectrumStillPhysical

p3SameReconstructedHamiltonianSpectrumStillPhysicalIsTrue :
  p3SameReconstructedHamiltonianSpectrumStillPhysical ≡ true
p3SameReconstructedHamiltonianSpectrumStillPhysicalIsTrue =
  P3.sameReconstructedHamiltonianSpectrumStillPhysicalIsTrue

threeLeanHypothesisClassesAreThreeIndependentPhysicalTheorems : Bool
threeLeanHypothesisClassesAreThreeIndependentPhysicalTheorems = false

threeLeanHypothesisClassesAreThreeIndependentPhysicalTheoremsIsFalse :
  threeLeanHypothesisClassesAreThreeIndependentPhysicalTheorems ≡ false
threeLeanHypothesisClassesAreThreeIndependentPhysicalTheoremsIsFalse = refl

routeSIndependentPhysicalPaymentsAfterAgdaReduction : Bool
routeSIndependentPhysicalPaymentsAfterAgdaReduction = true

routeSIndependentPhysicalPaymentsAfterAgdaReductionIsTrue :
  routeSIndependentPhysicalPaymentsAfterAgdaReduction ≡ true
routeSIndependentPhysicalPaymentsAfterAgdaReductionIsTrue = refl


------------------------------------------------------------------------
-- S2 canonical-carrier reduction.
------------------------------------------------------------------------

s2DecodeWilsonProductEqualityIndependent : Bool
s2DecodeWilsonProductEqualityIndependent =
  S2Product.independentDecodeToWilsonProductEqualityRequired

s2DecodeWilsonProductEqualityIndependentIsFalse :
  s2DecodeWilsonProductEqualityIndependent ≡ false
s2DecodeWilsonProductEqualityIndependentIsFalse =
  S2Product.independentDecodeToWilsonProductEqualityRequiredIsFalse

s2TranslatedWilsonProductEqualityIndependent : Bool
s2TranslatedWilsonProductEqualityIndependent =
  S2Product.independentTranslatedWilsonProductEqualityRequired

s2TranslatedWilsonProductEqualityIndependentIsFalse :
  s2TranslatedWilsonProductEqualityIndependent ≡ false
s2TranslatedWilsonProductEqualityIndependentIsFalse =
  S2Product.independentTranslatedWilsonProductEqualityRequiredIsFalse

s2WilsonT5MultiplicationWeldIndependent : Bool
s2WilsonT5MultiplicationWeldIndependent =
  S2.independentWilsonT5MultiplicationWeldRequired

s2WilsonT5MultiplicationWeldIndependentIsFalse :
  s2WilsonT5MultiplicationWeldIndependent ≡ false
s2WilsonT5MultiplicationWeldIndependentIsFalse =
  S2.independentWilsonT5MultiplicationWeldRequiredIsFalse

s2WilsonBoundPredicateWeldIndependent : Bool
s2WilsonBoundPredicateWeldIndependent =
  S2.independentWilsonBoundPredicateWeldRequired

s2WilsonBoundPredicateWeldIndependentIsFalse :
  s2WilsonBoundPredicateWeldIndependent ≡ false
s2WilsonBoundPredicateWeldIndependentIsFalse =
  S2.independentWilsonBoundPredicateWeldRequiredIsFalse

s2LiteralLoopBoundednessStillPhysical : Bool
s2LiteralLoopBoundednessStillPhysical = S2.literalLoopBoundednessStillPhysical

s2LiteralLoopBoundednessStillPhysicalIsTrue :
  s2LiteralLoopBoundednessStillPhysical ≡ true
s2LiteralLoopBoundednessStillPhysicalIsTrue =
  S2.literalLoopBoundednessStillPhysicalIsTrue

s2BoundedMultiplicationClosureStillPhysical : Bool
s2BoundedMultiplicationClosureStillPhysical =
  S2.boundedObservableMultiplicationClosureStillPhysical

s2BoundedMultiplicationClosureStillPhysicalIsTrue :
  s2BoundedMultiplicationClosureStillPhysical ≡ true
s2BoundedMultiplicationClosureStillPhysicalIsTrue =
  S2.boundedObservableMultiplicationClosureStillPhysicalIsTrue

s2IdentityBoundednessStillPhysical : Bool
s2IdentityBoundednessStillPhysical = S2.identityObservableBoundednessStillPhysical

s2IdentityBoundednessStillPhysicalIsTrue :
  s2IdentityBoundednessStillPhysical ≡ true
s2IdentityBoundednessStillPhysicalIsTrue =
  S2.identityObservableBoundednessStillPhysicalIsTrue

------------------------------------------------------------------------
-- Cross-prover authority boundary.
------------------------------------------------------------------------

leanTerminalCompilerKernelRevalidated : Bool
leanTerminalCompilerKernelRevalidated =
  LeanRouteS.routeSLeanKernelRevalidatedAtSuppliedProject

leanTerminalCompilerKernelRevalidatedIsTrue :
  leanTerminalCompilerKernelRevalidated ≡ true
leanTerminalCompilerKernelRevalidatedIsTrue =
  LeanRouteS.routeSLeanKernelRevalidatedAtSuppliedProjectIsTrue

agdaParityForTerminalLeanTheoremConstructedHere : Bool
agdaParityForTerminalLeanTheoremConstructedHere = false

agdaParityForTerminalLeanTheoremConstructedHereIsFalse :
  agdaParityForTerminalLeanTheoremConstructedHere ≡ false
agdaParityForTerminalLeanTheoremConstructedHereIsFalse = refl

threePhysicalInputsAreAutomaticallyInhabited : Bool
threePhysicalInputsAreAutomaticallyInhabited = false

threePhysicalInputsAreAutomaticallyInhabitedIsFalse :
  threePhysicalInputsAreAutomaticallyInhabited ≡ false
threePhysicalInputsAreAutomaticallyInhabitedIsFalse = refl

literalWilsonRouteSCompilerLevel : ProofLevel
literalWilsonRouteSCompilerLevel = standardImported

physicalThreeInputBoundaryLevel : ProofLevel
physicalThreeInputBoundaryLevel = conditional

clayPromotion : Bool
clayPromotion = false

clayPromotionIsFalse : clayPromotion ≡ false
clayPromotionIsFalse = refl
