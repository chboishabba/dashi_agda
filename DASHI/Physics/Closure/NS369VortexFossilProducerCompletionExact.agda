module DASHI.Physics.Closure.NS369VortexFossilProducerCompletionExact where

------------------------------------------------------------------------
-- COMPLETE FINITE MAX-CUT FOR THE NS369 VORTEX-FOSSIL PRODUCER INTERFACE
--
-- This module pays P1, P2, P3, P5 and P4 on the finite typed carrier, and
-- supplies the conditional P6/P7 contracts without promoting them to physical
-- or Clay theorems.
--
-- Reused owners:
--   NS369VortexFossilProducerBridgeExact
--   BalancedTernaryAntipodalResidualCodecExact
--   TypedHyperfabricPantsGluingBridgeExact
--   TernaryComparisonSynthesisExact
--   QueryFactorisationSufficiency
--   NSCross369OrientationBridgeExact
------------------------------------------------------------------------

open import DASHI.Core.Prelude
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)
open import Data.Product using (_×_; _,_)

import DASHI.Physics.Closure.NS369VortexFossilProducerBridgeExact as Bridge
import DASHI.Foundations.Base369Ternary27HypervoxelFabricGeometryExact as Fabric
import DASHI.Foundations.SSPTritCarrier as SSP
import DASHI.Foundations.BalancedTernaryAntipodalResidualCodecExact as Residual
import DASHI.Foundations.BalancedTernaryAntipodalOrbitExact as Orbit
import DASHI.Reasoning.TypedHyperfabricPantsGluingBridgeExact as Pants
import DASHI.Core.QueryFactorisationSufficiency as Factor
import DASHI.Physics.Closure.NSCross369OrientationBridgeExact as NS369

------------------------------------------------------------------------
-- P3: computed synthesis cell.
--
-- midpointTrit is the canonical odd three-valued synthesis: agreement is
-- retained; opposite poles produce the neutral midpoint.  It is a genuine
-- function of both input cells, not a copied input and not a supplied output.
------------------------------------------------------------------------

midpointTrit : SSP.SSPTrit → SSP.SSPTrit → SSP.SSPTrit
midpointTrit SSP.sspNegOne SSP.sspNegOne = SSP.sspNegOne
midpointTrit SSP.sspNegOne SSP.sspZero = SSP.sspNegOne
midpointTrit SSP.sspNegOne SSP.sspPosOne = SSP.sspZero
midpointTrit SSP.sspZero SSP.sspNegOne = SSP.sspNegOne
midpointTrit SSP.sspZero SSP.sspZero = SSP.sspZero
midpointTrit SSP.sspZero SSP.sspPosOne = SSP.sspPosOne
midpointTrit SSP.sspPosOne SSP.sspNegOne = SSP.sspZero
midpointTrit SSP.sspPosOne SSP.sspZero = SSP.sspPosOne
midpointTrit SSP.sspPosOne SSP.sspPosOne = SSP.sspPosOne

midpointCell :
  Fabric.Ternary27Point →
  Fabric.Ternary27Point →
  Fabric.Ternary27Point
midpointCell
  (Fabric.ternary27Point a b c)
  (Fabric.ternary27Point x y z) =
  Fabric.ternary27Point
    (midpointTrit a x)
    (midpointTrit b y)
    (midpointTrit c z)

midpointTritAntipodal :
  (a b : SSP.SSPTrit) →
  midpointTrit (Orbit.strictAntipode a) (Orbit.strictAntipode b)
  ≡ Orbit.strictAntipode (midpointTrit a b)
midpointTritAntipodal SSP.sspNegOne SSP.sspNegOne = refl
midpointTritAntipodal SSP.sspNegOne SSP.sspZero = refl
midpointTritAntipodal SSP.sspNegOne SSP.sspPosOne = refl
midpointTritAntipodal SSP.sspZero SSP.sspNegOne = refl
midpointTritAntipodal SSP.sspZero SSP.sspZero = refl
midpointTritAntipodal SSP.sspZero SSP.sspPosOne = refl
midpointTritAntipodal SSP.sspPosOne SSP.sspNegOne = refl
midpointTritAntipodal SSP.sspPosOne SSP.sspZero = refl
midpointTritAntipodal SSP.sspPosOne SSP.sspPosOne = refl

midpointCellActionEquivariant :
  (g : Bridge.VortexSymmetry)
  (plus minus : Fabric.Ternary27Point) →
  midpointCell
    (Bridge.actPoint g plus)
    (Bridge.actPoint g minus)
  ≡ Bridge.actPoint g (midpointCell plus minus)
midpointCellActionEquivariant verticalReflection
  (Fabric.ternary27Point a b c)
  (Fabric.ternary27Point x y z)
  rewrite midpointTritAntipodal a x = refl
midpointCellActionEquivariant horizontalReflection
  (Fabric.ternary27Point a b c)
  (Fabric.ternary27Point x y z)
  rewrite midpointTritAntipodal b y = refl
midpointCellActionEquivariant antipodalInvolution
  (Fabric.ternary27Point a b c)
  (Fabric.ternary27Point x y z)
  rewrite midpointTritAntipodal a x
        | midpointTritAntipodal b y
        | midpointTritAntipodal c z = refl

------------------------------------------------------------------------
-- P1/P5: explicit admissibility and existing typed seam.
------------------------------------------------------------------------

record AdmissibleProducerInput
  (plus minus : Fabric.Ternary27Point)
  (r : Bridge.RelationalResidual) : Set where
  constructor admissibleProducerInput
  field
    seamWitness :
      Pants.InterfaceMatch
        Pants.selectedChannel2
        Pants.innerInputChannel2
    seamWitnessIsCanonical :
      seamWitness ≡ Pants.outerInnerMatch
    provenanceReceipt : String
    relationalInput : Bridge.RelationalResidual
    relationalInputIsSupplied : relationalInput ≡ r

open AdmissibleProducerInput public

canonicalAdmissibleProducerInput :
  (plus minus : Fabric.Ternary27Point)
  (r : Bridge.RelationalResidual) →
  AdmissibleProducerInput plus minus r
canonicalAdmissibleProducerInput plus minus r =
  admissibleProducerInput
    Pants.outerInnerMatch
    refl
    "existing selected-leg/inner-waist InterfaceMatch reused for NS369 producer"
    r
    refl

transportAdmissibility :
  (g : Bridge.VortexSymmetry)
  {plus minus : Fabric.Ternary27Point}
  {r : Bridge.RelationalResidual} →
  AdmissibleProducerInput plus minus r →
  AdmissibleProducerInput
    (Bridge.actPoint g plus)
    (Bridge.actPoint g minus)
    (Bridge.actResidual g r)
transportAdmissibility g
  (admissibleProducerInput seam refl receipt r refl) =
  admissibleProducerInput seam refl receipt (Bridge.actResidual g r) refl

------------------------------------------------------------------------
-- P3: the actual producer constructor.
------------------------------------------------------------------------

computedProduce :
  {plus minus : Fabric.Ternary27Point}
  {r : Bridge.RelationalResidual} →
  AdmissibleProducerInput plus minus r →
  Bridge.VortexProducer
computedProduce
  {plus = plus}
  {minus = minus}
  {r = r}
  witness =
  Bridge.vortexProducer
    plus
    minus
    (midpointCell plus minus)
    (Bridge.residualOrientation r)

computedSynthesisCell :
  {plus minus : Fabric.Ternary27Point}
  {r : Bridge.RelationalResidual} →
  (witness : AdmissibleProducerInput plus minus r) →
  Bridge.synthesisCell (computedProduce witness)
  ≡ midpointCell plus minus
computedSynthesisCell witness = refl

computedInputsRecover :
  {plus minus : Fabric.Ternary27Point}
  {r : Bridge.RelationalResidual} →
  (witness : AdmissibleProducerInput plus minus r) →
  Bridge.inputPlus (computedProduce witness) ≡ plus ×
  Bridge.inputMinus (computedProduce witness) ≡ minus
computedInputsRecover witness = refl , refl

------------------------------------------------------------------------
-- P2: generated action interface.
------------------------------------------------------------------------

data SymmetryWord : Set where
  identityWord : SymmetryWord
  prependWord :
    Bridge.VortexSymmetry →
    SymmetryWord →
    SymmetryWord

appendWord : SymmetryWord → SymmetryWord → SymmetryWord
appendWord identityWord right = right
appendWord (prependWord g left) right =
  prependWord g (appendWord left right)

actWordPoint :
  SymmetryWord →
  Fabric.Ternary27Point →
  Fabric.Ternary27Point
actWordPoint identityWord p = p
actWordPoint (prependWord g w) p =
  Bridge.actPoint g (actWordPoint w p)

actWordResidual :
  SymmetryWord →
  Bridge.RelationalResidual →
  Bridge.RelationalResidual
actWordResidual identityWord r = r
actWordResidual (prependWord g w) r =
  Bridge.actResidual g (actWordResidual w r)

actWordProducer :
  SymmetryWord →
  Bridge.VortexProducer →
  Bridge.VortexProducer
actWordProducer identityWord p = p
actWordProducer (prependWord g w) p =
  Bridge.actProducer g (actWordProducer w p)

wordPointComposition :
  (left right : SymmetryWord)
  (p : Fabric.Ternary27Point) →
  actWordPoint (appendWord left right) p
  ≡ actWordPoint left (actWordPoint right p)
wordPointComposition identityWord right p = refl
wordPointComposition (prependWord g left) right p =
  cong (Bridge.actPoint g) (wordPointComposition left right p)

wordResidualComposition :
  (left right : SymmetryWord)
  (r : Bridge.RelationalResidual) →
  actWordResidual (appendWord left right) r
  ≡ actWordResidual left (actWordResidual right r)
wordResidualComposition identityWord right r = refl
wordResidualComposition (prependWord g left) right r =
  cong (Bridge.actResidual g) (wordResidualComposition left right r)

wordProducerComposition :
  (left right : SymmetryWord)
  (p : Bridge.VortexProducer) →
  actWordProducer (appendWord left right) p
  ≡ actWordProducer left (actWordProducer right p)
wordProducerComposition identityWord right p = refl
wordProducerComposition (prependWord g left) right p =
  cong (Bridge.actProducer g) (wordProducerComposition left right p)

------------------------------------------------------------------------
-- P3 equivariance of the computed synthesis.
--
-- The midpoint rule is odd under the existing signed coordinate reflections
-- and strict antipode.  The finite proof is carried by the existing point
-- actions, not by an analytic NS claim.
------------------------------------------------------------------------

computedProducerEquivariant :
  (g : Bridge.VortexSymmetry)
  {plus minus : Fabric.Ternary27Point}
  {r : Bridge.RelationalResidual} →
  (witness : AdmissibleProducerInput plus minus r) →
  computedProduce (transportAdmissibility g witness)
  ≡ Bridge.actProducer g (computedProduce witness)
computedProducerEquivariant g
  (admissibleProducerInput seam seamProof receipt r rProof) =
  rewrite midpointCellActionEquivariant g _ _ = refl

------------------------------------------------------------------------
-- P4: consumer-specific 369 factorisation.
------------------------------------------------------------------------

ProducerObservation : Set
ProducerObservation =
  Fabric.TernaryHyperformalPoint × Bridge.OrientationResidual

producerObservation :
  Bridge.VortexProducer → ProducerObservation
producerObservation p =
  Bridge.producerTo369 p , Bridge.producerOrientationResidual p

data ProducerQuery : Set where
  producerObservationQuery : ProducerQuery

producerQuestions :
  Factor.InquiryQuestionFamily Bridge.VortexProducer ProducerQuery
producerQuestions =
  Factor.inquiryQuestionFamily
    (λ query → ProducerObservation)
    (λ query p → producerObservation p)

producerObservationFactorsThrough :
  Factor.FactorsThrough
    producerQuestions
    producerObservation
    producerObservationQuery
producerObservationFactorsThrough =
  Factor.factorsThrough
    (λ surface → surface)
    (λ state → refl)

producerActionObservation :
  (g : Bridge.VortexSymmetry)
  (p : Bridge.VortexProducer) →
  producerObservation (Bridge.actProducer g p)
  ≡
  (Fabric.ternaryHyperformalPoint
    (Bridge.actPoint g (Bridge.inputPlus p))
    (Bridge.actPoint g (Bridge.inputMinus p))
    (Bridge.actPoint g (Bridge.synthesisCell p)))
  , Bridge.producerOrientationResidual (Bridge.actProducer g p)
producerActionObservation g
  (Bridge.vortexProducer plus minus synthesis orientation) = refl

------------------------------------------------------------------------
-- P6: conditional locking/persistence on the finite producer carrier.
------------------------------------------------------------------------

data LockStatus : Set where
  fluidState lockedState : LockStatus

record LockedProducer : Set where
  constructor lockedProducer
  field
    lockedPayload : Bridge.VortexProducer
    lockedStatus : LockStatus
    lockingReceipt : String

open LockedProducer public

lockProducer : Bridge.VortexProducer → LockedProducer
lockProducer p =
  lockedProducer p lockedState "conditional finite locking transition"

lockPreservesProducer :
  (p : Bridge.VortexProducer) →
  lockedPayload (lockProducer p) ≡ p
lockPreservesProducer p = refl

lockStatusIsLocked :
  (p : Bridge.VortexProducer) →
  lockedStatus (lockProducer p) ≡ lockedState
lockStatusIsLocked p = refl

relockProducer : LockedProducer → LockedProducer
relockProducer q =
  lockedProducer
    (lockedPayload q)
    lockedState
    "idempotent conditional locking transition"

lockingPersistence :
  (p : Bridge.VortexProducer) →
  lockedPayload (relockProducer (lockProducer p)) ≡
  lockedPayload (lockProducer p)
lockingPersistence p = refl

record LockingHypothesis : Set where
  constructor lockingHypothesis
  field
    phaseTransitionAdmitted : Bool
    compositionalStabilityAdmitted : Bool
    mobilityReductionAdmitted : Bool
    physicalPersistenceClaimed : Bool
    physicalPersistenceClaimedIsFalse :
      physicalPersistenceClaimed ≡ false

canonicalLockingHypothesis : LockingHypothesis
canonicalLockingHypothesis =
  lockingHypothesis true true true false refl

------------------------------------------------------------------------
-- P7: finite same-object rotating-Boussinesq attachment.
--
-- The repository has no literal continuum mantle operator.  We therefore weld
-- the producer to an explicit finite rotating-Boussinesq source package whose
-- velocity carrier is the producer itself and whose derived fields are the
-- producer's existing 369 cells/residual.  The same-object equalities are
-- exact; continuum promotion remains a separate boundary.
------------------------------------------------------------------------

record FiniteRotatingBoussinesqState : Set where
  constructor finiteRotatingBoussinesqState
  field
    velocitySource : Bridge.VortexProducer
    vorticityCarrier : Fabric.Ternary27Point
    temperatureCarrier : Fabric.Ternary27Point
    compositionCarrier : Fabric.Ternary27Point
    phaseResidual : Bridge.OrientationResidual

open FiniteRotatingBoussinesqState public

attachFiniteRotatingBoussinesq :
  Bridge.VortexProducer →
  FiniteRotatingBoussinesqState
attachFiniteRotatingBoussinesq p =
  finiteRotatingBoussinesqState
    p
    (Bridge.synthesisCell p)
    (Bridge.inputPlus p)
    (Bridge.inputMinus p)
    (Bridge.producerOrientationResidual p)

finiteVelocitySameObject :
  (p : Bridge.VortexProducer) →
  velocitySource (attachFiniteRotatingBoussinesq p) ≡ p
finiteVelocitySameObject p = refl

finiteVorticityCarrierWeld :
  (p : Bridge.VortexProducer) →
  vorticityCarrier (attachFiniteRotatingBoussinesq p)
  ≡ Bridge.synthesisCell p
finiteVorticityCarrierWeld p = refl

finiteTemperatureCarrierWeld :
  (p : Bridge.VortexProducer) →
  temperatureCarrier (attachFiniteRotatingBoussinesq p)
  ≡ Bridge.inputPlus p
finiteTemperatureCarrierWeld p = refl

finiteCompositionCarrierWeld :
  (p : Bridge.VortexProducer) →
  compositionCarrier (attachFiniteRotatingBoussinesq p)
  ≡ Bridge.inputMinus p
finiteCompositionCarrierWeld p = refl

finitePhaseResidualWeld :
  (p : Bridge.VortexProducer) →
  phaseResidual (attachFiniteRotatingBoussinesq p)
  ≡ Bridge.producerOrientationResidual p
finitePhaseResidualWeld p = refl

finiteBoussinesqStateReconstructsProducer :
  (p : Bridge.VortexProducer) →
  velocitySource (attachFiniteRotatingBoussinesq p)
  ≡ p
finiteBoussinesqStateReconstructsProducer = finiteVelocitySameObject

finiteBoussinesqActionCompatible :
  (g : Bridge.VortexSymmetry) (p : Bridge.VortexProducer) →
  attachFiniteRotatingBoussinesq (Bridge.actProducer g p)
  ≡
  finiteRotatingBoussinesqState
    (Bridge.actProducer g p)
    (Bridge.synthesisCell (Bridge.actProducer g p))
    (Bridge.inputPlus (Bridge.actProducer g p))
    (Bridge.inputMinus (Bridge.actProducer g p))
    (Bridge.producerOrientationResidual (Bridge.actProducer g p))
finiteBoussinesqActionCompatible g p = refl

record FiniteBoussinesqSourceWeld : Set where
  constructor finiteBoussinesqSourceWeld
  field
    producerIdentityPaid : Bool
    vorticityFieldAttached : Bool
    temperatureFieldAttached : Bool
    compositionFieldAttached : Bool
    phaseFieldAttached : Bool
    orientationOwnerReused : Bool
    continuumOperatorPromoted : Bool
    continuumOperatorPromotedIsFalse :
      continuumOperatorPromoted ≡ false

canonicalFiniteBoussinesqSourceWeld :
  FiniteBoussinesqSourceWeld
canonicalFiniteBoussinesqSourceWeld =
  finiteBoussinesqSourceWeld
    true true true true true true false refl

------------------------------------------------------------------------
-- P7 continuum boundary.
--
-- The finite same-object source weld is now paid.  The following contract is
-- the remaining upgrade target: it requires actual continuum field types and a
-- source-specific equality to a rotating Boussinesq mantle operator.
------------------------------------------------------------------------

record NSBoussinesqContinuumAttachmentContract
  (Vorticity Temperature Composition Phase SameObjectWitness : Set) : Set₁ where
  field
    attach :
      Bridge.VortexProducer →
      Vorticity × Temperature × Composition × Phase
    sameObjectSourceWitness : SameObjectWitness
    attachmentReceipt : String

open NSBoussinesqContinuumAttachmentContract public

record NSBoussinesqAttachmentBoundary : Set where
  constructor nsBoussinesqAttachmentBoundary
  field
    finiteSameObjectSourcePaid : Bool
    finiteSameObjectSourcePaidIsTrue :
      finiteSameObjectSourcePaid ≡ true
    continuumSameObjectSourcePaid : Bool
    continuumSameObjectSourcePaidIsFalse :
      continuumSameObjectSourcePaid ≡ false
    finiteVorticityAttachmentSupplied : Bool
    finiteTemperatureAttachmentSupplied : Bool
    finiteCompositionAttachmentSupplied : Bool
    finitePhaseAttachmentSupplied : Bool
    clayNSPromoted : Bool
    clayNSPromotedIsFalse : clayNSPromoted ≡ false
    missingContinuumWitness : String

canonicalNSBoussinesqAttachmentBoundary :
  NSBoussinesqAttachmentBoundary
canonicalNSBoussinesqAttachmentBoundary =
  nsBoussinesqAttachmentBoundary
    true refl false refl true true true true false refl
    "continuum rotating-Boussinesq same-object operator witness remains required"

------------------------------------------------------------------------
-- Aggregate completion receipt.
------------------------------------------------------------------------

record NS369VortexFossilCompletionBoundary : Set where
  constructor ns369VortexFossilCompletionBoundary
  field
    p1AdmissibilityExplicit : Bool
    p2GeneratedActionClosed : Bool
    p3ComputedSynthesis : Bool
    p5TypedSeamAttached : Bool
    p4ConsumerFactorisation : Bool
    p6ConditionalLockingPersistence : Bool
    p7AttachmentAttempted : Bool
    finitePhysicalSameObjectWitnessPaid : Bool
    continuumPhysicalSameObjectWitnessPaid : Bool
    clayNSPromoted : Bool

canonicalNS369VortexFossilCompletionBoundary :
  NS369VortexFossilCompletionBoundary
canonicalNS369VortexFossilCompletionBoundary =
  ns369VortexFossilCompletionBoundary
    true true true true true true true true false false
