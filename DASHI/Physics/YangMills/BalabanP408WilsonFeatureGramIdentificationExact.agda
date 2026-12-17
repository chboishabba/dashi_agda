{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanP408WilsonFeatureGramIdentificationExact where

------------------------------------------------------------------------
-- P.408 WILSON / FEATURE-GRAM IDENTIFICATION
--
-- Primary sources:
--
-- * R. Penrose, "A Generalized Inverse for Matrices", Proceedings of the
--   Cambridge Philosophical Society 51 (1955), 406--413.
--   DOI: 10.1017/S0305004100030401.
-- * K. G. Wilson, "Confinement of Quarks", Physical Review D 10 (1974),
--   2445--2459. DOI: 10.1103/PhysRevD.10.2445.
-- * T. Bałaban, "Propagators for Lattice Gauge Theories in a Background
--   Field", Communications in Mathematical Physics 99 (1985), 389--434.
--   DOI: 10.1007/BF01240355.
--
-- DASHI contribution:
--
-- This is the exact finite carrier bridge needed by the P.408 same-object
-- weld.  If the literal feature response is m = L h, C = L L*, and the
-- Wilson tangent h lies in im(L*), then the Moore--Penrose cost
--
--                 m* C+ m
--
-- is exactly the Wilson tangent quadratic ||h||^2.  The proof uses the
-- existing KKT pseudoinverse action law and the existing constraint-image
-- energy identity; it does not identify an arbitrary feature Gram with a
-- Wilson Hessian by notation.
--
-- The remaining physical work is now sharply localized: instantiate the
-- abstract constraint carrier with the actual moving P.408 feature map,
-- prove its metric is the literal Wilson/KKT metric, and prove the selected
-- Wilson tangent is in the adjoint range on the same witness.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.Nat using (Nat)
open import Data.Rational.Base using
  (ℚ; 0ℚ; _+_; _-_; _*_; _≤_; _<_; NonNegative; nonNegative)
import Data.Rational.Properties as ℚP
open import Relation.Binary.PropositionalEquality using (cong; sym; trans)

open import DASHI.Physics.YangMills.CompactLieProofLevel
import DASHI.Physics.YangMills.BalabanP33FiniteKKTAdmissibleProjectorExact as KKT
import DASHI.Physics.YangMills.BalabanP33FiniteKKTPseudoinverseProjectorExact as Pseudo
import DASHI.Physics.YangMills.BalabanFiniteRectangularRationalExact as Rect
import DASHI.Physics.YangMills.BalabanKKTConstraintImageEnergyContractionExact as Image
import DASHI.Physics.YangMills.BalabanKKTGramPseudoinversePositiveExact as Positive
import DASHI.Physics.YangMills.BalabanSelectedVariationKKTMultiplierExact as Stationary
import DASHI.Physics.YangMills.BalabanP33PhysicalSU2FiniteCoordinatesExact as Coordinates
import DASHI.Physics.YangMills.BalabanP33PhysicalSU2MatrixCoercivityExact as WilsonMatrix
import DASHI.Physics.YangMills.BalabanP33RationalQuaternionWilsonSecondVariationExact as Q
import DASHI.Physics.YangMills.BalabanP33PhysicalRationalWilsonPlaquetteJetExact as Physical
import DASHI.Physics.YangMills.BalabanP33PhysicalPlaquetteFirstVariationExact as First
import DASHI.Physics.YangMills.BalabanP33Path4SignedRemainderCoercivityExact as P33
import DASHI.Physics.YangMills.BalabanP33NonorthogonalPhysicalFrameExact as Frame
import DASHI.Physics.YangMills.BalabanP33LiteralWilsonFPHaarFourthJetExact as P33Bridge
import DASHI.Physics.YangMills.YMClayP408PhysicalSameWitnessBidiExact as PhysicalBidi
import DASHI.Physics.YangMills.BalabanP408WilsonSignedCurlReserveExact as SignedCurl
import DASHI.Physics.YangMills.BalabanP408PhysicalWilsonReserveReductionExact as Reserve
import DASHI.Physics.YangMills.BalabanP408WilsonBackgroundCurlDecompositionExact as BackgroundCurl
import DASHI.Physics.YangMills.YMClayP408SameWitnessGramCertificateExact as Same
import DASHI.Physics.YangMills.BalabanPath4SU2LiteralPlaquetteLiftExact as Curl
import DASHI.Physics.YangMills.BalabanP33PhysicalCovariantPlaquetteCurlExact as Covariant

record WilsonFeatureGramCalibration (Multiplier : Set) : Set₁ where
  field
    pseudoData : Pseudo.FiniteKKTPseudoinverseData Multiplier

    -- The actual P.408 transfer-feature matrix must be named explicitly.  The
    -- equality below is the carrier identification; it is not inferred from
    -- a shared type or from the scalar cost theorem.
    transferFeatureMatrix :
      Rect.RectangularMatrix Multiplier KKT.State
    transferFeatureMatrixIsKKT :
      transferFeatureMatrix ≡ Pseudo.constraintMatrix pseudoData

    tangent : KKT.StateVector
    tangentInAdjointRange : Pseudo.AdjointRange pseudoData tangent

    -- The KKT response is not allowed to stand in for the physical seam
    -- insertion by notation.  The literal marked response is exposed and
    -- must be proved pointwise equal on this same witness.
    literalSeamResponse : Pseudo.MultiplierVector Multiplier
    featureResponseIsLiteralSeam :
      Pseudo.constraintApply pseudoData tangent ≡ literalSeamResponse

    physicalWilsonQuadratic : ℚ
    physicalWilsonQuadraticIsTangentNorm :
      physicalWilsonQuadratic ≡ KKT.stateNormSq tangent

open WilsonFeatureGramCalibration public

------------------------------------------------------------------------
-- Existing physical-frame adapter.
------------------------------------------------------------------------

-- `NonorthogonalPhysicalFrame` is the repository's concrete route for an
-- injective physical feature frame with an exact rational Gram inverse.  Its
-- KKT constraint matrix is the transpose of the frame matrix.  This adapter
-- fixes that orientation once, rather than making every P.408 producer
-- repeat it informally.
record PhysicalWilsonFrameWitness (Multiplier : Set) : Set₁ where
  field
    frame : Frame.NonorthogonalPhysicalFrame Multiplier
    tangent : KKT.StateVector
    tangentInAdjointRange :
      Pseudo.AdjointRange
        (Pseudo.fullInverseToPseudoinverse
          (Frame.frameConstraintData frame))
        tangent
    literalSeamResponse : Pseudo.MultiplierVector Multiplier
    featureResponseIsLiteralSeam :
      Pseudo.constraintApply
        (Pseudo.fullInverseToPseudoinverse
          (Frame.frameConstraintData frame)) tangent
      ≡ literalSeamResponse
    physicalWilsonQuadratic : ℚ
    physicalWilsonQuadraticIsTangentNorm :
      physicalWilsonQuadratic ≡ KKT.stateNormSq tangent

open PhysicalWilsonFrameWitness public

------------------------------------------------------------------------
-- Canonical physical source-coordinate map.
------------------------------------------------------------------------
--
-- The P.33 KKT state carrier is not an abstract duplicate of the physical
-- finite field: `KKT.State` is literally `PhysicalSU2Coordinate4`.  Therefore
-- the only sound physical-to-source map at this boundary is the existing
-- coordinate encoding.  Exposing it here makes the BIDI square explicit and
-- prevents a later producer from introducing a second, scalar-only tangent
-- adapter.

physicalTangentToP408State :
  Coordinates.PhysicalSU2BondField4 → KKT.StateVector
physicalTangentToP408State = Coordinates.encodePhysicalSU2

p408StateToPhysicalTangent :
  KKT.StateVector → Coordinates.PhysicalSU2BondField4
p408StateToPhysicalTangent = Coordinates.decodePhysicalSU2

physicalTangentToP408StateRoundTrip :
  ∀ tangent coordinate bond →
  p408StateToPhysicalTangent
    (physicalTangentToP408State tangent)
    coordinate bond
  ≡ tangent coordinate bond
physicalTangentToP408StateRoundTrip tangent coordinate bond =
  Coordinates.decodeAfterEncodePointwise tangent coordinate bond

p408StateToPhysicalTangentRoundTrip :
  ∀ state coordinate →
  physicalTangentToP408State
    (p408StateToPhysicalTangent state)
    coordinate
  ≡ state coordinate
p408StateToPhysicalTangentRoundTrip state coordinate =
  Coordinates.encodeAfterDecodePointwise state coordinate

physicalTangentNormIsP408StateNorm :
  ∀ tangent →
  KKT.stateNormSq (physicalTangentToP408State tangent)
  ≡ Coordinates.physicalSU2BondNormSq tangent
physicalTangentNormIsP408StateNorm tangent =
  trans
    refl
    (Coordinates.encodePhysicalSU2NormSqExact tangent)

physicalSourceCoordinateMapLevel : ProofLevel
physicalSourceCoordinateMapLevel = machineChecked

------------------------------------------------------------------------
-- Existing physical original-Wilson tangent source owner.
------------------------------------------------------------------------
--
-- The P.408 surface does not manufacture a second tangent observable.  The
-- P.33 covariant-plaquette owner already supplies the original Wilson
-- product-rule insertion and proves its right-trivialized covariant-curl
-- identity.  Re-exporting that exact owner here makes the forward BIDI edge
-- visible at the P.408 boundary while retaining the distinction between the
-- finite source map and the still-open transfer/Gram identification.

physicalOriginalWilsonTangentInsertion :
  Physical.RationalSU2Background4 →
  Coordinates.PhysicalSU2BondField4 →
  Physical.Plaquette4 →
  Q.RationalQuaternion
physicalOriginalWilsonTangentInsertion =
  Covariant.physicalPlaquetteFirstVariationRaw

physicalOriginalWilsonTangentInsertionIsCovariantCurl :
  ∀ background field plaquette →
  physicalOriginalWilsonTangentInsertion background field plaquette
    Q.*q
      (Covariant.physicalPlaquetteRightInverse background plaquette)
  ≡ Covariant.physicalCovariantPlaquetteCurl background field plaquette
physicalOriginalWilsonTangentInsertionIsCovariantCurl
    background field plaquette =
  trans
    (cong
      (λ selected → selected Q.*q
        (Covariant.physicalPlaquetteRightInverse background plaquette))
      (sym
        (Covariant.physicalFirstVariationIsRightExponentialRaw
          background field plaquette)))
    (Covariant.physicalPlaquetteFirstVariationIsCovariantCurl
      background field plaquette)

physicalOriginalWilsonTangentSourceOwnerLevel : ProofLevel
physicalOriginalWilsonTangentSourceOwnerLevel = machineChecked

physicalFrameToWilsonFeatureCalibration :
  ∀ {Multiplier : Set} →
  PhysicalWilsonFrameWitness Multiplier →
  WilsonFeatureGramCalibration Multiplier
physicalFrameToWilsonFeatureCalibration witness = record
  { pseudoData =
      Pseudo.fullInverseToPseudoinverse
        (Frame.frameConstraintData (frame witness))
  ; transferFeatureMatrix =
      Rect.transposeRectangular (Frame.frameMatrix (frame witness))
  ; transferFeatureMatrixIsKKT = refl
  ; tangent = tangent witness
  ; tangentInAdjointRange = tangentInAdjointRange witness
  ; literalSeamResponse = literalSeamResponse witness
  ; featureResponseIsLiteralSeam = featureResponseIsLiteralSeam witness
  ; physicalWilsonQuadratic = physicalWilsonQuadratic witness
  ; physicalWilsonQuadraticIsTangentNorm =
      physicalWilsonQuadraticIsTangentNorm witness
  }

-- The adjoint-range premise is already available for the selected stationary
-- covector.  Converting the full finite KKT projector to its pseudoinverse
-- presentation preserves the literal constraint matrix, so this is not a
-- second carrier or a re-normalized feature map.
selectedStationaryAdjointRange :
  ∀ {Multiplier : Set}
    (data : Stationary.SelectedKKTStationaryData Multiplier) →
  Pseudo.AdjointRange
    (Pseudo.fullInverseToPseudoinverse (Stationary.projectorData data))
    (Stationary.firstVariationCovector data)
selectedStationaryAdjointRange data = record
  { Pseudo.AdjointRange.multiplier = Stationary.kktMultiplier data
  ; Pseudo.AdjointRange.representedByAdjoint =
      Stationary.firstVariationIsConstraintAdjoint data }

featureResponse :
  ∀ {Multiplier : Set} →
  WilsonFeatureGramCalibration Multiplier →
  Pseudo.MultiplierVector Multiplier
featureResponse data =
  Pseudo.constraintApply (pseudoData data) (tangent data)

literalSeamResponseExact :
  ∀ {Multiplier : Set}
    (data : WilsonFeatureGramCalibration Multiplier) →
  featureResponse data ≡ literalSeamResponse data
literalSeamResponseExact data = featureResponseIsLiteralSeam data

------------------------------------------------------------------------
-- Canonical source-response -> KKT tangent operator.
------------------------------------------------------------------------
--
-- The finite KKT API already gives the actual operator required on the
-- source side.  For a multiplier response m, the canonical state/tangent is
--
--                 h_m = L* K† m.
--
-- This is not a new projection adapter: it is the Moore--Penrose Riesz
-- representative of the literal response in the existing P.408 Gram
-- carrier.  The response is recovered exactly when m is in im(L).  The
-- remaining physical theorem is consequently the identification of this
-- canonical tangent with the selected physical tangent, not another inverse
-- or Gram construction.

canonicalSourceTangent :
  ∀ {Multiplier : Set} →
  Pseudo.FiniteKKTPseudoinverseData Multiplier →
  Pseudo.MultiplierVector Multiplier →
  KKT.StateVector
canonicalSourceTangent pseudoData response =
  Pseudo.constraintAdjointApply pseudoData
    (Pseudo.pseudoApply pseudoData response)

canonicalSourceTangentResponseOnImage :
  ∀ {Multiplier : Set}
    (pseudoData : Pseudo.FiniteKKTPseudoinverseData Multiplier)
    (state : KKT.StateVector) →
  Pseudo.constraintApply pseudoData
      (canonicalSourceTangent pseudoData
        (Pseudo.constraintApply pseudoData state))
    ≡ Pseudo.constraintApply pseudoData state
canonicalSourceTangentResponseOnImage pseudoData state =
  funext λ row →
    Pseudo.gramPseudoFixesConstraintImage pseudoData state row

canonicalSourceTangentOnAdjointImage :
  ∀ {Multiplier : Set}
    (pseudoData : Pseudo.FiniteKKTPseudoinverseData Multiplier)
    (multiplier : Pseudo.MultiplierVector Multiplier) coordinate →
  canonicalSourceTangent pseudoData
      (Pseudo.constraintApply pseudoData
        (Pseudo.constraintAdjointApply pseudoData multiplier))
      coordinate
    ≡ Pseudo.constraintAdjointApply pseudoData multiplier coordinate
canonicalSourceTangentOnAdjointImage pseudoData multiplier coordinate =
  Pseudo.repairOfAdjointExact pseudoData multiplier coordinate

canonicalSourceTangentOnAdjointRange :
  ∀ {Multiplier : Set}
    (pseudoData : Pseudo.FiniteKKTPseudoinverseData Multiplier)
    (state : KKT.StateVector)
    (range : Pseudo.AdjointRange pseudoData state) coordinate →
  canonicalSourceTangent pseudoData
      (Pseudo.constraintApply pseudoData state) coordinate
    ≡ state coordinate
canonicalSourceTangentOnAdjointRange pseudoData state range coordinate =
  trans
    (canonicalSourceTangentOnAdjointImage
      pseudoData (Pseudo.multiplier range) coordinate)
    (sym (Pseudo.representedByAdjoint range coordinate))

selectedStationaryCanonicalSourceTangent :
  ∀ {Multiplier : Set}
    (data : Stationary.SelectedKKTStationaryData Multiplier) coordinate →
  canonicalSourceTangent
      (Pseudo.fullInverseToPseudoinverse
        (Stationary.projectorData data))
      (Pseudo.constraintApply
        (Pseudo.fullInverseToPseudoinverse
          (Stationary.projectorData data))
        (Stationary.firstVariationCovector data))
      coordinate
    ≡ Stationary.firstVariationCovector data coordinate
selectedStationaryCanonicalSourceTangent data coordinate =
  canonicalSourceTangentOnAdjointRange
    (Pseudo.fullInverseToPseudoinverse (Stationary.projectorData data))
    (Stationary.firstVariationCovector data)
    (selectedStationaryAdjointRange data)
    coordinate

canonicalSourceTangentEnergy :
  ∀ {Multiplier : Set}
    (pseudoData : Pseudo.FiniteKKTPseudoinverseData Multiplier)
    (response : Pseudo.MultiplierVector Multiplier) →
  Positive.pseudoQuadratic pseudoData response
    ≡ KKT.stateNormSq
        (canonicalSourceTangent pseudoData response)
canonicalSourceTangentEnergy pseudoData response =
  Positive.pseudoQuadraticAsAdjointNormSq pseudoData response

featureGramCost :
  ∀ {Multiplier : Set} →
  WilsonFeatureGramCalibration Multiplier → ℚ
featureGramCost data =
  Positive.pseudoQuadratic
    (pseudoData data)
    (featureResponse data)

literalSeamGramCost :
  ∀ {Multiplier : Set} →
  WilsonFeatureGramCalibration Multiplier → ℚ
literalSeamGramCost data =
  Positive.pseudoQuadratic
    (pseudoData data)
    (literalSeamResponse data)

literalSeamGramCostIsFeatureCost :
  ∀ {Multiplier : Set}
    (data : WilsonFeatureGramCalibration Multiplier) →
  literalSeamGramCost data ≡ featureGramCost data
literalSeamGramCostIsFeatureCost data =
  trans
    (cong
      (Positive.pseudoQuadratic (pseudoData data))
      (sym (literalSeamResponseExact data)))
    refl

repairEqualsTangentOnCalibration :
  ∀ {Multiplier : Set}
    (data : WilsonFeatureGramCalibration Multiplier) coordinate →
  Pseudo.constraintRepair (pseudoData data) (tangent data) coordinate
    ≡ tangent data coordinate
repairEqualsTangentOnCalibration data coordinate =
  let
    range = tangentInAdjointRange data
    repairIsAdjoint = Pseudo.repairOfAdjointExact
      (pseudoData data) (Pseudo.multiplier range) coordinate
  in
  trans repairIsAdjoint (sym (Pseudo.representedByAdjoint range coordinate))

featureGramCostIsWilsonQuadratic :
  ∀ {Multiplier : Set}
    (data : WilsonFeatureGramCalibration Multiplier) →
  featureGramCost data ≡ physicalWilsonQuadratic data
featureGramCostIsWilsonQuadratic data =
  let
    imageIdentity :
      featureGramCost data
      ≡ KKT.stateNormSq
          (Pseudo.constraintRepair (pseudoData data) (tangent data))
    imageIdentity = Image.constraintImagePseudoEnergyExact
      (pseudoData data) (tangent data)

    normIdentity :
      KKT.stateNormSq
          (Pseudo.constraintRepair (pseudoData data) (tangent data))
      ≡ KKT.stateNormSq (tangent data)
    normIdentity = KKT.stateNormPointwiseCong
      (repairEqualsTangentOnCalibration data)
  in
  trans imageIdentity
    (trans normIdentity (sym (physicalWilsonQuadraticIsTangentNorm data)))

-- This is the exact same-object identity consumed by the P.408 reduction.
-- It is intentionally a theorem over the physical calibration record, not a
-- fabricated inhabitant of that record.
sameObjectWilsonFeatureGramIdentity :
  ∀ {Multiplier : Set}
    (data : WilsonFeatureGramCalibration Multiplier) →
  featureGramCost data ≡ physicalWilsonQuadratic data
sameObjectWilsonFeatureGramIdentity = featureGramCostIsWilsonQuadratic

-- Anchor the scalar quadratic in the preceding calibration to the actual
-- physical Wilson matrix carrier.  This removes an otherwise easy-to-miss
-- loophole in which a caller could supply an unrelated rational quadratic.
record PhysicalWilsonFeatureGramCalibration (Multiplier : Set) : Set₁ where
  field
    finiteCalibration : WilsonFeatureGramCalibration Multiplier
    physicalHessian : WilsonMatrix.PhysicalSU2MatrixHessian
    physicalField : Coordinates.PhysicalSU2BondField4

    -- The KKT tangent is the feature-space/square-root image of the
    -- physical variation.  Requiring it to be the raw bond field would
    -- incorrectly force the physical Hessian to be the identity.  The
    -- correct same-object condition is equality of quadratic energies.
    tangentNormIsPhysicalHessian :
      KKT.stateNormSq (tangent (finiteCalibration))
      ≡ WilsonMatrix.physicalEnergy physicalHessian physicalField

open PhysicalWilsonFeatureGramCalibration public

------------------------------------------------------------------------
-- Canonical KKT-state -> physical bond-field realization.
------------------------------------------------------------------------
--
-- `KKT.StateVector` is the same finite coordinate carrier as
-- `PhysicalSU2Coordinate4`.  The existing coordinate module supplies the
-- inverse encoding laws, so the physical field attached to a KKT tangent is
-- not an additional witness: it is its literal decode.

canonicalKKTPhysicalField :
  ∀ {Multiplier : Set}
    (data : WilsonFeatureGramCalibration Multiplier) →
  Coordinates.PhysicalSU2BondField4
canonicalKKTPhysicalField data =
  Coordinates.decodePhysicalSU2 (tangent data)

canonicalKKTPhysicalFieldEncoding :
  ∀ {Multiplier : Set}
    (data : WilsonFeatureGramCalibration Multiplier) physicalCoordinate →
  Coordinates.encodePhysicalSU2 (canonicalKKTPhysicalField data)
      physicalCoordinate
    ≡ tangent data physicalCoordinate
canonicalKKTPhysicalFieldEncoding data physicalCoordinate =
  Coordinates.encodeAfterDecodePointwise
    (tangent data) physicalCoordinate

canonicalPhysicalWilsonFeatureGramCalibration :
  ∀ {Multiplier : Set}
    (data : WilsonFeatureGramCalibration Multiplier)
    (physicalHessian : WilsonMatrix.PhysicalSU2MatrixHessian) →
  KKT.stateNormSq (tangent data)
    ≡ WilsonMatrix.physicalEnergy physicalHessian
        (canonicalKKTPhysicalField data) →
  PhysicalWilsonFeatureGramCalibration Multiplier
canonicalPhysicalWilsonFeatureGramCalibration
    data physicalHessian tangentEnergy = record
  { finiteCalibration = data
  ; physicalHessian = physicalHessian
  ; physicalField = canonicalKKTPhysicalField data
  ; tangentNormIsPhysicalHessian = tangentEnergy
  }

physicalWilsonQuadraticEqualsHessianEnergy :
  ∀ {Multiplier : Set}
    (data : PhysicalWilsonFeatureGramCalibration Multiplier) →
  physicalWilsonQuadratic (finiteCalibration data)
  ≡ WilsonMatrix.physicalEnergy
      (physicalHessian data) (physicalField data)
physicalWilsonQuadraticEqualsHessianEnergy data =
  trans
    (physicalWilsonQuadraticIsTangentNorm (finiteCalibration data))
    (tangentNormIsPhysicalHessian data)

physicalFeatureGramCostIsWilsonHessianEnergy :
  ∀ {Multiplier : Set}
    (data : PhysicalWilsonFeatureGramCalibration Multiplier) →
  featureGramCost (finiteCalibration data)
  ≡ WilsonMatrix.physicalEnergy
      (physicalHessian data) (physicalField data)
physicalFeatureGramCostIsWilsonHessianEnergy data =
  trans
    (featureGramCostIsWilsonQuadratic (finiteCalibration data))
    (trans
      (physicalWilsonQuadraticIsTangentNorm (finiteCalibration data))
      (tangentNormIsPhysicalHessian data))

-- The existing 1/32 Wilson floor now transports through the same-object
-- feature/Hessian equality.  This is deliberately stated against the
-- physical field norm: it does not silently identify that norm with the
-- literal moving marked normalization M+epsilon.  That latter equality is
-- the remaining P.408 producer obligation.
physicalFeatureGramCostHasP33Floor :
  ∀ {Multiplier : Set}
    (data : PhysicalWilsonFeatureGramCalibration Multiplier) →
  WilsonMatrix.physicalP33Floor
    * Coordinates.physicalSU2BondNormSq (physicalField data)
  ≤ featureGramCost (finiteCalibration data)
physicalFeatureGramCostHasP33Floor data =
  ℚP.≤-trans
    (WilsonMatrix.physicalP33Floor
      (physicalHessian data)
      (physicalField data))
    (subst
      (λ value →
        value ≤ featureGramCost (finiteCalibration data))
      (sym (physicalFeatureGramCostIsWilsonHessianEnergy data))
      (ℚP.≤-refl
        (WilsonMatrix.physicalEnergy
          (physicalHessian data)
          (physicalField data))))

-- Exact normalization-to-Gram transport.  A physical producer need only
-- establish the displayed same-witness norm comparison; this theorem then
-- supplies the P.408 floor against its literal marked normalization.  The
-- response equality remains independent and is still required to identify
-- the Gram vector with the literal seam insertion.
physicalFeatureGramCostHasP33FloorFromNormalization :
  ∀ {Multiplier : Set}
    (data : PhysicalWilsonFeatureGramCalibration Multiplier)
    (markedNormalization : ℚ) →
  WilsonMatrix.physicalP33Floor
    * markedNormalization
  ≤ Coordinates.physicalSU2BondNormSq (physicalField data) →
  WilsonMatrix.physicalP33Floor
    * markedNormalization
  ≤ featureGramCost (finiteCalibration data)
physicalFeatureGramCostHasP33FloorFromNormalization
    data markedNormalization normBound =
  ℚP.≤-trans
    normBound
    (physicalFeatureGramCostHasP33Floor data)

-- Witness-local variant.  The selected terminal Hessian is often proved only
-- on a constrained tangent, so the transfer square must not require a global
-- full-carrier coercivity theorem merely to transport one physical witness.
physicalFeatureGramCostHasP33FloorAtWitness :
  ∀ {Multiplier : Set}
    (data : PhysicalWilsonFeatureGramCalibration Multiplier) →
  P33.p33PhysicalFloor
    * Coordinates.physicalSU2BondNormSq (physicalField data)
  ≤ WilsonMatrix.physicalEnergy
      (physicalHessian data) (physicalField data) →
  P33.p33PhysicalFloor
    * Coordinates.physicalSU2BondNormSq (physicalField data)
  ≤ featureGramCost (finiteCalibration data)
physicalFeatureGramCostHasP33FloorAtWitness data witnessFloor =
  subst
    (λ value →
      P33.p33PhysicalFloor
        * Coordinates.physicalSU2BondNormSq (physicalField data)
      ≤ value)
    (sym (physicalFeatureGramCostIsWilsonHessianEnergy data))
    witnessFloor

------------------------------------------------------------------------
-- Signed physical reserve -> physical Hessian -> literal Gram.
------------------------------------------------------------------------
--
-- This is the direct forward BIDI composition for the physical route.  The
-- signed curl producer is evaluated on one physical field, its marked
-- normalization is transported by the explicit norm comparison, and the
-- resulting Wilson second variation is joined to the P.408 feature Gram by
-- one same-witness Hessian equality.  The two equalities are retained as
-- premises because neither may be replaced by equality of scalar names.

physicalSignedCurlReserveToFeatureGram :
  ∀ {Multiplier : Set}
    (feature : PhysicalWilsonFeatureGramCalibration Multiplier)
    (physical : SignedCurl.PhysicalWilsonSignedCurlReserveInput)
    (markedNormalization delta : ℚ) →
  0ℚ ≤ markedNormalization →
  markedNormalization
    ≤ Coordinates.physicalSU2BondNormSq (physicalField feature) →
  Coordinates.physicalSU2BondNormSq (SignedCurl.fieldValue physical)
    ≡ Coordinates.physicalSU2BondNormSq (physicalField feature) →
  delta
    ≤ SignedCurl.curlFloor physical - SignedCurl.defectBudget physical →
  SignedCurl.fieldValue physical ≡ physicalField feature →
  Wilson.physicalWilsonSecondVariation
      (SignedCurl.background physical) (SignedCurl.fieldValue physical)
    ≡ WilsonMatrix.physicalEnergy
        (physicalHessian feature) (physicalField feature) →
  delta * markedNormalization
    ≤ featureGramCost (finiteCalibration feature)
physicalSignedCurlReserveToFeatureGram
    feature physical markedNormalization delta markedNonnegative
    markedBelowFeatureNorm normMatch deltaBelowMargin fieldMatch
    wilsonHessianMatch =
  let
    markedBelowPhysicalNorm :
      markedNormalization
      ≤ Coordinates.physicalSU2BondNormSq (SignedCurl.fieldValue physical)
    markedBelowPhysicalNorm =
      subst
        (λ value → markedNormalization ≤ value)
        (sym normMatch)
        markedBelowFeatureNorm

    signedToWilson :
      delta * markedNormalization
      ≤ Wilson.physicalWilsonSecondVariation
          (SignedCurl.background physical) (SignedCurl.fieldValue physical)
    signedToWilson =
      SignedCurl.physicalWilsonSignedCurlReserveAtMarkedNormalization
        physical markedNormalization delta markedNonnegative
        markedBelowPhysicalNorm deltaBelowMargin

    wilsonToHessian :
      delta * markedNormalization
      ≤ WilsonMatrix.physicalEnergy
          (physicalHessian feature) (physicalField feature)
    wilsonToHessian =
      subst
        (λ value → delta * markedNormalization ≤ value)
        wilsonHessianMatch
        signedToWilson

    hessianToGram :
      delta * markedNormalization
      ≤ featureGramCost (finiteCalibration feature)
    hessianToGram =
      subst
        (λ value → delta * markedNormalization ≤ value)
        (sym (physicalFeatureGramCostIsWilsonHessianEnergy feature))
        wilsonToHessian
  in
  hessianToGram

------------------------------------------------------------------------
-- Explicit transfer-to-curl square.
------------------------------------------------------------------------
--
-- The physical curl carrier and the P.408 transfer carrier are distinct
-- objects.  This square names the exact same-witness equalities needed to
-- join them, instead of smuggling the join through the scalar name
-- `physicalWilsonQuadratic`.  The square is a DASHI interface: the finite
-- curl norm and Wilson Hessian edge are already theorem-bearing, while the
-- interacting transfer-feature equality remains a physical producer input.
record PhysicalWilsonTransferCurlSquare (Multiplier : Set) : Set₁ where
  field
    calibration : WilsonFeatureGramCalibration Multiplier

    curlTangent : Curl.PhysicalSU2Tangent4
    curlFeature : Curl.PhysicalWilsonCurlFeature
    transferFeatureCost : ℚ
    curlFeatureCost : ℚ

    curlFeatureIsLiteral :
      curlFeature ≡ Curl.literalPhysicalWilsonCurlFeature curlTangent

    transferFeatureCostIsP408Gram :
      transferFeatureCost ≡ featureGramCost calibration
    curlFeatureCostIsLiteralNorm :
      curlFeatureCost ≡ Curl.physicalWilsonCurlFeatureNormSq curlFeature

    -- The actual physical Wilson tangent is the curl feature's tangent on the
    -- same witness.  This is the concrete source-side edge of the square.
    curlFeatureIsWilsonEnergy :
      curlFeatureCost ≡ physicalWilsonQuadratic calibration

    -- The response equality is separate: equal energies alone do not identify
    -- the literal moving seam insertion consumed by P.408.
    transferResponseIsLiteralSeam :
      featureResponse calibration ≡ literalSeamResponse calibration

open PhysicalWilsonTransferCurlSquare public

-- Concrete same-carrier constructor.  The P33 physical field and the
-- configured Path-4 tangent use different presentations, but the repository
-- already proves their pointwise coordinate map.  Reusing that map makes the
-- curl feature literal and leaves only the Wilson-energy equality as an
-- explicit source-side premise.
physicalFeatureCalibrationToTransferCurlSquare :
  ∀ {Multiplier : Set}
    (data : PhysicalWilsonFeatureGramCalibration Multiplier)
    (curlEnergyMatches :
      Curl.physicalWilsonCurlFeatureNormSq
        (Curl.literalPhysicalWilsonCurlFeature
          (P33Bridge.p33AsConfiguredTangent (physicalField data)))
      ≡ physicalWilsonQuadratic (finiteCalibration data)) →
  PhysicalWilsonTransferCurlSquare Multiplier
physicalFeatureCalibrationToTransferCurlSquare data curlEnergyMatches =
  record
  { calibration = finiteCalibration data
  ; curlTangent = P33Bridge.p33AsConfiguredTangent (physicalField data)
  ; curlFeature =
      Curl.literalPhysicalWilsonCurlFeature
        (P33Bridge.p33AsConfiguredTangent (physicalField data))
  ; transferFeatureCost = featureGramCost (finiteCalibration data)
  ; curlFeatureCost =
      Curl.physicalWilsonCurlFeatureNormSq
        (Curl.literalPhysicalWilsonCurlFeature
          (P33Bridge.p33AsConfiguredTangent (physicalField data)))
  ; curlFeatureIsLiteral = refl
  ; transferFeatureCostIsP408Gram = refl
  ; curlFeatureCostIsLiteralNorm = refl
  ; curlFeatureIsWilsonEnergy = curlEnergyMatches
  ; transferResponseIsLiteralSeam =
      featureResponseIsLiteralSeam (finiteCalibration data)
  }

-- Hessian-facing constructor: the KKT calibration has already joined the
-- Wilson quadratic to the physical Hessian energy, so the source producer
-- need only identify that background Hessian energy with the literal curl
-- energy on the same field.
physicalFeatureCalibrationToTransferCurlSquareFromHessian :
  ∀ {Multiplier : Set}
    (data : PhysicalWilsonFeatureGramCalibration Multiplier)
    (hessianCurlMatches :
      WilsonMatrix.physicalEnergy
        (physicalHessian data) (physicalField data)
      ≡ Curl.physicalWilsonCurlFeatureNormSq
          (Curl.literalPhysicalWilsonCurlFeature
            (P33Bridge.p33AsConfiguredTangent (physicalField data)))) →
  PhysicalWilsonTransferCurlSquare Multiplier
physicalFeatureCalibrationToTransferCurlSquareFromHessian
    data hessianCurlMatches =
  physicalFeatureCalibrationToTransferCurlSquare
    data
    (sym
      (trans
        (physicalWilsonQuadraticEqualsHessianEnergy data)
        hessianCurlMatches))

transferFeatureCostEqualsCurlFeatureCost :
  ∀ {Multiplier : Set}
    (square : PhysicalWilsonTransferCurlSquare Multiplier) →
  transferFeatureCost square ≡ curlFeatureCost square
transferFeatureCostEqualsCurlFeatureCost square =
  trans
    (transferFeatureCostIsP408Gram square)
    (trans
      (featureGramCostIsWilsonQuadratic (calibration square))
      (sym (curlFeatureIsWilsonEnergy square)))

transferFeatureCostEqualsLiteralWilsonEnergy :
  ∀ {Multiplier : Set}
    (square : PhysicalWilsonTransferCurlSquare Multiplier) →
  transferFeatureCost square ≡ physicalWilsonQuadratic (calibration square)
transferFeatureCostEqualsLiteralWilsonEnergy square =
  trans
    (transferFeatureCostEqualsCurlFeatureCost square)
    (curlFeatureIsWilsonEnergy square)

transferFeatureCostEqualsLiteralCurlNorm :
  ∀ {Multiplier : Set}
    (square : PhysicalWilsonTransferCurlSquare Multiplier) →
  transferFeatureCost square
    ≡ Curl.physicalWilsonCurlFeatureNormSq (curlFeature square)
transferFeatureCostEqualsLiteralCurlNorm square =
  trans
    (transferFeatureCostEqualsCurlFeatureCost square)
    (curlFeatureCostIsLiteralNorm square)

curlFeatureCostEqualsLiteralWilsonHessian :
  ∀ {Multiplier : Set}
    (square : PhysicalWilsonTransferCurlSquare Multiplier) →
  curlFeatureCost square
    ≡ Curl.literalWilsonHessianPositivePlaneFold (curlTangent square)
curlFeatureCostEqualsLiteralWilsonHessian square =
  trans
    (curlFeatureCostIsLiteralNorm square)
    (trans
      (cong Curl.physicalWilsonCurlFeatureNormSq
        (curlFeatureIsLiteral square))
      (Curl.literalPhysicalWilsonCurlFeatureIsWilsonHessian
        (curlTangent square))))

transferCurlSquarePreservesP408Response :
  ∀ {Multiplier : Set}
    (square : PhysicalWilsonTransferCurlSquare Multiplier) →
  featureResponse (calibration square)
    ≡ literalSeamResponse (calibration square)
transferCurlSquarePreservesP408Response square =
  transferResponseIsLiteralSeam square

physicalWilsonTransferCurlSquareLevel : ProofLevel
physicalWilsonTransferCurlSquareLevel = conditional

------------------------------------------------------------------------
-- Bidi middle for the transfer-to-curl square.
------------------------------------------------------------------------
--
-- The square above identifies costs, but an identification alone does not
-- state how the two proof directions meet.  This middle does: the forward
-- edge is the physical Wilson/curl floor, and the backward edge is the
-- transfer cost consumed by P.408.  Both edges are indexed by the same
-- square and the same marked normalization.
record BidiPhysicalWilsonCurlMiddle (Multiplier : Set) : Set₁ where
  field
    square : PhysicalWilsonTransferCurlSquare Multiplier
    grossMargin physicalFloor markedNormalization : ℚ

    grossMarginNonnegative : 0ℚ ≤ grossMargin
    physicalFloorDominatesGross : grossMargin ≤ physicalFloor
    markedNormalizationNonnegative : 0ℚ ≤ markedNormalization

    -- Forward edge: the actual physical curl reserve reaches the middle.
    physicalCurlFloor :
      physicalFloor * markedNormalization
      ≤ curlFeatureCost square

    -- Backward edge: the middle is accepted by the P.408 transfer carrier.
    transferAcceptsCurl :
      curlFeatureCost square
      ≤ transferFeatureCost square

open BidiPhysicalWilsonCurlMiddle public

-- Once the square is supplied, the backward edge is not another conjecture:
-- the exact cost equality supplies it by reflexivity after substitution.
bidiPhysicalWilsonCurlMiddleFromSquare :
  ∀ {Multiplier : Set}
    (squareValue : PhysicalWilsonBackgroundTransferSquare Multiplier)
    (grossMarginValue physicalFloorValue markedNormalizationValue : ℚ) →
  0ℚ ≤ grossMarginValue →
  grossMarginValue ≤ physicalFloorValue →
  0ℚ ≤ markedNormalizationValue →
  physicalFloorValue * markedNormalizationValue
    ≤ curlFeatureCost squareValue →
  BidiPhysicalWilsonCurlMiddle Multiplier
bidiPhysicalWilsonCurlMiddleFromSquare
    squareValue grossMarginValue physicalFloorValue markedNormalizationValue
    grossNN floorDominates markedNN curlFloor =
  record
  { square = squareValue
  ; grossMargin = grossMarginValue
  ; physicalFloor = physicalFloorValue
  ; markedNormalization = markedNormalizationValue
  ; grossMarginNonnegative = grossNN
  ; physicalFloorDominatesGross = floorDominates
  ; markedNormalizationNonnegative = markedNN
  ; physicalCurlFloor = curlFloor
  ; transferAcceptsCurl =
      subst
        (λ value → curlFeatureCost squareValue ≤ value)
        (sym (transferFeatureCostEqualsCurlFeatureCost squareValue))
        (ℚP.≤-refl (curlFeatureCost squareValue))
  }

bidiPhysicalWilsonCurlForward :
  ∀ {Multiplier : Set}
    (middle : BidiPhysicalWilsonCurlMiddle Multiplier) →
  grossMargin middle * markedNormalization middle
  ≤ curlFeatureCost (square middle)
bidiPhysicalWilsonCurlForward middle =
  ℚP.≤-trans
    (let
       instance markedNN =
         nonNegative (markedNormalizationNonnegative middle)
     in
     ℚP.*-monoʳ-≤-nonNeg
       (markedNormalization middle)
       (physicalFloorDominatesGross middle))
    (physicalCurlFloor middle)

-- The actual bidi weld.  It is important that transitivity goes through the
-- indexed curl cost; replacing this by a scalar name would lose the witness.
bidiPhysicalWilsonCurlToTransfer :
  ∀ {Multiplier : Set}
    (middle : BidiPhysicalWilsonCurlMiddle Multiplier) →
  grossMargin middle * markedNormalization middle
  ≤ transferFeatureCost (square middle)
bidiPhysicalWilsonCurlToTransfer middle =
  ℚP.≤-trans
    (bidiPhysicalWilsonCurlForward middle)
    (transferAcceptsCurl middle)

-- The square's exact cost equality closes the same middle against the
-- P.408 Gram, while retaining the literal physical curl witness.
bidiPhysicalWilsonCurlToGram :
  ∀ {Multiplier : Set}
    (middle : BidiPhysicalWilsonCurlMiddle Multiplier) →
  grossMargin middle * markedNormalization middle
  ≤ featureGramCost (calibration (square middle))
bidiPhysicalWilsonCurlToGram middle =
  subst
    (λ value →
      grossMargin middle * markedNormalization middle ≤ value)
    (sym (transferFeatureCostIsP408Gram (square middle)))
    (bidiPhysicalWilsonCurlToTransfer middle)

bidiPhysicalWilsonCurlMiddleLevel : ProofLevel
bidiPhysicalWilsonCurlMiddleLevel = conditional

------------------------------------------------------------------------
-- Background-aware bidi middle.
------------------------------------------------------------------------
--
-- The non-flat background route cannot reuse `PhysicalWilsonTransferCurlSquare`:
-- that record identifies the flat curl cost with the background Wilson
-- quadratic.  The following square keeps those quantities distinct and joins
-- them only through the signed background decomposition.
record PhysicalWilsonBackgroundTransferSquare (Multiplier : Set) : Set₁ where
  field
    calibration : WilsonFeatureGramCalibration Multiplier
    curlTangent : Curl.PhysicalSU2Tangent4
    curlFeature : Curl.PhysicalWilsonCurlFeature
    transferFeatureCost curlFeatureCost backgroundEnergy : ℚ

    curlFeatureIsLiteral :
      curlFeature ≡ Curl.literalPhysicalWilsonCurlFeature curlTangent
    transferFeatureCostIsP408Gram :
      transferFeatureCost ≡ featureGramCost calibration
    curlFeatureCostIsLiteralNorm :
      curlFeatureCost ≡ Curl.physicalWilsonCurlFeatureNormSq curlFeature
    backgroundEnergyIsCalibrated :
      backgroundEnergy ≡ physicalWilsonQuadratic calibration

    transferResponseIsLiteralSeam :
      featureResponse calibration ≡ literalSeamResponse calibration

open PhysicalWilsonBackgroundTransferSquare public

backgroundTransferCostEqualsBackgroundEnergy :
  ∀ {Multiplier : Set}
    (square : PhysicalWilsonBackgroundTransferSquare Multiplier) →
  transferFeatureCost square ≡ backgroundEnergy square
backgroundTransferCostEqualsBackgroundEnergy square =
  trans
    (transferFeatureCostIsP408Gram square)
    (trans
      (featureGramCostIsWilsonQuadratic (calibration square))
      (sym (backgroundEnergyIsCalibrated square)))

-- Canonical constructor for the non-flat square.  Unlike the flat curl
-- constructor above, this does not ask for curl energy = background energy.
-- The background quadratic is retained as its own coordinate and is joined to
-- the flat curl only by the later signed decomposition.
physicalFeatureCalibrationToBackgroundTransferSquare :
  ∀ {Multiplier : Set}
    (data : PhysicalWilsonFeatureGramCalibration Multiplier) →
  PhysicalWilsonBackgroundTransferSquare Multiplier
physicalFeatureCalibrationToBackgroundTransferSquare data = record
  { calibration = finiteCalibration data
  ; curlTangent =
      P33Bridge.p33AsConfiguredTangent (physicalField data)
  ; curlFeature =
      Curl.literalPhysicalWilsonCurlFeature
        (P33Bridge.p33AsConfiguredTangent (physicalField data))
  ; transferFeatureCost = featureGramCost (finiteCalibration data)
  ; curlFeatureCost =
      Curl.physicalWilsonCurlFeatureNormSq
        (Curl.literalPhysicalWilsonCurlFeature
          (P33Bridge.p33AsConfiguredTangent (physicalField data)))
  ; backgroundEnergy = physicalWilsonQuadratic (finiteCalibration data)
  ; curlFeatureIsLiteral = refl
  ; transferFeatureCostIsP408Gram = refl
  ; curlFeatureCostIsLiteralNorm = refl
  ; backgroundEnergyIsCalibrated = refl
  ; transferResponseIsLiteralSeam =
      featureResponseIsLiteralSeam (finiteCalibration data)
  }

record BidiPhysicalWilsonBackgroundMiddle (Multiplier : Set) : Set₁ where
  field
    square : PhysicalWilsonBackgroundTransferSquare Multiplier
    backgroundDecomposition :
      BackgroundCurl.PhysicalWilsonBackgroundCurlDecomposition
    grossMargin physicalFloor markedNormalization : ℚ

    grossMarginNonnegative : 0ℚ ≤ grossMargin
    physicalFloorDominatesGross : grossMargin ≤ physicalFloor
    markedNormalizationNonnegative : 0ℚ ≤ markedNormalization

    -- Same witness: the background Wilson energy is the calibrated quadratic.
    backgroundEnergyIsDecomposition :
      backgroundEnergy square
      ≡ BackgroundCurl.backgroundEnergy backgroundDecomposition

    backgroundFieldIsCalibrated :
      BackgroundCurl.fieldValue backgroundDecomposition
      ≡ physicalField (finiteCalibration (calibration square))

    -- Signed forward requirement, relative to the literal marked witness.
    signedForwardReserve :
      grossMargin * markedNormalization
      ≤ BackgroundCurl.flatCurlEnergy backgroundDecomposition
        + BackgroundCurl.signedDefect backgroundDecomposition

open BidiPhysicalWilsonBackgroundMiddle public

bidiPhysicalWilsonBackgroundForward :
  ∀ {Multiplier : Set}
    (middle : BidiPhysicalWilsonBackgroundMiddle Multiplier) →
  grossMargin middle * markedNormalization middle
  ≤ BackgroundCurl.backgroundEnergy (backgroundDecomposition middle)
bidiPhysicalWilsonBackgroundForward middle =
  subst
    (λ value →
      grossMargin middle * markedNormalization middle ≤ value)
    (sym
      (BackgroundCurl.backgroundEnergyEqualsCurlPlusDefect
        (backgroundDecomposition middle)))
    (signedForwardReserve middle)

backgroundForwardToTransfer :
  ∀ {Multiplier : Set}
    (middle : BidiPhysicalWilsonBackgroundMiddle Multiplier) →
  grossMargin middle * markedNormalization middle
  ≤ transferFeatureCost (square middle)
backgroundForwardToTransfer middle =
  let
    toQuadratic :
      grossMargin middle * markedNormalization middle
      ≤ physicalWilsonQuadratic (calibration (square middle))
    toQuadratic =
      subst
        (λ value →
          grossMargin middle * markedNormalization middle ≤ value)
        (sym
          (trans
            (sym (backgroundEnergyIsDecomposition middle))
            (backgroundEnergyIsCalibrated (square middle))))
        (bidiPhysicalWilsonBackgroundForward middle)

    toFeature :
      grossMargin middle * markedNormalization middle
      ≤ featureGramCost (calibration (square middle))
    toFeature =
      subst
        (λ value →
          grossMargin middle * markedNormalization middle ≤ value)
        (sym
          (featureGramCostIsWilsonQuadratic (calibration (square middle))))
        toQuadratic
  in
  subst
    (λ value →
      grossMargin middle * markedNormalization middle ≤ value)
    (sym (transferFeatureCostIsP408Gram (square middle)))
    toFeature

bidiPhysicalWilsonBackgroundToGram :
  ∀ {Multiplier : Set}
    (middle : BidiPhysicalWilsonBackgroundMiddle Multiplier) →
  grossMargin middle * markedNormalization middle
  ≤ featureGramCost (calibration (square middle))
bidiPhysicalWilsonBackgroundToGram middle =
  subst
    (λ value →
      grossMargin middle * markedNormalization middle ≤ value)
    (transferFeatureCostIsP408Gram (square middle))
    (backgroundForwardToTransfer middle)

-- Reuse an indexed physical producer without duplicating its floor.  The two
-- displayed equalities are the witness-preserving joins: one fixes the
-- calibration carrier and one fixes the actual physical field in the affine
-- decomposition.
indexedPhysicalWilsonToBackgroundMiddleAt :
  ∀ {Multiplier : Set}
    (data : IndexedPhysicalWilsonP408Calibration Multiplier)
    (cutoff : Nat)
    (backgroundValue :
      BackgroundCurl.PhysicalWilsonBackgroundCurlDecomposition) →
  BackgroundCurl.backgroundEnergy backgroundValue
    ≡ physicalWilsonQuadratic
        (finiteCalibration (featureAt data cutoff)) →
  BackgroundCurl.fieldValue backgroundValue
    ≡ physicalField (featureAt data cutoff) →
  BidiPhysicalWilsonBackgroundMiddle Multiplier
indexedPhysicalWilsonToBackgroundMiddleAt
    data cutoff backgroundValue backgroundEnergyMatch fieldMatch =
  record
  { square =
      physicalFeatureCalibrationToBackgroundTransferSquare
        (featureAt data cutoff)
  ; backgroundDecomposition = backgroundValue
  ; grossMargin = grossMargin data
  ; physicalFloor = physicalFloor data
  ; markedNormalization = markedNormalizationAt data cutoff
  ; grossMarginNonnegative = grossMarginNonnegative data
  ; physicalFloorDominatesGross = physicalFloorDominatesGross data
  ; markedNormalizationNonnegative =
      markedNormalizationNonnegative data cutoff
  ; backgroundEnergyIsDecomposition =
      sym backgroundEnergyMatch
  ; backgroundFieldIsCalibrated =
      fieldMatch
  ; signedForwardReserve =
      let
        floorAtFeature :
          physicalFloor data * markedNormalizationAt data cutoff
          ≤ physicalWilsonQuadratic
              (finiteCalibration (featureAt data cutoff))
        floorAtFeature = physicalFloorAt data cutoff

        floorAtBackground :
          physicalFloor data * markedNormalizationAt data cutoff
          ≤ BackgroundCurl.backgroundEnergy backgroundValue
        floorAtBackground =
          subst
            (λ value →
              physicalFloor data * markedNormalizationAt data cutoff ≤ value)
            (sym backgroundEnergyMatch)
            floorAtFeature
      in
      subst
        (λ value →
          physicalFloor data * markedNormalizationAt data cutoff ≤ value)
        (BackgroundCurl.backgroundEnergyEqualsCurlPlusDefect backgroundValue)
        floorAtBackground
  }

bidiPhysicalWilsonBackgroundMiddleLevel : ProofLevel
bidiPhysicalWilsonBackgroundMiddleLevel = conditional

------------------------------------------------------------------------
-- Indexed same-witness compiler.
------------------------------------------------------------------------

-- This is the smallest common surface that can feed the reserve reduction.
-- Every cutoff carries its own physical feature calibration, while the
-- normalization and residual ledger remain indexed on that same family.  The
-- record is intentionally an input contract: it does not manufacture the
-- transfer-feature/Hessian identification or the relative residual bound.
record IndexedPhysicalWilsonP408Calibration (Multiplier : Set) : Set₁ where
  field
    featureAt : Nat → PhysicalWilsonFeatureGramCalibration Multiplier

    grossMargin physicalFloor : ℚ
    markedNormalizationAt residualAt gramCostAt : Nat → ℚ
    MAt epsilonAt : Nat → ℚ
    epsilonNonnegativeAt : ∀ cutoff → 0ℚ ≤ epsilonAt cutoff
    literalNormalizationAt : ∀ cutoff →
      markedNormalizationAt cutoff ≡ MAt cutoff + epsilonAt cutoff

    movingMarkResidualAt normalizationResidualAt : Nat → ℚ
    collectiveResidualAt orderedLimitResidualAt : Nat → ℚ
    residualIdentity : ∀ cutoff →
      residualAt cutoff ≡
        movingMarkResidualAt cutoff + normalizationResidualAt cutoff
        + collectiveResidualAt cutoff + orderedLimitResidualAt cutoff

    residualRate : ℚ
    grossMarginPositive : 0ℚ < grossMargin
    residualRateBelowGross : residualRate < grossMargin
    residualBudgetAt : ∀ cutoff →
      residualAt cutoff ≤ residualRate * markedNormalizationAt cutoff

    grossMarginNonnegative : 0ℚ ≤ grossMargin
    physicalFloorDominatesGross : grossMargin ≤ physicalFloor
    markedNormalizationNonnegative :
      ∀ cutoff → 0ℚ ≤ markedNormalizationAt cutoff
    residualNonnegative : ∀ cutoff → 0ℚ ≤ residualAt cutoff

    physicalFloorAt : ∀ cutoff →
      physicalFloor * markedNormalizationAt cutoff
      ≤ physicalWilsonQuadratic
          (finiteCalibration (featureAt cutoff))

    gramCostIsFeatureAt : ∀ cutoff →
      gramCostAt cutoff
      ≡ featureGramCost (finiteCalibration (featureAt cutoff))

    seamResponseIsLiteralAt : ∀ cutoff →
      featureResponse (finiteCalibration (featureAt cutoff))
      ≡ literalSeamResponse (finiteCalibration (featureAt cutoff))

open IndexedPhysicalWilsonP408Calibration public

indexedPhysicalWilsonToReserveCalibration :
  ∀ {Multiplier : Set} →
  IndexedPhysicalWilsonP408Calibration Multiplier →
  Reserve.PhysicalWilsonReserveCalibration
indexedPhysicalWilsonToReserveCalibration data = record
  { grossMargin = grossMargin data
  ; physicalFloor = physicalFloor data
  ; markedNormalizationAt = markedNormalizationAt data
  ; residualAt = residualAt data
  ; gramCostAt = gramCostAt data
  ; physicalQuadraticAt =
      λ cutoff →
        physicalWilsonQuadratic (finiteCalibration (featureAt data cutoff))
  ; grossMarginNonnegative = grossMarginNonnegative data
  ; physicalFloorDominatesGross = physicalFloorDominatesGross data
  ; markedNormalizationNonnegative = markedNormalizationNonnegative data
  ; residualNonnegative = residualNonnegative data
  ; physicalFloorAt = physicalFloorAt data
  ; gramIsPhysicalWilsonAt = λ cutoff →
      trans
        (gramCostIsFeatureAt data cutoff)
        (featureGramCostIsWilsonQuadratic
          (finiteCalibration (featureAt data cutoff)))
  }

indexedPhysicalWilsonReserveAt :
  ∀ {Multiplier : Set}
    (data : IndexedPhysicalWilsonP408Calibration Multiplier) →
  ∀ cutoff →
  grossMargin data * markedNormalizationAt data cutoff
    - residualAt data cutoff
  ≤ gramCostAt data cutoff
indexedPhysicalWilsonReserveAt data =
  Reserve.physicalWilsonReserveFromCalibration
    (indexedPhysicalWilsonToReserveCalibration data)

-- Indexed P.33-shaped transport.  This is the Agda counterpart of the
-- source-shaped direct-Hessian route: a producer may establish the physical
-- bond-norm comparison against the literal marked normalization at each
-- cutoff, and this theorem transports it through the same feature/Hessian
-- identity into the indexed Gram cost.  It does not manufacture either the
-- bond comparison or the response identification.
indexedPhysicalWilsonP33FloorFromNormalization :
  ∀ {Multiplier : Set}
    (data : IndexedPhysicalWilsonP408Calibration Multiplier)
    (bondNormBoundAt : ∀ cutoff →
      WilsonMatrix.physicalP33Floor
        * markedNormalizationAt data cutoff
      ≤ Coordinates.physicalSU2BondNormSq
          (physicalField (featureAt data cutoff))) →
  ∀ cutoff →
    WilsonMatrix.physicalP33Floor
      * markedNormalizationAt data cutoff
    ≤ gramCostAt data cutoff
indexedPhysicalWilsonP33FloorFromNormalization data bondNormBoundAt cutoff =
  ℚP.≤-trans
    (physicalFeatureGramCostHasP33FloorFromNormalization
      (featureAt data cutoff)
      (markedNormalizationAt data cutoff)
      (bondNormBoundAt cutoff))
    (subst
      (λ value → value ≤ gramCostAt data cutoff)
      (sym (gramCostIsFeatureAt data cutoff))
      (ℚP.≤-refl
        (featureGramCost (finiteCalibration (featureAt data cutoff)))))

------------------------------------------------------------------------
-- Physical-Hessian -> indexed-Gram bidi composition.
------------------------------------------------------------------------
--
-- The terminal consumer proves the P.33 floor on the literal physical
-- Hessian.  The indexed P.408 consumer needs the same floor against its
-- literal marked normalization and then against the indexed Gram.  These are
-- two different comparisons; compose them without identifying the marked
-- normalization with the field norm by definition.
indexedPhysicalWilsonHessianFloorToGram :
  ∀ {Multiplier : Set}
    (data : IndexedPhysicalWilsonP408Calibration Multiplier)
    (cutoff : Nat) →
  markedNormalizationAt data cutoff
    ≤ Coordinates.physicalSU2BondNormSq
        (physicalField (featureAt data cutoff)) →
  P33.p33PhysicalFloor
    * Coordinates.physicalSU2BondNormSq
        (physicalField (featureAt data cutoff))
    ≤ WilsonMatrix.physicalEnergy
        (physicalHessian (featureAt data cutoff))
        (physicalField (featureAt data cutoff)) →
  P33.p33PhysicalFloor * markedNormalizationAt data cutoff
    ≤ gramCostAt data cutoff
indexedPhysicalWilsonHessianFloorToGram data cutoff normalizationToField hessianFloor =
  let
    fieldToHessian :
      P33.p33PhysicalFloor
      * Coordinates.physicalSU2BondNormSq
          (physicalField (featureAt data cutoff))
      ≤ featureGramCost (finiteCalibration (featureAt data cutoff))
    fieldToHessian =
      physicalFeatureGramCostHasP33FloorAtWitness
        (featureAt data cutoff)
        hessianFloor

    markedToField :
      P33.p33PhysicalFloor * markedNormalizationAt data cutoff
      ≤ P33.p33PhysicalFloor
        * Coordinates.physicalSU2BondNormSq
            (physicalField (featureAt data cutoff))
    markedToField =
      let
        instance
          floorNN : NonNegative P33.p33PhysicalFloor
          floorNN = nonNegative
            (ℚP.nonNegative⁻¹ P33.p33PhysicalFloor)
      in
      ℚP.*-monoˡ-≤-nonNeg
        P33.p33PhysicalFloor normalizationToField

    markedToFeature :
      P33.p33PhysicalFloor * markedNormalizationAt data cutoff
      ≤ featureGramCost (finiteCalibration (featureAt data cutoff))
    markedToFeature = ℚP.≤-trans markedToField fieldToHessian
  in
  subst
    (λ value →
      P33.p33PhysicalFloor * markedNormalizationAt data cutoff ≤ value)
    (sym (gramCostIsFeatureAt data cutoff))
    markedToFeature

indexedPhysicalWilsonHessianFloorToGramFromNormalization :
  ∀ {Multiplier : Set}
    (data : IndexedPhysicalWilsonP408Calibration Multiplier)
    (hessianFloorAt : ∀ cutoff →
      P33.p33PhysicalFloor
      * Coordinates.physicalSU2BondNormSq
          (physicalField (featureAt data cutoff))
      ≤ WilsonMatrix.physicalEnergy
          (physicalHessian (featureAt data cutoff))
          (physicalField (featureAt data cutoff)))
    (normalizationToFieldAt : ∀ cutoff →
      markedNormalizationAt data cutoff
      ≤ Coordinates.physicalSU2BondNormSq
          (physicalField (featureAt data cutoff))) →
  ∀ cutoff →
  P33.p33PhysicalFloor * markedNormalizationAt data cutoff
    ≤ gramCostAt data cutoff
indexedPhysicalWilsonHessianFloorToGramFromNormalization
    data hessianFloorAt normalizationToFieldAt cutoff =
  indexedPhysicalWilsonHessianFloorToGram data cutoff
    (normalizationToFieldAt cutoff)
    (hessianFloorAt cutoff)

------------------------------------------------------------------------
-- Indexed transfer/curl weld.
------------------------------------------------------------------------
--
-- This is the family-level bidi adapter.  It accepts the physical curl floor
-- on the same cutoff witness and transports it through the exact square to
-- the already-indexed P.408 Gram.  The calibration equality is explicit so
-- a caller cannot change the feature carrier while retaining the scalar cost.
indexedPhysicalWilsonCurlFloorToGram :
  ∀ {Multiplier : Set}
    (data : IndexedPhysicalWilsonP408Calibration Multiplier)
    (cutoff : Nat)
    (squareValue : PhysicalWilsonTransferCurlSquare Multiplier) →
  calibration squareValue ≡ finiteCalibration (featureAt data cutoff) →
  physicalFloor data * markedNormalizationAt data cutoff
    ≤ curlFeatureCost squareValue →
  physicalFloor data * markedNormalizationAt data cutoff
    ≤ gramCostAt data cutoff
indexedPhysicalWilsonCurlFloorToGram
    data cutoff squareValue calibrationMatch curlFloor =
  let
    curlToTransfer :
      curlFeatureCost squareValue ≤ transferFeatureCost squareValue
    curlToTransfer =
      subst
        (λ value → curlFeatureCost squareValue ≤ value)
        (sym (transferFeatureCostEqualsCurlFeatureCost squareValue))
        (ℚP.≤-refl (curlFeatureCost squareValue))

    toFeatureGram :
      transferFeatureCost squareValue
      ≡ featureGramCost (finiteCalibration (featureAt data cutoff))
    toFeatureGram =
      trans
        (transferFeatureCostIsP408Gram squareValue)
        (cong featureGramCost calibrationMatch)

    toIndexedGram :
      featureGramCost (finiteCalibration (featureAt data cutoff))
      ≡ gramCostAt data cutoff
    toIndexedGram = sym (gramCostIsFeatureAt data cutoff)

    transferToIndexedGram :
      transferFeatureCost squareValue ≡ gramCostAt data cutoff
    transferToIndexedGram = trans toFeatureGram toIndexedGram
  in
  ℚP.≤-trans
    curlFloor
    (ℚP.≤-trans
      curlToTransfer
      (subst
        (λ value → transferFeatureCost squareValue ≤ value)
        (sym transferToIndexedGram)
        (ℚP.≤-refl (transferFeatureCost squareValue))))

indexedPhysicalWilsonCurlResponseToLiteral :
  ∀ {Multiplier : Set}
    (data : IndexedPhysicalWilsonP408Calibration Multiplier)
    (cutoff : Nat)
    (squareValue : PhysicalWilsonTransferCurlSquare Multiplier) →
  calibration squareValue ≡ finiteCalibration (featureAt data cutoff) →
  featureResponse (finiteCalibration (featureAt data cutoff))
    ≡ literalSeamResponse (finiteCalibration (featureAt data cutoff))
indexedPhysicalWilsonCurlResponseToLiteral
    data cutoff squareValue calibrationMatch =
  subst
    (λ calibrationValue →
      featureResponse calibrationValue ≡ literalSeamResponse calibrationValue)
    calibrationMatch
    (transferCurlSquarePreservesP408Response squareValue)

indexedGramCostIsLiteralSeamCost :
  ∀ {Multiplier : Set}
    (data : IndexedPhysicalWilsonP408Calibration Multiplier) →
  ∀ cutoff →
  gramCostAt data cutoff
  ≡ literalSeamGramCost (finiteCalibration (featureAt data cutoff))
indexedGramCostIsLiteralSeamCost data cutoff =
  trans
    (gramCostIsFeatureAt data cutoff)
    (sym
      (literalSeamGramCostIsFeatureCost
        (finiteCalibration (featureAt data cutoff))))

-- Canonical forward-edge adapter.  The existing same-witness Gram record is
-- the shared P408 middle; this compiler does not create a second margin
-- object or alter the literal normalization.
indexedPhysicalWilsonToSameWitnessGram :
  ∀ {Multiplier : Set} →
  IndexedPhysicalWilsonP408Calibration Multiplier →
  Same.SameWitnessGramCertificate
indexedPhysicalWilsonToSameWitnessGram data = record
  { markedNormalizationAt = markedNormalizationAt data
  ; MAt = MAt data
  ; epsilonAt = epsilonAt data
  ; literalNormalizationAt = literalNormalizationAt data
  ; movingResidualAt = movingMarkResidualAt data
  ; normalizationResidualAt = normalizationResidualAt data
  ; collectiveResidualAt = collectiveResidualAt data
  ; orderedLimitResidualAt = orderedLimitResidualAt data
  ; residualAt = residualAt data
  ; residualIdentity = residualIdentity data
  ; grossMargin = grossMargin data
  ; residualRate = residualRate data
  ; grossMarginPositive = grossMarginPositive data
  ; residualRateBelowGross = residualRateBelowGross data
  ; residualBudgetAt = residualBudgetAt data
  ; gramCostAt = gramCostAt data
  ; gramVisibilityAt = indexedPhysicalWilsonReserveAt data
  }

------------------------------------------------------------------------
-- Direct P0 BIDI compiler for the indexed physical calibration.
------------------------------------------------------------------------
--
-- The indexed calibration already carries the physical quadratic, its
-- marked-normalization floor, and the exact Gram/physical-energy equality.
-- Compile those fields directly to the terminal physical same-witness
-- middle, retaining one cutoff-indexed witness on both edges.  This is a
-- wiring theorem only: it still requires an inhabited indexed calibration
-- and therefore does not manufacture the cutoff-uniform physical producer.

indexedPhysicalWilsonToPhysicalSameWitnessBidi :
  ∀ {Multiplier : Set} →
  IndexedPhysicalWilsonP408Calibration Multiplier →
  PhysicalBidi.PhysicalSameWitnessBidi
indexedPhysicalWilsonToPhysicalSameWitnessBidi data = record
  { PhysicalBidi.PhysicalSameWitnessBidi.witness =
      indexedPhysicalWilsonToSameWitnessGram data
  ; PhysicalBidi.PhysicalSameWitnessBidi.physicalQuadraticAt =
      λ cutoff →
        physicalWilsonQuadratic
          (finiteCalibration (featureAt data cutoff))
  ; PhysicalBidi.PhysicalSameWitnessBidi.physicalFloorAt =
      λ cutoff →
        let
          gramEqualsPhysical :
            gramCostAt data cutoff
            ≡ physicalWilsonQuadratic
                (finiteCalibration (featureAt data cutoff))
          gramEqualsPhysical = trans
            (gramCostIsFeatureAt data cutoff)
            (featureGramCostIsWilsonQuadratic
              (finiteCalibration (featureAt data cutoff)))
        in
        subst
          (λ value →
            grossMargin data * markedNormalizationAt data cutoff
              - residualAt data cutoff ≤ value)
          gramEqualsPhysical
          (indexedPhysicalWilsonReserveAt data cutoff)
  ; PhysicalBidi.PhysicalSameWitnessBidi.gramCostIsPhysicalQuadraticAt =
      λ cutoff →
        sym (trans
          (gramCostIsFeatureAt data cutoff)
          (featureGramCostIsWilsonQuadratic
            (finiteCalibration (featureAt data cutoff))))
  }

physicalWilsonFeatureGramCalibrationLevel : ProofLevel
physicalWilsonFeatureGramCalibrationLevel = conditional

indexedPhysicalWilsonP408CompilerLevel : ProofLevel
indexedPhysicalWilsonP408CompilerLevel = machineChecked

wilsonFeatureGramIdentificationLevel : ProofLevel
wilsonFeatureGramIdentificationLevel = machineChecked

