{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.YMClayP408P33SameObjectWeldExact where

------------------------------------------------------------------------
-- P.408/P.33 SAME-OBJECT WELD
--
-- Sources: Wilson, DOI 10.1103/PhysRevD.10.2445; Penrose,
-- DOI 10.1017/S0305004100030401.  This is a DASHI reconstruction and
-- extension.  The source papers do not supply the physical producer below.
--
-- This module closes the forward-edge composition that was previously split
-- across the indexed Wilson compiler and the P.33 floor transport.  It does
-- not manufacture the global physical producer: the cutoff-uniform comparison
-- of the literal marked normalization with the same physical bond norm is a
-- named premise of `P33SameObjectProducer`.
------------------------------------------------------------------------

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational.Base using (ℚ; _≤_; _*)
import Data.Rational.Properties as ℚP
import DASHI.Physics.YangMills.BalabanP33Path4SignedRemainderCoercivityExact as P33
import DASHI.Physics.YangMills.BalabanP33PhysicalSU2FiniteCoordinatesExact as Coordinates
import DASHI.Physics.YangMills.BalabanP33PhysicalWilsonPlaquetteIncidenceExact as Incidence
import DASHI.Physics.YangMills.BalabanP408WilsonFeatureGramIdentificationExact as P408
import DASHI.Physics.YangMills.YMClayP408SameWitnessGramCertificateExact as Same
import DASHI.Physics.YangMills.YMClayP408PhysicalSameWitnessBidiExact as PhysicalBidi
import Data.Rational.Tactic.RingSolver as ℚRing

record P33SameObjectProducer (Multiplier : Set) : Set₁ where
  field
    indexed : P408.IndexedPhysicalWilsonP408Calibration Multiplier

    -- The margin and physical floor are the same literal P.33 constant.
    grossMarginIsP33 :
      P408.grossMargin indexed ≡ P33.p33PhysicalFloor
    physicalFloorIsP33 :
      P408.physicalFloor indexed ≡ P33.p33PhysicalFloor

    -- This is the actual global physical estimate still required from the
    -- original Wilson witness, indexed at every cutoff.
    markedNormalizationToBondAt : ∀ cutoff →
      P33.p33PhysicalFloor
        * P408.markedNormalizationAt indexed cutoff
      ≤ Coordinates.physicalSU2BondNormSq
          (P408.physicalField (P408.featureAt indexed cutoff))

open P33SameObjectProducer public

sameObjectCertificate :
  ∀ {Multiplier : Set} →
  P33SameObjectProducer Multiplier →
  Same.SameWitnessGramCertificate
sameObjectCertificate producer =
  P408.indexedPhysicalWilsonToSameWitnessGram (indexed producer)

-- The P.33 floor reaches the indexed Gram on the same cutoff witness.  The
-- calibration equality is retained by `indexed`; no scalar cost substitution
-- is performed here.
p33FloorToIndexedGram :
  ∀ {Multiplier : Set}
    (producer : P33SameObjectProducer Multiplier) →
  ∀ cutoff →
    P33.p33PhysicalFloor
      * P408.markedNormalizationAt (indexed producer) cutoff
    ≤ P408.gramCostAt (indexed producer) cutoff
p33FloorToIndexedGram producer =
  P408.indexedPhysicalWilsonP33FloorFromNormalization
    (indexed producer)
    (markedNormalizationToBondAt producer)

-- The exact same-witness reserve is accepted by the shared P.408 middle.
-- This is the BIDI forward edge required by the terminal consumers.
p33SameObjectReserveToGram :
  ∀ {Multiplier : Set}
    (producer : P33SameObjectProducer Multiplier) →
  ∀ cutoff →
    P408.grossMargin (indexed producer)
      * P408.markedNormalizationAt (indexed producer) cutoff
      - P408.residualAt (indexed producer) cutoff
    ≤ P408.gramCostAt (indexed producer) cutoff
p33SameObjectReserveToGram producer =
  P408.indexedPhysicalWilsonReserveAt (indexed producer)

-- The consumer-facing form keeps the literal M+epsilon identity and all four
-- moving residual components from the same witness certificate.
p33SameObjectCertificateReserve :
  ∀ {Multiplier : Set}
    (producer : P33SameObjectProducer Multiplier) →
  ∀ cutoff →
    Same.grossMargin (sameObjectCertificate producer)
      * Same.markedNormalizationAt (sameObjectCertificate producer) cutoff
      - Same.residualAt (sameObjectCertificate producer) cutoff
    ≤ Same.gramCostAt (sameObjectCertificate producer) cutoff
p33SameObjectCertificateReserve producer =
  Same.sameWitnessReserveIsGramCostBound
    (sameObjectCertificate producer)

-- Canonical terminal BIDI compiler.  The P.33 producer, the indexed Wilson
-- transfer, and the physical quadratic remain one witness on every cutoff;
-- the backward receiver therefore consumes the same `PhysicalSameWitnessBidi`
-- object rather than a separately named terminal norm.
p33SameObjectToPhysicalSameWitnessBidi :
  ∀ {Multiplier : Set} →
  P33SameObjectProducer Multiplier →
  PhysicalBidi.PhysicalSameWitnessBidi
p33SameObjectToPhysicalSameWitnessBidi producer =
  P408.indexedPhysicalWilsonToPhysicalSameWitnessBidi (indexed producer)

p33SameObjectBidiForwardEdge :
  ∀ {Multiplier : Set}
    (producer : P33SameObjectProducer Multiplier) →
  ∀ cutoff →
    P408.grossMargin (indexed producer)
      * P408.markedNormalizationAt (indexed producer) cutoff
      - P408.residualAt (indexed producer) cutoff
    ≤ PhysicalBidi.physicalQuadraticAt
        (p33SameObjectToPhysicalSameWitnessBidi producer) cutoff
p33SameObjectBidiForwardEdge producer cutoff =
  PhysicalBidi.physicalFloorAt
    (p33SameObjectToPhysicalSameWitnessBidi producer)
    cutoff

p33SameObjectBidiMiddleIdentity :
  ∀ {Multiplier : Set}
    (producer : P33SameObjectProducer Multiplier) →
  ∀ cutoff →
    Same.gramCostAt (sameObjectCertificate producer) cutoff
    ≡ PhysicalBidi.physicalQuadraticAt
        (p33SameObjectToPhysicalSameWitnessBidi producer) cutoff
p33SameObjectBidiMiddleIdentity producer cutoff =
  PhysicalBidi.gramCostIsPhysicalQuadraticAt
    (p33SameObjectToPhysicalSameWitnessBidi producer)
    cutoff

------------------------------------------------------------------------
-- Charge-normalized physical route.
------------------------------------------------------------------------

-- The literal P.33 incidence theorem gives
--   sum_p crossCharge_p(h) = 18 * ||h||².
-- Consequently the source-side estimate D <= crossCharge/18 is exactly the
-- missing normalization-to-bond comparison for this route.  It is stated on
-- the same indexed feature field; no charge from another selected object is
-- admissible.
record P33ChargeEighteenthProducer (Multiplier : Set) : Set₁ where
  field
    indexedCore : P408.IndexedPhysicalWilsonP408Calibration Multiplier
    grossMarginIsP33Core :
      P408.grossMargin indexedCore ≡ P33.p33PhysicalFloor
    physicalFloorIsP33Core :
      P408.physicalFloor indexedCore ≡ P33.p33PhysicalFloor
    crossChargeBoundAt : ∀ cutoff →
      P408.markedNormalizationAt
          indexedCore cutoff
      ≤ (+ 1 / 18) *
          Incidence.sumPlaquetteOrderedCrossCharge
            (P408.physicalField
              (P408.featureAt indexedCore cutoff))

open P33ChargeEighteenthProducer public

chargeEighteenthGivesBondBound :
  ∀ {Multiplier : Set}
    (producer : P33ChargeEighteenthProducer Multiplier) →
  ∀ cutoff →
    P408.markedNormalizationAt
        (indexedCore producer) cutoff
    ≤ Coordinates.physicalSU2BondNormSq
        (P408.physicalField
          (P408.featureAt (indexedCore producer) cutoff))
chargeEighteenthGivesBondBound producer cutoff =
  let
    fieldValue = P408.physicalField
      (P408.featureAt (indexedCore producer) cutoff)
    chargeIdentity = Incidence.sumPlaquetteOrderedCrossChargeIsEighteenNorm
      fieldValue
    sourceBound = crossChargeBoundAt producer cutoff
    chargeToNorm :
      (+ 1 / 18) * Incidence.sumPlaquetteOrderedCrossCharge fieldValue
      ≤ Coordinates.physicalSU2BondNormSq fieldValue
    chargeToNorm =
      subst
        (λ charge → (+ 1 / 18) * charge
          ≤ Coordinates.physicalSU2BondNormSq fieldValue)
        chargeIdentity
        (ℚRing.solve-∀
          (Coordinates.physicalSU2BondNormSq fieldValue))
  in
  ℚP.≤-trans sourceBound chargeToNorm

chargeEighteenthToSameObjectProducer :
  ∀ {Multiplier : Set} →
  P33ChargeEighteenthProducer Multiplier →
  P33SameObjectProducer Multiplier
chargeEighteenthToSameObjectProducer producer = record
  { indexed = indexedCore producer
  ; grossMarginIsP33 = grossMarginIsP33Core producer
  ; physicalFloorIsP33 = physicalFloorIsP33Core producer
  ; markedNormalizationToBondAt =
      chargeEighteenthGivesBondBound producer
  }

chargeEighteenthSameObjectReserveToGram :
  ∀ {Multiplier : Set}
    (producer : P33ChargeEighteenthProducer Multiplier) →
  ∀ cutoff →
    P408.grossMargin (indexedCore producer)
      * P408.markedNormalizationAt (indexedCore producer) cutoff
      - P408.residualAt (indexedCore producer) cutoff
    ≤ P408.gramCostAt (indexedCore producer) cutoff
chargeEighteenthSameObjectReserveToGram producer =
  p33SameObjectReserveToGram
    (chargeEighteenthToSameObjectProducer producer)

-- Machine-checkable level for this composition only.  The producer itself is
-- intentionally not promoted: its physical fields are the unresolved global
-- theorem, not an implementation detail.
p33SameObjectWeldLevel : Set₁
p33SameObjectWeldLevel =
  P33SameObjectProducer
