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
import DASHI.Physics.YangMills.BalabanP408WilsonFeatureGramIdentificationExact as P408
import DASHI.Physics.YangMills.YMClayP408SameWitnessGramCertificateExact as Same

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

-- Machine-checkable level for this composition only.  The producer itself is
-- intentionally not promoted: its physical fields are the unresolved global
-- theorem, not an implementation detail.
p33SameObjectWeldLevel : Set₁
p33SameObjectWeldLevel =
  P33SameObjectProducer
