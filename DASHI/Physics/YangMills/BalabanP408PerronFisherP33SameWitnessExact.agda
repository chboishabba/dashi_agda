{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanP408PerronFisherP33SameWitnessExact where

------------------------------------------------------------------------
-- P.408 PERRON/FISHER -> P.33 SAME-WITNESS WELD
--
-- Source calibration:
-- Wilson, DOI 10.1103/PhysRevD.10.2445;
-- Luescher, DOI 10.1007/BF01614090;
-- Penrose, DOI 10.1017/S0305004100030401.
--
-- DASHI extension:
-- the local SU(2) Fisher/Hessian identity and its weighted finite-family
-- assembly are joined to the indexed original-Wilson P.408 Gram on one
-- cutoff witness.  The physical family, its P.33 projection, its literal
-- moving mark, and its signed response remain fields of one record.  This
-- module proves the join; it does not replace those source-side fields with
-- a scalar alias.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Data.List.Base using (List)
open import Data.Rational.Base using (ℚ; 0ℚ; _-_; _*_; _≤_; NonNegative; nonNegative)
import Data.Rational.Properties as ℚP
open import Relation.Binary.PropositionalEquality using (cong; subst; sym; trans)

import DASHI.Physics.YangMills.BalabanP408WilsonFeatureGramIdentificationExact as P408
import DASHI.Physics.YangMills.BalabanP408SU2ConditionalFisherHessianExact as Fisher
import DASHI.Physics.YangMills.BalabanP33Path4SignedRemainderCoercivityExact as P33
import DASHI.Physics.YangMills.YMClayP408SameWitnessGramCertificateExact as Same
import DASHI.Physics.YangMills.CompactLieProofLevel

------------------------------------------------------------------------
-- One indexed object carries the original transfer, the Fisher family, and
-- the physical P.33 projection.  `signedResponseEnergyAt` is deliberately
-- separate from the Gram cost: the response identification is an explicit
-- source obligation, not a definitional conversion.
------------------------------------------------------------------------

record PerronFisherP33SameWitness (Multiplier : Set) : Set₁ where
  field
    indexed : P408.IndexedPhysicalWilsonP408Calibration Multiplier

    fisherEntriesAt : Nat →
      List (ℚ × Fisher.SU2ConditionalFisherHessianCertificate)
    fisherFamily : Fisher.IndexedWeightedSU2ConditionalPhysicalFamily
    fisherEntriesAreSameAt : ∀ cutoff →
      Fisher.entriesAt fisherFamily cutoff ≡ fisherEntriesAt cutoff

    -- Physical projection, retained before any transfer/Gram equality.
    physicalNormAt : Nat → ℚ
    markedToPhysicalAt : ∀ cutoff →
      P408.markedNormalizationAt indexed cutoff ≤ physicalNormAt cutoff
    p33HessianAt : ∀ cutoff →
      P33.p33PhysicalFloor * physicalNormAt cutoff
      ≤ Fisher.weightedHessian (fisherEntriesAt cutoff)

    -- The Fisher quadratic is the signed response energy of the same seam.
    signedResponseEnergyAt : Nat → ℚ
    fisherIsSignedResponseEnergyAt : ∀ cutoff →
      Fisher.weightedFisher (fisherEntriesAt cutoff)
      ≡ signedResponseEnergyAt cutoff
    gramIsFisherAt : ∀ cutoff →
      P408.gramCostAt indexed cutoff
      ≡ Fisher.weightedFisher (fisherEntriesAt cutoff)

    grossMarginIsP33 :
      P408.grossMargin indexed ≡ P33.p33PhysicalFloor

open PerronFisherP33SameWitness public

p33FloorNonnegative : 0ℚ ≤ P33.p33PhysicalFloor
p33FloorNonnegative = ℚP.nonNegative⁻¹ P33.p33PhysicalFloor

markedP33FloorAt :
  ∀ {Multiplier : Set}
    (data : PerronFisherP33SameWitness Multiplier) → ∀ cutoff →
  P33.p33PhysicalFloor
    * P408.markedNormalizationAt (indexed data) cutoff
  ≤ Fisher.weightedHessian (fisherEntriesAt data cutoff)
markedP33FloorAt data cutoff =
  let
    instance floorNN : NonNegative P33.p33PhysicalFloor
    floorNN = nonNegative p33FloorNonnegative
  in
  ℚP.≤-trans
    (ℚP.*-monoˡ-≤-nonNeg
      P33.p33PhysicalFloor
      (markedToPhysicalAt data cutoff))
    (p33HessianAt data cutoff)

fisherFloorAt :
  ∀ {Multiplier : Set}
    (data : PerronFisherP33SameWitness Multiplier) → ∀ cutoff →
  P33.p33PhysicalFloor
    * P408.markedNormalizationAt (indexed data) cutoff
  ≤ Fisher.weightedFisher (fisherEntriesAt data cutoff)
fisherFloorAt data cutoff =
  ℚP.≤-trans
    (markedP33FloorAt data cutoff)
    (subst
      (λ value →
        P33.p33PhysicalFloor
          * P408.markedNormalizationAt (indexed data) cutoff ≤ value)
      (sym (Fisher.weightedConditionalFisherEqualsWilsonHessian
        (fisherEntriesAt data cutoff)))
      (ℚP.≤-refl
        (Fisher.weightedHessian (fisherEntriesAt data cutoff))))

signedResponseFloorAt :
  ∀ {Multiplier : Set}
    (data : PerronFisherP33SameWitness Multiplier) → ∀ cutoff →
  P33.p33PhysicalFloor
    * P408.markedNormalizationAt (indexed data) cutoff
  ≤ signedResponseEnergyAt data cutoff
signedResponseFloorAt data cutoff =
  ℚP.≤-trans
    (fisherFloorAt data cutoff)
    (subst
      (λ value →
        Fisher.weightedFisher (fisherEntriesAt data cutoff) ≤ value)
      (fisherIsSignedResponseEnergyAt data cutoff)
      (ℚP.≤-refl
        (Fisher.weightedFisher (fisherEntriesAt data cutoff))))

perronFisherReserveAt :
  ∀ {Multiplier : Set}
    (data : PerronFisherP33SameWitness Multiplier) → ∀ cutoff →
  P408.grossMargin (indexed data)
    * P408.markedNormalizationAt (indexed data) cutoff
    - P408.residualAt (indexed data) cutoff
  ≤ P408.gramCostAt (indexed data) cutoff
perronFisherReserveAt data cutoff =
  let
    grossToP33 :
      P408.grossMargin (indexed data)
        * P408.markedNormalizationAt (indexed data) cutoff
      ≡ P33.p33PhysicalFloor
        * P408.markedNormalizationAt (indexed data) cutoff
    grossToP33 = trans
      (cong
        (λ value →
          value * P408.markedNormalizationAt (indexed data) cutoff)
        (grossMarginIsP33 data))
      refl

    subtractResidual :
      P408.grossMargin (indexed data)
        * P408.markedNormalizationAt (indexed data) cutoff
        - P408.residualAt (indexed data) cutoff
      ≤ P408.grossMargin (indexed data)
        * P408.markedNormalizationAt (indexed data) cutoff
    subtractResidual =
      ℚP.+-mono-≤ ℚP.≤-refl
        (ℚP.neg-antimono-≤
          (P408.residualNonnegative (indexed data) cutoff))

    toFisher :
      P408.grossMargin (indexed data)
        * P408.markedNormalizationAt (indexed data) cutoff
      - P408.residualAt (indexed data) cutoff
      ≤ Fisher.weightedFisher (fisherEntriesAt data cutoff)
    toFisher = ℚP.≤-trans
      subtractResidual
      (ℚP.≤-trans
        (subst
          (λ value → value ≤
            P33.p33PhysicalFloor
              * P408.markedNormalizationAt (indexed data) cutoff)
          grossToP33
          (ℚP.≤-refl _))
        (fisherFloorAt data cutoff))
  in
  ℚP.≤-trans
    toFisher
    (subst
      (λ value →
        Fisher.weightedFisher (fisherEntriesAt data cutoff) ≤ value)
      (sym (gramIsFisherAt data cutoff))
      (ℚP.≤-refl _))

perronFisherToSameWitnessGram :
  ∀ {Multiplier : Set} →
    PerronFisherP33SameWitness Multiplier →
  Same.SameWitnessGramCertificate
perronFisherToSameWitnessGram data =
  P408.indexedPhysicalWilsonToSameWitnessGram
    (indexed data)

perronFisherSameWitnessForwardEdge :
  ∀ {Multiplier : Set}
    (data : PerronFisherP33SameWitness Multiplier) → ∀ cutoff →
  Same.grossMargin (perronFisherToSameWitnessGram data)
    * Same.markedNormalizationAt (perronFisherToSameWitnessGram data) cutoff
    - Same.residualAt (perronFisherToSameWitnessGram data) cutoff
  ≤ Same.gramCostAt (perronFisherToSameWitnessGram data) cutoff
perronFisherSameWitnessForwardEdge data cutoff =
  perronFisherReserveAt data cutoff

perronFisherP33SameWitnessLevel : ProofLevel
perronFisherP33SameWitnessLevel = machineChecked

-- The indexed Perron/Fisher/P.33 source fields remain the only producer
-- obligation.  This level records the exact composition, not a promotion of
-- the Clay flag.
perronFisherP33PhysicalInstantiationLevel : ProofLevel
perronFisherP33PhysicalInstantiationLevel = conditional
