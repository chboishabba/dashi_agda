{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.YMClayP408PhysicalSameWitnessBidiExact where

------------------------------------------------------------------------
-- PHYSICAL SAME-WITNESS BIDI MIDDLE
--
-- Sources: Wilson, DOI 10.1103/PhysRevD.10.2445; Penrose,
-- DOI 10.1017/S0305004100030401. This module is a DASHI reconstruction and
-- extension; the source papers are not being credited with this formal proof.
--
-- One indexed object retains the physical quadratic, literal M+epsilon,
-- moving residual ledger, and literal m^T C^dagger m cost. The producer
-- fields are the remaining physical theorem; this file proves the weld once
-- that one object is supplied.
------------------------------------------------------------------------

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational.Base as ℚ using (ℚ; _≤_; _-_; _*)
open import Relation.Binary.PropositionalEquality using (subst; sym)

open import DASHI.Physics.YangMills.YMClayP408SameWitnessGramCertificateExact as Same

record PhysicalSameWitnessBidi : Set₁ where
  field
    witness : Same.SameWitnessGramCertificate
    physicalQuadraticAt : Nat → ℚ

    -- Forward edge, relative to the literal marked normalization and all
    -- residual components already stored in `witness`.
    physicalFloorAt : ∀ cutoff →
      Same.grossMargin witness * Same.markedNormalizationAt witness cutoff
      - Same.residualAt witness cutoff
      ≤ physicalQuadraticAt cutoff

    -- Intermediate-object identification on the same indexed witness.
    gramCostIsPhysicalQuadraticAt : ∀ cutoff →
      Same.gramCostAt witness cutoff ≡ physicalQuadraticAt cutoff

open PhysicalSameWitnessBidi public

physicalSameWitnessToGramCertificate :
  PhysicalSameWitnessBidi → Same.SameWitnessGramCertificate
physicalSameWitnessToGramCertificate data = record
  { markedNormalizationAt = Same.markedNormalizationAt (witness data)
  ; MAt = Same.MAt (witness data)
  ; epsilonAt = Same.epsilonAt (witness data)
  ; literalNormalizationAt = Same.literalNormalizationAt (witness data)
  ; movingResidualAt = Same.movingResidualAt (witness data)
  ; normalizationResidualAt = Same.normalizationResidualAt (witness data)
  ; collectiveResidualAt = Same.collectiveResidualAt (witness data)
  ; orderedLimitResidualAt = Same.orderedLimitResidualAt (witness data)
  ; residualAt = Same.residualAt (witness data)
  ; residualIdentity = Same.residualIdentity (witness data)
  ; grossMargin = Same.grossMargin (witness data)
  ; residualRate = Same.residualRate (witness data)
  ; grossMarginPositive = Same.grossMarginPositive (witness data)
  ; residualRateBelowGross = Same.residualRateBelowGross (witness data)
  ; residualBudgetAt = Same.residualBudgetAt (witness data)
  ; gramCostAt = Same.gramCostAt (witness data)
  ; gramVisibilityAt = λ cutoff →
      let floor = physicalFloorAt data cutoff
      in subst
        (λ value →
          Same.grossMargin (witness data)
            * Same.markedNormalizationAt (witness data) cutoff
            - Same.residualAt (witness data) cutoff ≤ value)
        (sym (gramCostIsPhysicalQuadraticAt data cutoff))
        floor
  }

physicalSameWitnessForwardEdge :
  (data : PhysicalSameWitnessBidi) → ∀ cutoff →
  Same.grossMargin (witness data)
    * Same.markedNormalizationAt (witness data) cutoff
    - Same.residualAt (witness data) cutoff
  ≤ Same.gramCostAt (witness data) cutoff
physicalSameWitnessForwardEdge data cutoff =
  Same.sameWitnessReserveIsGramCostBound
    (physicalSameWitnessToGramCertificate data) cutoff

physicalSameWitnessBidiMiddle :
  (data : PhysicalSameWitnessBidi) → ∀ cutoff →
  Same.grossMargin (witness data)
    * Same.markedNormalizationAt (witness data) cutoff
    - Same.residualAt (witness data) cutoff
  ≤ Same.gramCostAt (witness data) cutoff
physicalSameWitnessBidiMiddle = physicalSameWitnessForwardEdge

physicalSameWitnessBidiLevel : Set₁
physicalSameWitnessBidiLevel = PhysicalSameWitnessBidi
