{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanP408PhysicalWilsonReserveReductionExact where

------------------------------------------------------------------------
-- P.408 PHYSICAL-WILSON RESERVE REDUCTION
--
-- Primary sources:
--
-- * K. G. Wilson, "Confinement of Quarks", Physical Review D 10 (1974),
--   2445--2459. DOI: 10.1103/PhysRevD.10.2445.
-- * T. Bałaban, "Propagators for Lattice Gauge Theories in a Background
--   Field", Communications in Mathematical Physics 99 (1985), 389--434.
--   DOI: 10.1007/BF01240355.
--
-- DASHI contribution:
--
-- The repository already proves a positive physical Wilson/Hessian floor on
-- the same-background tangent carrier. This module states how that floor
-- would discharge the P.408 reserve under a stronger calibration route. The
-- bridge deliberately left as a field is the object identity
--
--   gramCost = physical Wilson quadratic energy
--
-- for the same moving marked witness and the literal marked normalization.
--
-- Important scope correction: P.408's gramCostAt is a feature-Gram
-- pseudoinverse quantity. The existing Wilson Hessian theorem is not an
-- equality with that quantity. The calibration record below therefore names
-- the required Wilson-Hessian/feature-Gram identification explicitly; it is
-- not supplied by the existing Wilson modules.
-- No conditional constructor is hidden here: until that identity is supplied
-- this module is a reduction theorem, not a Clay completion certificate.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.Nat using (Nat)
open import Data.Rational.Base as ℚ using
  (ℚ; 0ℚ; _+_; _-_; _*_; _≤_; nonNegative)
import Data.Rational.Properties as ℚP
import Data.Rational.Tactic.RingSolver as ℚRing
open import Relation.Binary.PropositionalEquality using (subst; sym)

record PhysicalWilsonReserveCalibration : Set₁ where
  field
    grossMargin physicalFloor : ℚ
    markedNormalizationAt residualAt gramCostAt physicalQuadraticAt : Nat → ℚ

    grossMarginNonnegative : 0ℚ ≤ grossMargin
    physicalFloorDominatesGross : grossMargin ≤ physicalFloor

    markedNormalizationNonnegative :
      ∀ cutoff → 0ℚ ≤ markedNormalizationAt cutoff
    residualNonnegative : ∀ cutoff → 0ℚ ≤ residualAt cutoff

    -- Existing physical Wilson floor, transported to the marked
    -- normalization used by the P.408 middle object.
    physicalFloorAt : ∀ cutoff →
      physicalFloor * markedNormalizationAt cutoff
      ≤ physicalQuadraticAt cutoff

    -- Required same-object seam/Gram identification. This is the genuine
    -- P0 weld for this stronger route; it is not inferred from either side
    -- separately.
    gramIsPhysicalWilsonAt : ∀ cutoff →
      gramCostAt cutoff ≡ physicalQuadraticAt cutoff

open PhysicalWilsonReserveCalibration public

grossTimesMarkedBelowFloorTimesMarked :
  (data : PhysicalWilsonReserveCalibration) → ∀ cutoff →
  grossMargin data * markedNormalizationAt data cutoff
  ≤ physicalFloor data * markedNormalizationAt data cutoff
grossTimesMarkedBelowFloorTimesMarked data cutoff =
  let
    instance
      markedNN =
        nonNegative (markedNormalizationNonnegative data cutoff)
  in
  ℚP.*-monoʳ-≤-nonNeg
    (markedNormalizationAt data cutoff)
    (physicalFloorDominatesGross data)

reserveBelowGrossTimesMarked :
  (data : PhysicalWilsonReserveCalibration) → ∀ cutoff →
  grossMargin data * markedNormalizationAt data cutoff
    - residualAt data cutoff
  ≤ grossMargin data * markedNormalizationAt data cutoff
reserveBelowGrossTimesMarked data cutoff =
  let
    residualNegated :
      - residualAt data cutoff ≤ 0ℚ
    residualNegated =
      subst
        (λ right → - residualAt data cutoff ≤ right)
        (ℚRing.solve [])
        (ℚP.neg-antimono-≤ (residualNonnegative data cutoff))

    added :
      grossMargin data * markedNormalizationAt data cutoff
        + (- residualAt data cutoff)
      ≤ grossMargin data * markedNormalizationAt data cutoff + 0ℚ
    added = ℚP.+-mono-≤ ℚP.≤-refl residualNegated
  in
  subst
    (λ value → value ≤ grossMargin data * markedNormalizationAt data cutoff)
    (ℚRing.solve-∀
      (grossMargin data)
      (markedNormalizationAt data cutoff)
      (residualAt data cutoff))
    added

physicalWilsonReserveFromCalibration :
  (data : PhysicalWilsonReserveCalibration) → ∀ cutoff →
  grossMargin data * markedNormalizationAt data cutoff
    - residualAt data cutoff
  ≤ gramCostAt data cutoff
physicalWilsonReserveFromCalibration data cutoff =
  ℚP.≤-trans
    (reserveBelowGrossTimesMarked data cutoff)
    (ℚP.≤-trans
      (grossTimesMarkedBelowFloorTimesMarked data cutoff)
      (subst
        (λ value →
          physicalFloor data * markedNormalizationAt data cutoff ≤ value)
        (sym (gramIsPhysicalWilsonAt data cutoff))
        (physicalFloorAt data cutoff)))

-- Exact P.408 reserve shape once the calibration record is instantiated by
-- the physical Wilson construction.
physicalWilsonReserveReductionLevel : Set₁
physicalWilsonReserveReductionLevel = PhysicalWilsonReserveCalibration

