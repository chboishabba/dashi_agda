{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanP408SpectralWilsonCostWeldExact where

------------------------------------------------------------------------
-- P.408 SPECTRAL COST -> WILSON ENERGY WELD
--
-- Source calibration:
-- Wilson, Phys. Rev. D 10 (1974), 2445--2459,
-- DOI 10.1103/PhysRevD.10.2445;
-- Lüscher, Commun. Math. Phys. 54 (1977), 283--292,
-- DOI 10.1007/BF01614090.
--
-- DASHI contribution:
-- `YMOverlapCrossTransport` contains the exact rational mode algebra for the
-- complementary-arc midpoint.  This module packages that algebra as a
-- forward P.408-shaped object: the transported Gram cost and the Wilson
-- midpoint energy are definitionally different quantities, then identified
-- by the proved exact-cost theorem.  The literal normalization and reserve
-- are retained on the same object.
--
-- Scope boundary:
-- the mode list is not yet the interacting physical transfer family.  The
-- final physical producer must compile the actual moving marked witness into
-- this mode carrier uniformly.  No physical reserve is inferred here.
------------------------------------------------------------------------

open import Agda.Builtin.List using (List)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Rational.Base using (ℚ; _+_; _-_; _*_; _≤_)
open import Relation.Binary.PropositionalEquality using (sym; trans)

open import DASHI.Physics.YangMills.CompactLieProofLevel
import DASHI.Physics.YangMills.YMOverlapCrossTransport as Cross

record SpectralWilsonCostWeld : Set₁ where
  field
    modes : List Cross.Mode
    test : Cross.Mode → ℚ

    -- Literal P.408 marked normalization, retained rather than replaced by
    -- the spectral energy.
    D M epsilon residual grossMargin : ℚ
    literalNormalization : D ≡ M + epsilon

    -- This is the physical relative estimate once the actual source compiler
    -- has supplied it on the same marked witness.
    reserveToWilsonEnergy : grossMargin * D - residual
      ≤ Cross.energy modes

open SpectralWilsonCostWeld public

spectralWilsonEnergy : SpectralWilsonCostWeld → ℚ
spectralWilsonEnergy data = Cross.energy (modes data)

spectralTransportedGramCost : SpectralWilsonCostWeld → ℚ
spectralTransportedGramCost data =
  Cross.crossCost (modes data) (test data)

spectralCostEqualsWilsonEnergy :
  (data : SpectralWilsonCostWeld) →
  spectralTransportedGramCost data ≡ spectralWilsonEnergy data
spectralCostEqualsWilsonEnergy data =
  trans
    (Cross.exact-cost (modes data) (test data))
    (sym refl)

spectralReserveToTransportedGram :
  (data : SpectralWilsonCostWeld) →
  grossMargin data * D data - residual data
    ≤ spectralTransportedGramCost data
spectralReserveToTransportedGram data =
  trans
    (reserveToWilsonEnergy data)
    (spectralCostEqualsWilsonEnergy data)

spectralLiteralNormalization :
  (data : SpectralWilsonCostWeld) →
  D data ≡ M data + epsilon data
spectralLiteralNormalization data = literalNormalization data

spectralWilsonCostWeldLevel : ProofLevel
spectralWilsonCostWeldLevel = machineChecked

spectralWilsonCostWeldPhysicalInstantiationLevel : ProofLevel
spectralWilsonCostWeldPhysicalInstantiationLevel = conditional

