{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanP408WilsonSignedCurlReserveExact where

------------------------------------------------------------------------
-- P.408 SIGNED CURL RESERVE: THE BIDI MIDDLE
--
-- Sources:
-- Wilson, "Confinement of Quarks", Phys. Rev. D 10 (1974), 2445--2459,
-- DOI: 10.1103/PhysRevD.10.2445.
-- Bałaban, "Propagators for Lattice Gauge Theories in a Background Field",
-- Commun. Math. Phys. 99 (1985), 389--434,
-- DOI: 10.1007/BF01240355.
--
-- DASHI contribution:
-- This is the exact intermediate object joining the forward flat-curl
-- estimate to the backward signed Wilson-defect estimate on one physical
-- witness.  It does not replace either analytic producer and it does not
-- identify a different feature carrier.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; -_; _≤_)
import Data.Rational.Properties as ℚP
import Data.Rational.Tactic.RingSolver as ℚRing
open import Relation.Binary.PropositionalEquality using (subst; sym; trans)

open import DASHI.Physics.YangMills.CompactLieProofLevel
import DASHI.Physics.YangMills.BalabanP33PhysicalSU2FiniteCoordinatesExact as Coordinates
import DASHI.Physics.YangMills.BalabanP33PhysicalFlatWilsonCurlIdentificationExact as Flat
import DASHI.Physics.YangMills.BalabanP33PhysicalWilsonSignedGlobalExact as Signed
import DASHI.Physics.YangMills.BalabanP33PhysicalRationalWilsonPlaquetteJetExact as Wilson

------------------------------------------------------------------------
-- Algebraic BIDI middle.
------------------------------------------------------------------------

signedCurlReserve :
  ∀ p defectBudget normSq flatEnergy signedDefect →
  p * normSq ≤ flatEnergy →
  - (defectBudget * normSq) ≤ signedDefect →
  (p - defectBudget) * normSq ≤ flatEnergy + signedDefect
signedCurlReserve p defectBudget normSq flatEnergy signedDefect
    curlLower defectLower =
  subst
    (λ lower → lower ≤ flatEnergy + signedDefect)
    (ℚRing.solve-∀ p defectBudget normSq)
    (ℚP.+-mono-≤ curlLower defectLower)

------------------------------------------------------------------------
-- Original-Wilson same-witness square.
------------------------------------------------------------------------

record PhysicalWilsonSignedCurlReserveInput : Set₁ where
  field
    background : Wilson.RationalSU2Background4
    fieldValue : Coordinates.PhysicalSU2BondField4
    normSq : ℚ
    curlFloor defectBudget : ℚ

    normSqIsPhysical :
      normSq ≡ Coordinates.physicalSU2BondNormSq fieldValue

    flatCurlLower :
      curlFloor * normSq ≤ Flat.flatWilsonEnergy fieldValue

    signedDefectLower :
      - (defectBudget * normSq)
      ≤ Wilson.physicalWilsonDefect background fieldValue

    curlMinusDefectPositive :
      0ℚ ≤ curlFloor - defectBudget

open PhysicalWilsonSignedCurlReserveInput public

physicalWilsonEnergySplit :
  ∀ (data : PhysicalWilsonSignedCurlReserveInput) →
  Wilson.physicalWilsonSecondVariation
      (background data) (fieldValue data)
  ≡ Flat.flatWilsonEnergy (fieldValue data)
    + Wilson.physicalWilsonDefect (background data) (fieldValue data)
physicalWilsonEnergySplit data =
  trans
    (ℚRing.solve-∀
      (Wilson.physicalWilsonSecondVariation
        (background data) (fieldValue data))
      (Flat.flatWilsonEnergy (fieldValue data)))
    (cong
      (λ value → Flat.flatWilsonEnergy (fieldValue data) + value)
      (sym
        (Wilson.physicalWilsonDefectIsBackgroundMinusFlatCurl
          (background data) (fieldValue data))))

physicalWilsonSignedCurlReserve :
  ∀ (data : PhysicalWilsonSignedCurlReserveInput) →
  (curlFloor data - defectBudget data) * normSq data
  ≤ Wilson.physicalWilsonSecondVariation
      (background data) (fieldValue data)
physicalWilsonSignedCurlReserve data =
  subst
    (λ value →
      (curlFloor data - defectBudget data) * normSq data ≤ value)
    (sym (physicalWilsonEnergySplit data))
    (signedCurlReserve
      (curlFloor data)
      (defectBudget data)
      (normSq data)
      (Flat.flatWilsonEnergy (fieldValue data))
      (Wilson.physicalWilsonDefect (background data) (fieldValue data))
      (flatCurlLower data)
      (signedDefectLower data))

------------------------------------------------------------------------
-- The exact P.33 Wilson-only margin arithmetic.
------------------------------------------------------------------------

p33MinusSharpWilsonBudgetPositive :
  0ℚ ≤ (+ 1 / 32) - (+ 13 / 196608)
p33MinusSharpWilsonBudgetPositive =
  ℚP.nonNegative⁻¹ (+ 6131 / 196608)

p33MinusSharpWilsonBudgetExact :
  (+ 1 / 32) - (+ 13 / 196608) ≡ (+ 6131 / 196608)
p33MinusSharpWilsonBudgetExact = ℚRing.solve []

p408SignedCurlReserveLevel : ProofLevel
p408SignedCurlReserveLevel = machineChecked

------------------------------------------------------------------------
-- Promotion boundary: a caller still has to supply the same-witness
-- identification from this Wilson energy reserve to the marked Gram cost.
------------------------------------------------------------------------

p408SignedCurlReserveScope : ProofLevel
p408SignedCurlReserveScope = conditional
