{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanP408WilsonBackgroundCurlDecompositionExact where

------------------------------------------------------------------------
-- P.408 BACKGROUND WILSON / FLAT CURL DECOMPOSITION
--
-- Sources:
-- Wilson, "Confinement of Quarks", Phys. Rev. D 10 (1974), 2445--2459,
-- DOI: 10.1103/PhysRevD.10.2445.
-- Bałaban, "Propagators for Lattice Gauge Theories in a Background Field",
-- Commun. Math. Phys. 99 (1985), 389--434, DOI: 10.1007/BF01240355.
--
-- DASHI contribution:
-- The non-flat physical Wilson Hessian is not identified with the flat curl
-- energy.  Instead it is represented by the exact affine square
--
--   background Hessian = flat curl energy + signed Wilson defect.
--
-- This is the correct forward edge for a moving-background bidi construction:
-- the defect is retained as a signed source term and must later be paid by a
-- physical budget.  No positivity of the defect is inferred here.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational.Base using (ℚ; _+_; _-_)
import Data.Rational.Tactic.RingSolver as ℚRing
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)

open import DASHI.Physics.YangMills.CompactLieProofLevel
import DASHI.Physics.YangMills.BalabanP33PhysicalSU2FiniteCoordinatesExact as Coordinates
import DASHI.Physics.YangMills.BalabanP33PhysicalRationalWilsonPlaquetteJetExact as Wilson
import DASHI.Physics.YangMills.BalabanP33PhysicalFlatWilsonCurlIdentificationExact as Flat

record PhysicalWilsonBackgroundCurlDecomposition : Set₁ where
  field
    background : Wilson.RationalSU2Background4
    fieldValue : Coordinates.PhysicalSU2BondField4

    backgroundEnergy flatCurlEnergy signedDefect : ℚ

    backgroundEnergyIsPhysical :
      backgroundEnergy
      ≡ Wilson.physicalWilsonSecondVariation background fieldValue

    flatCurlEnergyIsPhysical :
      flatCurlEnergy ≡ Flat.flatWilsonEnergy fieldValue

    signedDefectIsPhysical :
      signedDefect ≡ Wilson.physicalWilsonDefect background fieldValue

open PhysicalWilsonBackgroundCurlDecomposition public

physicalWilsonBackgroundCurlDecomposition :
  Wilson.RationalSU2Background4 →
  Coordinates.PhysicalSU2BondField4 →
  PhysicalWilsonBackgroundCurlDecomposition
physicalWilsonBackgroundCurlDecomposition backgroundValue fieldValueValue =
  record
  { background = backgroundValue
  ; fieldValue = fieldValueValue
  ; backgroundEnergy =
      Wilson.physicalWilsonSecondVariation backgroundValue fieldValueValue
  ; flatCurlEnergy = Flat.flatWilsonEnergy fieldValueValue
  ; signedDefect = Wilson.physicalWilsonDefect backgroundValue fieldValueValue
  ; backgroundEnergyIsPhysical = refl
  ; flatCurlEnergyIsPhysical = refl
  ; signedDefectIsPhysical = refl
  }

backgroundEnergyEqualsCurlPlusDefect :
  (data : PhysicalWilsonBackgroundCurlDecomposition) →
  backgroundEnergy data
  ≡ flatCurlEnergy data + signedDefect data
backgroundEnergyEqualsCurlPlusDefect data =
  trans
    (backgroundEnergyIsPhysical data)
    (trans
      (let
        physicalEnergy =
          Wilson.physicalWilsonSecondVariation
            (background data) (fieldValue data)
        flatEnergy = Flat.flatWilsonEnergy (fieldValue data)

        raw : physicalEnergy ≡ flatEnergy + (physicalEnergy - flatEnergy)
        raw = ℚRing.solve-∀ physicalEnergy flatEnergy

        defectReplacement :
          flatEnergy + (physicalEnergy - flatEnergy)
          ≡ flatEnergy + signedDefect data
        defectReplacement =
          cong
            (λ value → flatEnergy + value)
            (trans
              (sym
                (Wilson.physicalWilsonDefectIsBackgroundMinusFlatCurl
                  (background data) (fieldValue data)))
              (sym (signedDefectIsPhysical data)))

        curlReplacement :
          flatEnergy + signedDefect data
          ≡ flatCurlEnergy data + signedDefect data
        curlReplacement =
          cong (λ value → value + signedDefect data)
            (sym (flatCurlEnergyIsPhysical data))
      in trans raw (trans defectReplacement curlReplacement)))

physicalWilsonBackgroundCurlDecompositionLevel : ProofLevel
physicalWilsonBackgroundCurlDecompositionLevel = machineChecked
