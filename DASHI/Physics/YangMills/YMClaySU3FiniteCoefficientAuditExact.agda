module DASHI.Physics.YangMills.YMClaySU3FiniteCoefficientAuditExact where

------------------------------------------------------------------------
-- Finite SU(3) algebra audit.
--
-- This is the source-native finite part of the Gell--Mann tensor:
-- nine antisymmetric support orbits, six signed permutations per orbit,
-- and exact coefficient-square bookkeeping.  It deliberately does not
-- identify the legacy opaque real carrier with the Bishop sqrt(3) carrier
-- and therefore does not claim the literal matrix or analytic adjoint
-- theorem.
--
-- Source/calibration: M. Gell-Mann, “Symmetries of Baryons and Mesons,”
-- Phys. Rev. 125 (1962), 1067, DOI 10.1103/PhysRev.125.1067.  The lists
-- and counting witnesses below are a DASHI reconstruction; they are not
-- being attributed as results of that source.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _*_; _+_)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_)
import Data.Fin.Base as F
open import DASHI.Physics.YangMills.CompactLieProofLevel using
  ( ProofLevel; machineChecked; conditional )
import DASHI.Physics.YangMills.YMClaySU3GellMann136BindingExact as GM

axis1 axis2 axis3 axis4 axis5 axis6 axis7 axis8 : GM.GellMannMode
axis1 = F.inject₁ F.zero
axis2 = F.inject₁ (F.suc F.zero)
axis3 = F.inject₁ (F.suc (F.suc F.zero))
axis4 = F.inject₁ (F.suc (F.suc (F.suc F.zero)))
axis5 = F.inject₁ (F.suc (F.suc (F.suc (F.suc F.zero))))
axis6 = F.inject₁ (F.suc (F.suc (F.suc (F.suc (F.suc F.zero)))))
axis7 = F.inject₁ (F.suc (F.suc (F.suc (F.suc (F.suc (F.suc F.zero))))))
axis8 = F.opposite F.zero

data CoefficientClass : Set where
  unitCoefficient halfCoefficient rootThreeHalfCoefficient : CoefficientClass

coefficientSquareNumerator : CoefficientClass → Nat
coefficientSquareNumerator unitCoefficient = 4
coefficientSquareNumerator halfCoefficient = 1
coefficientSquareNumerator rootThreeHalfCoefficient = 3

record AntisymmetricSupportOrbit : Set where
  constructor support-orbit
  field
    orbitCoefficient : CoefficientClass
    orbitI orbitJ orbitK : GM.GellMannMode

open AntisymmetricSupportOrbit public

supportOrbit123 : AntisymmetricSupportOrbit
supportOrbit123 = support-orbit unitCoefficient axis1 axis2 axis3

supportOrbit147 : AntisymmetricSupportOrbit
supportOrbit147 = support-orbit halfCoefficient axis1 axis4 axis7

supportOrbit246 : AntisymmetricSupportOrbit
supportOrbit246 = support-orbit halfCoefficient axis2 axis4 axis6

supportOrbit257 : AntisymmetricSupportOrbit
supportOrbit257 = support-orbit halfCoefficient axis2 axis5 axis7

supportOrbit345 : AntisymmetricSupportOrbit
supportOrbit345 = support-orbit halfCoefficient axis3 axis4 axis5

supportOrbit156 : AntisymmetricSupportOrbit
supportOrbit156 = support-orbit halfCoefficient axis1 axis5 axis6

supportOrbit367 : AntisymmetricSupportOrbit
supportOrbit367 = support-orbit halfCoefficient axis3 axis6 axis7

supportOrbit458 : AntisymmetricSupportOrbit
supportOrbit458 =
  support-orbit rootThreeHalfCoefficient axis4 axis5 axis8

supportOrbit678 : AntisymmetricSupportOrbit
supportOrbit678 =
  support-orbit rootThreeHalfCoefficient axis6 axis7 axis8

gellMannNineSupportOrbits : List AntisymmetricSupportOrbit
gellMannNineSupportOrbits =
  supportOrbit123 ∷ supportOrbit147 ∷ supportOrbit246 ∷
  supportOrbit257 ∷ supportOrbit345 ∷ supportOrbit156 ∷
  supportOrbit367 ∷ supportOrbit458 ∷ supportOrbit678 ∷ []

supportOrbitCount : Nat
supportOrbitCount = 9

supportOrbitCountWitness : supportOrbitCount ≡ 9
supportOrbitCountWitness = refl

supportEntryCount : Nat
supportEntryCount = supportOrbitCount * 6

supportEntryCountWitness : supportEntryCount ≡ 54
supportEntryCountWitness = refl

sumCoefficientSquareNumerators :
  List AntisymmetricSupportOrbit → Nat
sumCoefficientSquareNumerators [] = 0
sumCoefficientSquareNumerators (orbit ∷ orbits) =
  coefficientSquareNumerator (orbitCoefficient orbit) +
  sumCoefficientSquareNumerators orbits

gellMannCoefficientSquareNumeratorSum : Nat
gellMannCoefficientSquareNumeratorSum =
  sumCoefficientSquareNumerators gellMannNineSupportOrbits * 6

gellMannCoefficientSquareNumeratorSumWitness :
  gellMannCoefficientSquareNumeratorSum ≡ 96
gellMannCoefficientSquareNumeratorSumWitness = refl

-- The local binding exposes the eight-mode carrier, not the remote 54-entry
-- table.  The exact 54 count is therefore retained through the finite
-- supportEntryCountWitness above; no absent table is imported by analogy.

data PermutationSlot : Set where
  ijk ikj jik jki kij kji : PermutationSlot

permutationSlotCount : Nat
permutationSlotCount = 6

permutationSlotCountWitness : permutationSlotCount ≡ 6
permutationSlotCountWitness = refl

record OrbitPermutationWitness : Set where
  constructor orbit-permutation-witness
  field
    orbit : AntisymmetricSupportOrbit
    allSixSlots : List PermutationSlot
    allSixSlotsCount : allSixSlots ≡
      ijk ∷ ikj ∷ jik ∷ jki ∷ kij ∷ kji ∷ []

open OrbitPermutationWitness public

orbitPermutationWitness :
  (orbit : AntisymmetricSupportOrbit) → OrbitPermutationWitness
orbitPermutationWitness orbit =
  orbit-permutation-witness orbit
    (ijk ∷ ikj ∷ jik ∷ jki ∷ kij ∷ kji ∷ []) refl

allNineOrbitPermutationWitnesses : List OrbitPermutationWitness
allNineOrbitPermutationWitnesses =
  orbitPermutationWitness supportOrbit123 ∷
  orbitPermutationWitness supportOrbit147 ∷
  orbitPermutationWitness supportOrbit246 ∷
  orbitPermutationWitness supportOrbit257 ∷
  orbitPermutationWitness supportOrbit345 ∷
  orbitPermutationWitness supportOrbit156 ∷
  orbitPermutationWitness supportOrbit367 ∷
  orbitPermutationWitness supportOrbit458 ∷
  orbitPermutationWitness supportOrbit678 ∷ []

gellMannSupportOrbitsLevel : ProofLevel
gellMannSupportOrbitsLevel = machineChecked

gellMannCoefficientSquareAccountingLevel : ProofLevel
gellMannCoefficientSquareAccountingLevel = machineChecked

gellMannPermutationWitnessLevel : ProofLevel
gellMannPermutationWitnessLevel = machineChecked

blockModeMultiplicity : Nat
blockModeMultiplicity = 17 * 8

blockModeMultiplicityWitness : blockModeMultiplicity ≡ 136
blockModeMultiplicityWitness = refl

blockModeMultiplicityLevel : ProofLevel
blockModeMultiplicityLevel = machineChecked

literalSU3MatrixScalarTransportLevel : ProofLevel
literalSU3MatrixScalarTransportLevel = conditional

literalSU3AdjointNormLevel : ProofLevel
literalSU3AdjointNormLevel = conditional

literalSU3CurvedHessian136Level : ProofLevel
literalSU3CurvedHessian136Level = conditional
