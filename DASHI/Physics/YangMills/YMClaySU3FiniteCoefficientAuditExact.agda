{-# OPTIONS --safe #-}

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
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.List.Base using (List; []; _∷_; length)
open import DASHI.Physics.YangMills.CompactLieProofLevel using
  ( ProofLevel; machineChecked; conditional )
import DASHI.Physics.YangMills.YMClaySU3GellMann136BindingExact as GM

data CoefficientClass : Set where
  unitCoefficient halfCoefficient rootThreeHalfCoefficient :
    CoefficientClass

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

supportOrbit123 :
  AntisymmetricSupportOrbit
supportOrbit123 = support-orbit unitCoefficient GM.axis1 GM.axis2 GM.axis3

supportOrbit147 :
  AntisymmetricSupportOrbit
supportOrbit147 = support-orbit halfCoefficient GM.axis1 GM.axis4 GM.axis7

supportOrbit246 :
  AntisymmetricSupportOrbit
supportOrbit246 = support-orbit halfCoefficient GM.axis2 GM.axis4 GM.axis6

supportOrbit257 :
  AntisymmetricSupportOrbit
supportOrbit257 = support-orbit halfCoefficient GM.axis2 GM.axis5 GM.axis7

supportOrbit345 :
  AntisymmetricSupportOrbit
supportOrbit345 = support-orbit halfCoefficient GM.axis3 GM.axis4 GM.axis5

supportOrbit156 :
  AntisymmetricSupportOrbit
supportOrbit156 = support-orbit halfCoefficient GM.axis1 GM.axis5 GM.axis6

supportOrbit367 :
  AntisymmetricSupportOrbit
supportOrbit367 = support-orbit halfCoefficient GM.axis3 GM.axis6 GM.axis7

supportOrbit458 :
  AntisymmetricSupportOrbit
supportOrbit458 =
  support-orbit rootThreeHalfCoefficient GM.axis4 GM.axis5 GM.axis8

supportOrbit678 :
  AntisymmetricSupportOrbit
supportOrbit678 =
  support-orbit rootThreeHalfCoefficient GM.axis6 GM.axis7 GM.axis8

gellMannNineSupportOrbits : List AntisymmetricSupportOrbit
gellMannNineSupportOrbits =
  supportOrbit123 ∷
  supportOrbit147 ∷
  supportOrbit246 ∷
  supportOrbit257 ∷
  supportOrbit345 ∷
  supportOrbit156 ∷
  supportOrbit367 ∷
  supportOrbit458 ∷
  supportOrbit678 ∷
  []

supportOrbitCount : Nat
supportOrbitCount = 9

supportOrbitCountWitness : supportOrbitCount ≡ 9
supportOrbitCountWitness = refl

-- Every antisymmetric orbit contributes six signed permutations.
supportEntryCount : Nat
supportEntryCount = supportOrbitCount * 6

supportEntryCountWitness : supportEntryCount ≡ 54
supportEntryCountWitness = refl

sumCoefficientSquareNumerators :
  List AntisymmetricSupportOrbit → Nat
sumCoefficientSquareNumerators [] = 0
sumCoefficientSquareNumerators (orbit ∷ orbits) =
  coefficientSquareNumerator (orbitCoefficient orbit)
  + sumCoefficientSquareNumerators orbits

gellMannCoefficientSquareNumeratorSum : Nat
gellMannCoefficientSquareNumeratorSum =
  sumCoefficientSquareNumerators gellMannNineSupportOrbits * 6

gellMannCoefficientSquareNumeratorSumWitness :
  gellMannCoefficientSquareNumeratorSum ≡ 120
gellMannCoefficientSquareNumeratorSumWitness = refl

-- The 54-entry table and the nine-orbit presentation have the same finite
-- support cardinality.  This is the exact finite bridge; coefficient signs
-- and the literal scalar interpretation remain separate fields.
gellMannSupportCardinalityBridge :
  length GM.gellMann54EntryTable
  ≡ supportEntryCount
gellMannSupportCardinalityBridge = refl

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
  (orbit : AntisymmetricSupportOrbit) →
  OrbitPermutationWitness
orbitPermutationWitness orbit =
  orbit-permutation-witness orbit
    (ijk ∷ ikj ∷ jik ∷ jki ∷ kij ∷ kji ∷ [])
    refl

allNineOrbitPermutationWitnesses :
  List OrbitPermutationWitness
allNineOrbitPermutationWitnesses =
  orbitPermutationWitness supportOrbit123 ∷
  orbitPermutationWitness supportOrbit147 ∷
  orbitPermutationWitness supportOrbit246 ∷
  orbitPermutationWitness supportOrbit257 ∷
  orbitPermutationWitness supportOrbit345 ∷
  orbitPermutationWitness supportOrbit156 ∷
  orbitPermutationWitness supportOrbit367 ∷
  orbitPermutationWitness supportOrbit458 ∷
  orbitPermutationWitness supportOrbit678 ∷
  []

gellMannSupportOrbitsLevel : ProofLevel
gellMannSupportOrbitsLevel = machineChecked

gellMannCoefficientSquareAccountingLevel : ProofLevel
gellMannCoefficientSquareAccountingLevel = machineChecked

gellMannPermutationWitnessLevel : ProofLevel
gellMannPermutationWitnessLevel = machineChecked

-- The 136-mode lift is a finite multiplicity statement only here:
-- 17 block slots × 8 tangent coordinates = 136.  It is not a Wilson
-- Hessian coercivity theorem.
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
