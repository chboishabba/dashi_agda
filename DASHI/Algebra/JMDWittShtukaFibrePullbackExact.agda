module DASHI.Algebra.JMDWittShtukaFibrePullbackExact where

------------------------------------------------------------------------
-- JMD WITT/SHTUKA FIBRE PULLBACK CONSUMER
--
-- This is the integration layer for the JMD conversation of 23 December
-- 2026. It deliberately does not define a second digit tower. It consumes
-- the repository's existing RecursiveFibreTower, PhaseEnrichedTrit,
-- Base369ZeroFibre, and tetration owners.
--
-- Attribution:
--   JMD supplies the motivating reading: 2=(2,0,...) and 3=(0,1,...), with
--   2*3=(0,2,...) and a complete self-similar fibre retained beneath the
--   observed first digit. The source ownership of the underlying fibre,
--   refinement, balanced-trit, and tetration machinery remains DASHI's prior
--   repository work and its original external sources.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.String using (String)

import DASHI.Algebra.BalancedTernary as BT
import Base369 as Base
import DASHI.Cognition.Base369ZeroFibre as Base369
import DASHI.Cognition.PhaseEnrichedTrit as Phase
import DASHI.Cognition.RecursiveFibreTower as Tower

------------------------------------------------------------------------
-- Existing repository interpretation of the residue 2 in F3.

twoResidue : BT.Trit
twoResidue = BT.neg

twoResidueIsBase369High :
  Base369.triToBalanced Base.tri-high ≡ twoResidue
twoResidueIsBase369High = refl

twoFibre :
  ∀ {level : Nat} →
  Tower.RecursivePhaseFibre level →
  Set
twoFibre state = Tower.observeBase state ≡ twoResidue

twoAtBase : twoFibre (Tower.baseState twoResidue)
twoAtBase = refl

------------------------------------------------------------------------
-- Pull the complete observed fibre upward through the existing refinement
-- constructor. The phase is retained; it is not collapsed into the base trit.

pullTwoFibre :
  ∀ {level : Nat}
  (state : Tower.RecursivePhaseFibre level) →
  twoFibre state →
  Phase.Phase3 →
  Tower.RecursivePhaseFibre (suc level)
pullTwoFibre state witness phase = Tower.refineState state phase

pullTwoFibreProjects :
  ∀ {level : Nat}
  (state : Tower.RecursivePhaseFibre level)
  (witness : twoFibre state)
  (phase : Phase.Phase3) →
  Tower.projectOneLevel (pullTwoFibre state witness phase) ≡ state
pullTwoFibreProjects state witness phase = refl

pullTwoFibreRemainsTwo :
  ∀ {level : Nat}
  (state : Tower.RecursivePhaseFibre level)
  (witness : twoFibre state)
  (phase : Phase.Phase3) →
  twoFibre (pullTwoFibre state witness phase)
pullTwoFibreRemainsTwo state witness phase = witness

------------------------------------------------------------------------
-- Finite digit/shift bridge.
--
-- This is the missing bridge, not a new Witt-vector implementation. The
-- first two coordinates are a finite address chart for the existing fibre:
-- the first coordinate is the marked residue and the second coordinate is
-- the retained phase slot. Multiplication by the base is represented by
-- the finite shift of the address, while the RecursivePhaseFibre tail
-- remains the semantic carrier underneath the chart.
------------------------------------------------------------------------

record TwoDigitAddress : Set where
  constructor twoDigitAddress
  field
    firstDigit  : Nat
    secondDigit : Nat

open TwoDigitAddress public

phaseDigit : Phase.Phase3 → Nat
phaseDigit Phase.phase0 = zero
phaseDigit Phase.phase1 = suc zero
phaseDigit Phase.phase2 = suc (suc zero)

twoAddress : TwoDigitAddress
twoAddress = twoDigitAddress 2 zero

threeAddress : TwoDigitAddress
threeAddress = twoDigitAddress zero (suc zero)

phaseAddress : Phase.Phase3 → TwoDigitAddress
phaseAddress phase = twoDigitAddress 2 (phaseDigit phase)

shiftByThree : TwoDigitAddress → TwoDigitAddress
shiftByThree (twoDigitAddress first second) =
  twoDigitAddress zero first

sixAddress : TwoDigitAddress
sixAddress = shiftByThree twoAddress

twoAddressIsTwoZero : twoAddress ≡ twoDigitAddress 2 zero
twoAddressIsTwoZero = refl

threeAddressIsZeroOne : threeAddress ≡ twoDigitAddress zero (suc zero)
threeAddressIsZeroOne = refl

phaseAddressHasMarkedFirstDigit :
  (phase : Phase.Phase3) → firstDigit (phaseAddress phase) ≡ 2
phaseAddressHasMarkedFirstDigit phase = refl

phaseAddressRetainsSecondDigit :
  (phase : Phase.Phase3) → secondDigit (phaseAddress phase) ≡ phaseDigit phase
phaseAddressRetainsSecondDigit phase = refl

shiftByThreeMovesFirstDigit :
  (address : TwoDigitAddress) → firstDigit (shiftByThree address) ≡ zero
shiftByThreeMovesFirstDigit (twoDigitAddress first second) = refl

shiftByThreeRetainsMarkedDigit :
  (address : TwoDigitAddress) → secondDigit (shiftByThree address) ≡ firstDigit address
shiftByThreeRetainsMarkedDigit (twoDigitAddress first second) = refl

twoShiftIsSix : shiftByThree twoAddress ≡ twoDigitAddress zero 2
twoShiftIsSix = refl

sixAddressIsZeroTwo : sixAddress ≡ twoDigitAddress zero 2
sixAddressIsZeroTwo = refl

phaseAddressShift :
  (phase : Phase.Phase3) → shiftByThree (phaseAddress phase) ≡ twoDigitAddress zero 2
phaseAddressShift Phase.phase0 = refl
phaseAddressShift Phase.phase1 = refl
phaseAddressShift Phase.phase2 = refl

------------------------------------------------------------------------
-- The three phase branches are explicit points in the same fibre.

twoPhase0 : Tower.RecursivePhaseFibre 1
twoPhase0 = pullTwoFibre (Tower.baseState twoResidue) twoAtBase Phase.phase0

twoPhase1 : Tower.RecursivePhaseFibre 1
twoPhase1 = pullTwoFibre (Tower.baseState twoResidue) twoAtBase Phase.phase1

twoPhase2 : Tower.RecursivePhaseFibre 1
twoPhase2 = pullTwoFibre (Tower.baseState twoResidue) twoAtBase Phase.phase2

twoPhase0Projects :
  Tower.projectOneLevel twoPhase0 ≡ Tower.baseState twoResidue
twoPhase0Projects = refl

twoPhase1Projects :
  Tower.projectOneLevel twoPhase1 ≡ Tower.baseState twoResidue
twoPhase1Projects = refl

twoPhase2Projects :
  Tower.projectOneLevel twoPhase2 ≡ Tower.baseState twoResidue
twoPhase2Projects = refl

------------------------------------------------------------------------
-- The phase coordinate is the retained second digit. The three branches
-- therefore witness (0,2,phase) rather than a single collapsed point.

refinedPhase :
  ∀ {level : Nat} →
  Tower.RecursivePhaseFibre (suc level) →
  Phase.Phase3
refinedPhase (Tower.refineState state phase) = phase

twoPhase0HasSecondDigit : refinedPhase twoPhase0 ≡ Phase.phase0
twoPhase0HasSecondDigit = refl

twoPhase1HasSecondDigit : refinedPhase twoPhase1 ≡ Phase.phase1
twoPhase1HasSecondDigit = refl

twoPhase2HasSecondDigit : refinedPhase twoPhase2 ≡ Phase.phase2
twoPhase2HasSecondDigit = refl

-- The finite chart exposes the first two slots, while the recursive carrier
-- preserves the full tail.

phaseAddressAgreesWithFibre :
  (phase : Phase.Phase3) →
  refinedPhase (pullTwoFibre (Tower.baseState twoResidue) twoAtBase phase) ≡ phase
phaseAddressAgreesWithFibre Phase.phase0 = refl
phaseAddressAgreesWithFibre Phase.phase1 = refl
phaseAddressAgreesWithFibre Phase.phase2 = refl

------------------------------------------------------------------------
-- Recursive all-depth form: every existing fibre state can be pulled again,
-- and the full hidden tail remains available at each stage.

mutual

 twoFibrePath :
  (depth : Nat) →
  Tower.RecursivePhaseFibre depth
 twoFibrePath zero = Tower.baseState twoResidue
 twoFibrePath (suc depth) =
   pullTwoFibre
     (twoFibrePath depth)
     (twoFibrePathRemainsTwo depth)
     Phase.phase0

 twoFibrePathRemainsTwo :
  (depth : Nat) →
  twoFibre (twoFibrePath depth)
 twoFibrePathRemainsTwo zero = twoAtBase
 twoFibrePathRemainsTwo (suc depth) =
   pullTwoFibreRemainsTwo
     (twoFibrePath depth)
     (twoFibrePathRemainsTwo depth)
     Phase.phase0

------------------------------------------------------------------------
-- Link to the existing tetration carrier without identifying its cardinality
-- recurrence with the fibre itself.

threeTetrationAtTwo : Tower.tetration 3 2 ≡ 27
threeTetrationAtTwo = Tower.triadicTetrationTwo

fibreRefinementIsNotTetrationCollapse : String
fibreRefinementIsNotTetrationCollapse =
  "The existing ternary tetration counts the available refinement address space; the JMD fibre consumer retains a selected address and its hidden phase tail."

implementationStatement : String
implementationStatement =
  "JMD's 2-fibre reading is now pulled through the existing RecursivePhaseFibre refinement and retains the three phase branches as the second coordinate of 2*3."

attributionStatement : String
attributionStatement =
  "Motivating observation: JMD conversation, 23 December 2026. Carrier, projection, tetration, and fibre machinery: existing DASHI owners; this module is the integration consumer."

