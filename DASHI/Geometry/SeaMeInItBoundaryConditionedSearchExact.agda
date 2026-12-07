module DASHI.Geometry.SeaMeInItBoundaryConditionedSearchExact where

open import DASHI.Core.Prelude
import DASHI.Geometry.SeaMeInItWholeGarmentWeldExact as W

-- JMD / DASHI: exact conditional elimination over an explicitly finite
-- family of feasible interfaces. The interface must retain ALL coupling
-- data used by the objective/admission. Local choices are independent only
-- conditional on that interface. No claim that an arbitrary shell energy
-- factorizes or that a finite family exhausts continuous designs.
module Conditioned {Interface : Set}
  (L R : Interface → Set)
  (leftCost : (i : Interface) → L i → Nat)
  (rightCost : (i : Interface) → R i → Nat)
  (interfaceCost : Interface → Nat) where

  record Family : Set where
    field
      boundary : Interface
      leftHead : L boundary
      leftTail : List (L boundary)
      rightHead : R boundary
      rightTail : List (R boundary)

  open Family

  record Choice (f : Family) : Set where
    field
      left : L (boundary f)
      right : R (boundary f)
      leftInFamily : W.Member left (leftHead f ∷ leftTail f)
      rightInFamily : W.Member right (rightHead f ∷ rightTail f)

  open Choice

  cost : (f : Family) → Choice f → Nat
  cost f c = interfaceCost (boundary f) +
    (leftCost (boundary f) (left c) + rightCost (boundary f) (right c))

  leftMinimum : (f : Family) →
    W.Minimum (leftCost (boundary f)) (leftHead f ∷ leftTail f)
  leftMinimum f = W.chooseMinimum (leftCost (boundary f)) (leftHead f) (leftTail f)

  rightMinimum : (f : Family) →
    W.Minimum (rightCost (boundary f)) (rightHead f ∷ rightTail f)
  rightMinimum f = W.chooseMinimum (rightCost (boundary f)) (rightHead f) (rightTail f)

  bestAt : (f : Family) → Choice f
  bestAt f = record
    { left = W.Minimum.selected (leftMinimum f)
    ; right = W.Minimum.selected (rightMinimum f)
    ; leftInFamily = W.Minimum.selectedInFamily (leftMinimum f)
    ; rightInFamily = W.Minimum.selectedInFamily (rightMinimum f)
    }

  bestAtLower : (f : Family) (c : Choice f) → cost f (bestAt f) ≤ cost f c
  bestAtLower f c = +-mono-≤ ≤-refl
    (+-mono-≤
      (W.Minimum.minimal (leftMinimum f) (left c) (leftInFamily c))
      (W.Minimum.minimal (rightMinimum f) (right c) (rightInFamily c)))

  conditionedCost : Family → Nat
  conditionedCost f = cost f (bestAt f)

  selectBoundary : (f : Family) (fs : List Family) →
    W.Minimum conditionedCost (f ∷ fs)
  selectBoundary = W.chooseMinimum conditionedCost

  selectedFamily : Family → List Family → Family
  selectedFamily f fs = W.Minimum.selected (selectBoundary f fs)

  selectedChoice : (f : Family) (fs : List Family) → Choice (selectedFamily f fs)
  selectedChoice f fs = bestAt (selectedFamily f fs)

  globalLower : (f : Family) (fs : List Family) (g : Family) →
    W.Member g (f ∷ fs) → (c : Choice g) →
    cost (selectedFamily f fs) (selectedChoice f fs) ≤ cost g c
  globalLower f fs g member c =
    ≤-trans (W.Minimum.minimal (selectBoundary f fs) g member) (bestAtLower g c)

-- Counterexample to independently selecting the two locally cheapest
-- alternatives without retaining their shared boundary.
data Boundary : Set where
  first second : Boundary

leftPrice rightPrice : Boundary → Nat
leftPrice first = 0
leftPrice second = 4
rightPrice first = 5
rightPrice second = 0

differentBoundaries : first ≡ second → ⊥
differentBoundaries ()

-- Independent minima would report 0; the actual admissible costs are 5,4.
firstJointCost : leftPrice first + rightPrice first ≡ 5
firstJointCost = refl

secondJointCost : leftPrice second + rightPrice second ≡ 4
secondJointCost = refl

secondIsBetter : leftPrice second + rightPrice second ≤
  leftPrice first + rightPrice first
secondIsBetter = s≤s (s≤s (s≤s (s≤s z≤n)))

-- Coarse bounds must be valid for every refinement; an infeasible relaxed
-- optimum is not a candidate. Existing W.residualSafe and W.pruningSound
-- supply the conservative refinement and hard-cap comparisons.
