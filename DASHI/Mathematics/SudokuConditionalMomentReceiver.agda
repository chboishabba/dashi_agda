module DASHI.Mathematics.SudokuConditionalMomentReceiver where

open import DASHI.Core.Prelude

-- Conditional Boolean moment: multiplying a marginal by the condition
-- is exactly summing its condition-selected terms. Natural sums here
-- suffice for the original 0/1 incidence; signed row-weight transport
-- is a separate adapter.

scale : Bool → Nat → Nat
scale false n = 0
scale true n = n

sum : List Nat → Nat
sum [] = 0
sum (x ∷ xs) = x + sum xs

scaleList : Bool → List Nat → List Nat
scaleList b [] = []
scaleList b (x ∷ xs) = scale b x ∷ scaleList b xs

conditionalMarginal : (b : Bool) (xs : List Nat) →
  sum (scaleList b xs) ≡ scale b (sum xs)
conditionalMarginal b [] with b
... | false = refl
... | true = refl
conditionalMarginal false (x ∷ xs) = conditionalMarginal false xs
conditionalMarginal true (x ∷ xs) =
  cong (λ n → x + n) (conditionalMarginal true xs)

moment : Bool → Bool → Bool
moment false y = false
moment true y = y

momentDiagonal : (x : Bool) → moment x x ≡ x
momentDiagonal false = refl
momentDiagonal true = refl

momentConflict : (x y : Bool) →
  (x ≡ true → y ≡ true → ⊥) → moment x y ≡ false
momentConflict false y excluded = refl
momentConflict true false excluded = refl
momentConflict true true excluded = ⊥-elim (excluded refl refl)

-- If the assumed endpoint has no completion, the opposite endpoint is
-- necessary for every completion. No claim of existence is inferred.
excludeTrue : (x : Bool) → (x ≡ true → ⊥) → x ≡ false
excludeTrue false no = refl
excludeTrue true no = ⊥-elim (no refl)

excludeFalse : (x : Bool) → (x ≡ false → ⊥) → x ≡ true
excludeFalse false no = ⊥-elim (no refl)
excludeFalse true no = refl

-- The selected value from each one-hot group is bounded by that group's
-- maximum. Translate signed values by the lower endpoints before using
-- this finite nonnegative receiver.
record ChoiceBound : Set where
  constructor bounded
  field
    chosen upper : Nat
    within : chosen ≤ upper

open ChoiceBound public

chosenSum : List ChoiceBound → Nat
chosenSum [] = 0
chosenSum (c ∷ cs) = chosen c + chosenSum cs

upperSum : List ChoiceBound → Nat
upperSum [] = 0
upperSum (c ∷ cs) = upper c + upperSum cs

partitionUpper : (cs : List ChoiceBound) → chosenSum cs ≤ upperSum cs
partitionUpper [] = z≤n
partitionUpper (c ∷ cs) = +-mono-≤ (within c) (partitionUpper cs)

partitionContradiction : (cs : List ChoiceBound) (rhs : Nat) →
  upperSum cs < rhs → chosenSum cs ≡ rhs → ⊥
partitionContradiction cs rhs gap eq =
  <⇒≱ gap (subst (λ n → n ≤ upperSum cs) eq (partitionUpper cs))

-- Full signed simplex separation, conditional native trace simulation and
-- quantitative convergence are proved mathematically in the roadmap;
-- their concrete Agda finite-matrix adapter remains open.
