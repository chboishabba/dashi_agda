module DASHI.Crypto.NoisyJointLawTransportExact where

-- Finite joint-state weights and event transport, not an inversion algorithm.
-- Reuse the existing exact finite reindexing and consumer-refinement owners.
open import DASHI.Core.Prelude
import DASHI.Crypto.MLWEKeyStateResidualExact as K
import DASHI.Crypto.NoisyResidualChartTransportExact as C
import DASHI.Mathematics.NumberTheory.FiniteWeightedReindexExact as R
import DASHI.Core.ConsumerIndexedResidualRefinementExact as O
open import Data.List.Base using (map)
import Data.List.Relation.Binary.Permutation.Propositional as Perm

eventTerm : ∀ {A : Set} → (A → Nat) → (A → Bool) → A → Nat
eventTerm w p x with p x
... | true = w x
... | false = zero

eventMass : ∀ {A : Set} → (A → Nat) → (A → Bool) → List A → Nat
eventMass w p = R.foldNat (eventTerm w p)

eventTermAgreement : ∀ {A B : Set}
  (w : A → Nat) (v : B → Nat) (f : A → B)
  (p : A → Bool) (q : B → Bool) →
  (∀ x → w x ≡ v (f x)) →
  (∀ x → p x ≡ q (f x)) →
  ∀ x → eventTerm w p x ≡ eventTerm v q (f x)
eventTermAgreement w v f p q weights events x rewrite events x with q (f x)
... | true = weights x
... | false = refl

eventTransport : ∀ {A B : Set}
  (w : A → Nat) (v : B → Nat) (f : A → B)
  (p : A → Bool) (q : B → Bool)
  (xs : List A) {ys : List B} →
  (∀ x → w x ≡ v (f x)) →
  (∀ x → p x ≡ q (f x)) →
  map f xs Perm.↭ ys →
  eventMass w p xs ≡ eventMass v q ys
eventTransport w v f p q xs weights events permutation =
  R.weightedMappedPermutationPreservesFold
    (eventTerm w p) (eventTerm v q) f xs
    (eventTermAgreement w v f p q weights events) permutation

-- Counts occurrences in the supplied finite lists. A probability-law
-- interpretation additionally requires correct enumeration and positive total.
module JointChart {A B : K.NoisyLinearKeyState} (chart : C.Chart A B) where
  Source : Set
  Source = K.Secret A × K.Error A

  Target : Set
  Target = K.Secret B × K.Error B

  jointMap : Source → Target
  jointMap (s , e) = C.secret chart s , C.error chart e

  sourcePublic : Source → K.Public A
  sourcePublic (s , e) = K.publish A s e

  targetPublic : Target → K.Public B
  targetPublic (s , e) = K.publish B s e

  publishCommutes : ∀ x →
    targetPublic (jointMap x) ≡ C.pubMap chart (sourcePublic x)
  publishCommutes (s , e) = C.publishExact chart s e

  publicEventTransport :
    (w : Source → Nat) (v : Target → Nat)
    (xs : List Source) {ys : List Target} →
    (∀ x → w x ≡ v (jointMap x)) →
    map jointMap xs Perm.↭ ys →
    (event : K.Public B → Bool) →
    eventMass w (λ x → event (C.pubMap chart (sourcePublic x))) xs ≡
    eventMass v (λ y → event (targetPublic y)) ys
  publicEventTransport w v xs weights permutation event =
    eventTransport w v jointMap _ _ xs weights
      (λ x → cong event (sym (publishCommutes x))) permutation

  totalTransport :
    (w : Source → Nat) (v : Target → Nat)
    (xs : List Source) {ys : List Target} →
    (∀ x → w x ≡ v (jointMap x)) →
    map jointMap xs Perm.↭ ys →
    R.foldNat w xs ≡ R.foldNat v ys
  totalTransport w v xs weights permutation =
    R.weightedMappedPermutationPreservesFold w v jointMap xs weights permutation

-- Equality of normalized fractions without division. Positivity is a
-- separate premise for interpreting the fractions as probabilities.
normalizedCross : ∀ a b s t → a ≡ b → s ≡ t → a * t ≡ b * s
normalizedCross a .a s .s refl refl = refl

-- Visual proof fixture: two positive laws, same support and marginals,
-- but distinct matching-coordinate event. No cryptographic instance.
Cell : Set
Cell = Bool × Bool

cells : List Cell
cells = (false , false) ∷ (false , true) ∷ (true , false) ∷ (true , true) ∷ []

law : Bool → Cell → Nat
law true (false , false) = 3
law true (false , true) = 1
law true (true , false) = 1
law true (true , true) = 3
law false (false , false) = 1
law false (false , true) = 3
law false (true , false) = 3
law false (true , true) = 1

positive : Nat → Bool
positive zero = false
positive (suc _) = true

support : Bool → List Bool
support m = map (λ x → positive (law m x)) cells

margins : Bool → List Nat
margins m =
  (law m (false , false) + law m (false , true)) ∷
  (law m (true , false) + law m (true , true)) ∷
  (law m (false , false) + law m (true , false)) ∷
  (law m (false , true) + law m (true , true)) ∷ []

observe : Bool → List Bool × List Nat
observe m = support m , margins m

matching : Cell → Bool
matching (false , false) = true
matching (true , true) = true
matching _ = false

diagonalMass : Bool → Nat
diagonalMass m = eventMass (law m) matching cells

sameMarginsSupport : observe true ≡ observe false
sameMarginsSupport = refl

sameTotal : R.foldNat (law true) cells ≡ R.foldNat (law false) cells
sameTotal = refl

differentEvent : diagonalMass true ≡ diagonalMass false → ⊥
differentEvent ()

collision : O.ConsumerRelevantCollision observe diagonalMass
collision = O.consumer-relevant-collision true false sameMarginsSupport differentEvent

insufficient : O.ConsumerSufficient observe diagonalMass → ⊥
insufficient = O.coarseCollisionBlocksSufficiency collision

-- The event-specific residual is enough for this declared consumer,
-- not automatically sufficient for all events.
repair : O.ResidualRepair observe diagonalMass diagonalMass
repair = O.residual-repair (λ x y same → cong proj₂ same)
