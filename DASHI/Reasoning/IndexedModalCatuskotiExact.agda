module DASHI.Reasoning.IndexedModalCatuskotiExact where

-- DASHI contribution: modal consumers over the existing claim-indexed evidence
-- carrier. Specification donor: Chance Chapman, Comparative Philosophy 17(2),
-- 2026, DOI 10.31979/2151-6014(2026).170205; upstream Lean b1b6e8a451ff.
-- Independent implementation: no upstream source copied (no declared licence).
-- Witness semantics is constructive; classical equivalence explicitly requires DNE.

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (sym; trans)
import DASHI.Algebra.TetralemmaBridge as T
import DASHI.Algebra.DisagreementFourViewBoundary as Four
import DASHI.Algebra.ClaimIndexedEvidencePolarityExact as Evidence

infixr 4 _×_
_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

Not : Set → Set
Not A = A → ⊥

DNE : Set₁
DNE = (A : Set) → Not (Not A) → A

module Frame (W : Set) (R : W → W → Set) where

  Box : (W → Set) → W → Set
  Box P w = (u : W) → R w u → P u

  Diamond : (W → Set) → W → Set
  Diamond P w = Σ W (λ u → R w u × P u)

  Reflexive : Set
  Reflexive = (w : W) → R w w

  Transitive : Set
  Transitive = (w u z : W) → R w u → R u z → R w z

  Symmetric : Set
  Symmetric = (w u : W) → R w u → R u w

  PredecessorClosed : (W → Set) → Set
  PredecessorClosed P = (w u : W) → R w u → P u → P w

  NoFixed : (W → T.TetralemmaPosition) → W → Set
  NoFixed v w = (x : T.TetralemmaPosition) →
    Not (Box (λ u → v u ≡ x) w)

  Diverse : (W → T.TetralemmaPosition) → W → Set
  Diverse v w = Σ W (λ u → Σ W (λ z →
    R w u × R w z × Not (v u ≡ v z)))

  Mixed : (W → Set) → W → Set
  Mixed P w = Diamond P w × Diamond (λ u → Not (P u)) w

  WeakContingency : (W → Set) → W → Set
  WeakContingency P w =
    Not (Box P w) × Not (Box (λ u → Not (P u)) w)

  diverseToNoFixed : (v : W → T.TetralemmaPosition) (w : W) →
    Diverse v w → NoFixed v w
  diverseToNoFixed v w (u , z , ru , rz , different) x uniform =
    different (trans (uniform u ru) (sym (uniform z rz)))

  counterexample : DNE → (P : W → Set) (w : W) →
    Not (Box P w) → Diamond (λ u → Not (P u)) w
  counterexample dne P w notBox =
    dne _ (λ noWitness →
      notBox (λ u ru →
        dne _ (λ notP → noWitness (u , ru , notP))))

  noFixedToDiverse : DNE → (v : W → T.TetralemmaPosition) (w : W) →
    NoFixed v w → Diverse v w
  noFixedToDiverse dne v w noFixed
    with counterexample dne (λ u → v u ≡ T.affirmation) w
           (noFixed T.affirmation)
  ... | u , ru , _ with counterexample dne (λ z → v z ≡ v u) w (noFixed (v u))
  ... | z , rz , different = u , z , ru , rz , λ eq → different (sym eq)

  mixedToWeak : (P : W → Set) (w : W) → Mixed P w → WeakContingency P w
  mixedToWeak P w ((u , ru , pu) , (z , rz , notPz)) =
    (λ allP → notPz (allP z rz)) , (λ allNot → allNot u ru pu)

  weakToMixed : DNE → (P : W → Set) (w : W) →
    WeakContingency P w → Mixed P w
  weakToMixed dne P w (notAllP , notAllNot)
    with counterexample dne (λ u → Not (P u)) w notAllNot
  ... | u , ru , nnP =
    (u , ru , dne (P u) nnP) , counterexample dne P w notAllP

  diverseBackward : Transitive → (v : W → T.TetralemmaPosition) →
    PredecessorClosed (Diverse v)
  diverseBackward tr v w u r (a , b , ra , rb , different) =
    a , b , tr w u a r ra , tr w u b r rb , different

  mixedBackward : Transitive → (P : W → Set) →
    PredecessorClosed (Mixed P)
  mixedBackward tr P w u r ((a , ra , pa) , (b , rb , notPb)) =
    (a , tr w u a r ra , pa) , (b , tr w u b r rb , notPb)

  -- A predecessor-closed proposition has an idempotent mixedness operator
  -- on reflexive/transitive frames. These are explicit witness transformations,
  -- not Boolean flags or an axiom about a finite example.
  mixedIdempotentForward : Transitive → (P : W → Set) (w : W) →
    Mixed (Mixed P) w → Mixed P w
  mixedIdempotentForward tr P w ((u , ru , mu) , _) =
    mixedBackward tr P w u ru mu

  mixedIdempotentBackward : Reflexive → (P : W → Set) →
    PredecessorClosed P → (w : W) → Mixed P w → Mixed (Mixed P) w
  mixedIdempotentBackward rr P closed w m@((u , ru , pu) , (z , rz , notPz)) =
    (w , rr w , m) ,
    (z , rz , λ { ((a , ra , pa) , _) → notPz (closed z a ra pa) })

  first : (W → T.TetralemmaPosition) → W → Set
  first = Diverse

  second : (W → T.TetralemmaPosition) → W → Set
  second v = Mixed (first v)

  third : (W → T.TetralemmaPosition) → W → Set
  third v = Mixed (second v)

  s4ThirdToSecond : Transitive → (v : W → T.TetralemmaPosition) (w : W) →
    third v w → second v w
  s4ThirdToSecond tr v = mixedIdempotentForward tr (first v)

  s4SecondToThird : Reflexive → Transitive →
    (v : W → T.TetralemmaPosition) (w : W) → second v w → third v w
  s4SecondToThird rr tr v =
    mixedIdempotentBackward rr (first v) (diverseBackward tr v)

  s5SecondImpossible : Transitive → Symmetric →
    (v : W → T.TetralemmaPosition) (w : W) → second v w → ⊥
  s5SecondImpossible tr sy v w ((u , ru , yes) , (z , rz , no)) =
    no (diverseBackward tr v z u (tr z w u (sy w z rz) ru) yes)

  -- Explicitly transport the classical syntax through the constructive witness
  -- layer. No unqualified classical principle is asserted by this module.
  mapMixed : (P Q : W → Set) →
    ((u : W) → P u → Q u) → ((u : W) → Q u → P u) →
    (w : W) → Mixed P w → Mixed Q w
  mapMixed P Q forward backward w ((a , ra , pa) , (b , rb , notPb)) =
    (a , ra , forward a pa) , (b , rb , λ qb → notPb (backward b qb))

  classicalSecond : (W → T.TetralemmaPosition) → W → Set
  classicalSecond v = WeakContingency (NoFixed v)

  classicalThird : (W → T.TetralemmaPosition) → W → Set
  classicalThird v = WeakContingency (classicalSecond v)

  classicalSecondToWitness : DNE →
    (v : W → T.TetralemmaPosition) (w : W) → classicalSecond v w → second v w
  classicalSecondToWitness dne v w h =
    mapMixed (NoFixed v) (first v)
      (noFixedToDiverse dne v) (diverseToNoFixed v) w
      (weakToMixed dne (NoFixed v) w h)

  witnessToClassicalSecond : DNE →
    (v : W → T.TetralemmaPosition) (w : W) → second v w → classicalSecond v w
  witnessToClassicalSecond dne v w h =
    mixedToWeak (NoFixed v) w
      (mapMixed (first v) (NoFixed v)
        (diverseToNoFixed v) (noFixedToDiverse dne v) w h)

  classicalThirdToWitness : DNE →
    (v : W → T.TetralemmaPosition) (w : W) → classicalThird v w → third v w
  classicalThirdToWitness dne v w h =
    mapMixed (classicalSecond v) (second v)
      (classicalSecondToWitness dne v) (witnessToClassicalSecond dne v) w
      (weakToMixed dne (classicalSecond v) w h)

  witnessToClassicalThird : DNE →
    (v : W → T.TetralemmaPosition) (w : W) → third v w → classicalThird v w
  witnessToClassicalThird dne v w h =
    mixedToWeak (classicalSecond v) w
      (mapMixed (second v) (classicalSecond v)
        (witnessToClassicalSecond dne v) (classicalSecondToWitness dne v) w h)

  classicalS4ThirdToSecond : DNE → Transitive →
    (v : W → T.TetralemmaPosition) (w : W) →
    classicalThird v w → classicalSecond v w
  classicalS4ThirdToSecond dne tr v w h =
    witnessToClassicalSecond dne v w
      (s4ThirdToSecond tr v w (classicalThirdToWitness dne v w h))

  classicalS4SecondToThird : DNE → Reflexive → Transitive →
    (v : W → T.TetralemmaPosition) (w : W) →
    classicalSecond v w → classicalThird v w
  classicalS4SecondToThird dne rr tr v w h =
    witnessToClassicalThird dne v w
      (s4SecondToThird rr tr v w (classicalSecondToWitness dne v w h))

  classicalS5SecondImpossible : DNE → Transitive → Symmetric →
    (v : W → T.TetralemmaPosition) (w : W) → classicalSecond v w → ⊥
  classicalS5SecondImpossible dne tr sy v w h =
    s5SecondImpossible tr sy v w (classicalSecondToWitness dne v w h)

  -- Modal values are qualified at the same proposition, opposition and scope.
  -- No computational accessibility or physical possibility is inferred.
  module ClaimValuation {Claim : Set}
    (opposition : Evidence.OppositionDescriptor Claim)
    (qualified : Evidence.LogicalNegationQualified opposition)
    (localEvidence : (w : W) → Evidence.ClaimFibreEvidence Claim W opposition w) where

    valuation : W → T.TetralemmaPosition
    valuation w = Four.polarPosition (Evidence.polarity (localEvidence w))

    contingent : W → Set
    contingent = Diverse valuation

    -- Actual accessible counterexample: enough to refute one proposed invariant.
    refuteInvariant : (w u : W) → R w u → (x : T.TetralemmaPosition) →
      Not (valuation u ≡ x) → Not (Box (λ z → valuation z ≡ x) w)
    refuteInvariant w u reach x mismatch universal = mismatch (universal u reach)
