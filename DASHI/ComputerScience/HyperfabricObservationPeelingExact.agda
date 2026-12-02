module DASHI.ComputerScience.HyperfabricObservationPeelingExact where

-- Classical least fixed points, attractors, inductive invariants and
-- abstract interpretation remain prior art. DASHI integration for the
-- Chomsky/Savitch/Kuroda endpoint under Johl Brown's research direction.
-- Reuses the actual original relational path and terminal decision owner.
-- JMD/meta-introspector architecture separately attributed.
-- Source-written; no kernel receipt or universal space bound.
open import DASHI.Core.Prelude
open import DASHI.Core.FutureObservationLanguageQuotientExact using
  (LogicalIff; logicalIff)
open import DASHI.Biology.SpectralReachabilityComplexityExact using
  (ReachIn; reachZero; reachStep)
import DASHI.ComputerScience.HyperfabricContinuationDecisionExact as C

module Peel (S K : Set) (E : S → S → Set)
  (Goal : S → Set) (key : S → K) where

  module T = C.Terminal S E Goal

  -- A whole observation fibre enters only when EVERY original state is
  -- already a goal or has SOME original successor in the previous layer.
  -- This is not may-edge quotienting and is not full bisimulation.
  Progress : (K → Set) → K → Set
  Progress P k = (x : S) → key x ≡ k →
    Goal x ⊎ (Σ S λ y → E x y × P (key y))

  Layer : Nat → K → Set
  Layer zero k = ⊥
  Layer (suc n) k = Layer n k ⊎ Progress (Layer n) k

  layerMonotone : ∀ {n k} → Layer n k → Layer (suc n) k
  layerMonotone = inj₁

  -- Every added fibre is sound, independent of the final closure check.
  -- Induction on layer supplies original reachability, no stored rank.
  layerSound : (n : Nat) (x : S) → Layer n (key x) → T.Reaches x
  layerSound zero x ()
  layerSound (suc n) x (inj₁ p) = layerSound n x p
  layerSound (suc n) x (inj₂ p) with p x refl
  ... | inj₁ g = zero , (x , (reachZero , g))
  ... | inj₂ (y , (edge , earlier)) =
    T.extend edge (layerSound n y earlier)

  -- Once a Boolean table represents a finite layer, acceptance soundness
  -- has been paid by layer construction. Rejection needs ALL original
  -- edges from negative states to remain negative and all goals marked.
  record AdmittedLayer (n : Nat) : Set where
    field
      mark : K → Bool
      reflects : (k : K) →
        LogicalIff (mark k ≡ true) (Layer n k)
      goalIncluded : ∀ {x} → Goal x → mark (key x) ≡ true
      negativeClosed : ∀ {x y} →
        mark (key x) ≡ false → E x y → mark (key y) ≡ false
  open AdmittedLayer public

  negativePath : ∀ {n i x y} (a : AdmittedLayer n) →
    mark a (key x) ≡ false → ReachIn E i x y →
    mark a (key y) ≡ false
  negativePath a p reachZero = p
  negativePath a p (reachStep e r) =
    negativePath a (negativeClosed a p e) r

  rejects : ∀ {n x} (a : AdmittedLayer n) →
    mark a (key x) ≡ false → T.Reaches x → ⊥
  rejects a p (i , (y , (r , g))) =
    T.falseNotTrue
      (trans (sym (negativePath a p r)) (goalIncluded a g))

  accepts : ∀ {n} (a : AdmittedLayer n) (x : S) →
    mark a (key x) ≡ true → T.Reaches x
  accepts {n = n} a x p =
    layerSound n x (LogicalIff.forward (reflects a (key x)) p)

  complete : ∀ {n} (a : AdmittedLayer n) (x : S) →
    T.Reaches x → mark a (key x) ≡ true
  complete a x p with mark a (key x) in eq
  ... | true = refl
  ... | false = ⊥-elim (rejects a eq p)

  exact : ∀ {n} (a : AdmittedLayer n) (x : S) →
    LogicalIff (mark a (key x) ≡ true) (T.Reaches x)
  exact a x = logicalIff (accepts a x) (complete a x)

  -- Necessary obstruction to ANY terminal observation on this fibre.
  -- This does not refute another key or another decision algorithm.
  collision : ∀ {x y} →
    key x ≡ key y → T.Reaches x → (T.Reaches y → ⊥) →
    (h : K → Bool) →
    ((z : S) → LogicalIff (h (key z) ≡ true) (T.Reaches z)) → ⊥
  collision {x = x} {y = y} eq hit miss h cert =
    miss (LogicalIff.forward (cert y)
      (trans (sym (cong h eq)) (LogicalIff.backward (cert x) hit)))

-- No claim that every useful key has a small robust layer, or that a
-- supplied class count gives an executable finite enumeration for free.
-- Runtime bitset iteration and admission are separately exercised.

-- Refining the observation cannot invalidate an existing positive layer.
-- The projection is explicit, not a guessed equality of future languages.
module Refinement (S J K : Set) (E : S → S → Set)
  (Goal : S → Set) (fineKey : S → J) (forget : J → K) where
  module Fine = Peel S J E Goal fineKey
  module Coarse = Peel S K E Goal (λ x → forget (fineKey x))

  liftLayer : (n : Nat) (j : J) →
    Coarse.Layer n (forget j) → Fine.Layer n j
  liftLayer zero j ()
  liftLayer (suc n) j (inj₁ p) = inj₁ (liftLayer n j p)
  liftLayer (suc n) j (inj₂ p) = inj₂ progress
    where
      progress : Fine.Progress (Fine.Layer n) j
      progress x eq with p x (cong forget eq)
      ... | inj₁ g = inj₁ g
      ... | inj₂ (y , (e , l)) =
        inj₂ (y , (e , liftLayer n (fineKey y) l))

  -- Exact original source certificate remains valid for its consumer.
  liftSound : (n : Nat) (x : S) →
    Coarse.Layer n (forget (fineKey x)) → Fine.T.Reaches x
  liftSound n x p = Fine.layerSound n x (liftLayer n (fineKey x) p)
