module DASHI.ComputerScience.HyperfabricPeelingStallExact where

-- Classical CEGAR/partition refinement; DASHI actual predecessor layer.
-- Readiness conflict is not necessarily a terminal verdict conflict.
open import DASHI.Core.Prelude
import DASHI.ComputerScience.HyperfabricObservationPeelingExact as P

module Stall (S K : Set) (E : S → S → Set)
  (Goal : S → Set) (key : S → K) where

  module C = P.Peel S K E Goal key

  Ready : (K → Set) → S → Set
  Ready A x = Goal x ⊎ (Σ S λ y → E x y × A (key y))

  blockedProgress : ∀ {A : K → Set} {x : S} →
    (Ready A x → ⊥) → C.Progress A (key x) → ⊥
  blockedProgress miss p = miss (p _ refl)

  record Collision (A : K → Set) (x y : S) : Set where
    field
      same : key x ≡ key y
      ready : Ready A x
      blocked : Ready A y → ⊥

  readinessSeparates : ∀ {A x y} → Collision A x y →
    (mark : K → Bool) →
    ((z : S) → Ready A z → mark (key z) ≡ true) →
    ((z : S) → mark (key z) ≡ true → Ready A z) → ⊥
  readinessSeparates {x = x} {y = y} c mark forward backward =
    Collision.blocked c
      (backward y (trans (sym (cong mark (Collision.same c)))
        (forward x (Collision.ready c))))

  separated : ∀ {x y : S} (f : S → Bool) →
    (f x ≡ f y → ⊥) →
    ((key x , f x) ≡ (key y , f y)) → ⊥
  separated f diff eq = diff (cong proj₂ eq)

-- Refinement.liftLayer and liftSound in P retain prior certified layers.
-- Runtime mixed-layer bitset transport remains a separate proof gate.
