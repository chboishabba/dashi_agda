module DASHI.Cognition.Teleodynamics.T5Antipodal5E8BracketTransportExact where

-- DASHI / Johl Brown: selected 243+5 E8 chart, source-level transport.
-- Classical E8 lattice cocycle and tetracode construction retain prior art.
-- Finite execution: scripts/check_t5_antipodal5_e8_chevalley.cjs.
-- This module proves conditional transport, not the concrete linear chart
-- or the imported classical root-space algebra. No postulates.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; _+_; _*_)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
import DASHI.Reasoning.T5E8RelativeComplementCandidateExact as T5
import DASHI.Foundations.BalancedTernaryAntipodalOrbitExact as Orbit
import DASHI.Cognition.Teleodynamics.TetracodeE8ExplicitMapExact as Tetracode

dimensionCompletion : 243 + 5 ≡ 248
dimensionCompletion = refl

centralCompletion : 27 + 5 ≡ 4 * 8
centralCompletion = refl

gradedCompletion : 243 + 5 ≡ 4 * 8 + 8 * 27
gradedCompletion = refl

rootCompletion : 240 ≡ 4 * 6 + 8 * 27
rootCompletion = refl

-- Given the actual linear coordinate equivalence, transport addition,
-- negation, zero and bracket together. The section/retraction are explicit.
record Chart (A B : Set) : Set where
  field
    forward : A → B
    backward : B → A
    left : (x : A) → backward (forward x) ≡ x
    right : (y : B) → forward (backward y) ≡ y

module Transport {A B : Set} (C : Chart A B)
  (zeroB : B) (addB bracketB : B → B → B) (negB : B → B) where
  open Chart C

  zeroA : A
  zeroA = backward zeroB

  addA bracketA : A → A → A
  addA x y = backward (addB (forward x) (forward y))
  bracketA x y = backward (bracketB (forward x) (forward y))

  negA : A → A
  negA x = backward (negB (forward x))

  bracketIntertwines : (x y : A) →
    forward (bracketA x y) ≡ bracketB (forward x) (forward y)
  bracketIntertwines x y = right _

  addIntertwines : (x y : A) →
    forward (addA x y) ≡ addB (forward x) (forward y)
  addIntertwines x y = right _

  negIntertwines : (x : A) →
    forward (negA x) ≡ negB (forward x)
  negIntertwines x = right _

  injective : (x y : A) → forward x ≡ forward y → x ≡ y
  injective x y p =
    trans (sym (left x)) (trans (cong backward p) (left y))

  alternatingTransport :
    ((x : B) → bracketB x x ≡ zeroB) →
    (x : A) → bracketA x x ≡ zeroA
  alternatingTransport alt x = cong backward (alt (forward x))

  skewTransport :
    ((x y : B) → bracketB x y ≡ negB (bracketB y x)) →
    (x y : A) → bracketA x y ≡ negA (bracketA y x)
  skewTransport skew x y = injective _ _ proof
    where
    proof : forward (bracketA x y) ≡ forward (negA (bracketA y x))
    proof rewrite bracketIntertwines x y
                | negIntertwines (bracketA y x)
                | bracketIntertwines y x = skew (forward x) (forward y)

  jacobiTransport :
    ((x y z : B) →
      addB (bracketB x (bracketB y z))
        (addB (bracketB y (bracketB z x))
              (bracketB z (bracketB x y))) ≡ zeroB) →
    (x y z : A) →
      addA (bracketA x (bracketA y z))
        (addA (bracketA y (bracketA z x))
              (bracketA z (bracketA x y))) ≡ zeroA
  jacobiTransport jac x y z = injective _ _ proof
    where
    proof : forward
      (addA (bracketA x (bracketA y z))
        (addA (bracketA y (bracketA z x))
              (bracketA z (bracketA x y)))) ≡ forward zeroA
    proof rewrite addIntertwines (bracketA x (bracketA y z))
                  (addA (bracketA y (bracketA z x))
                        (bracketA z (bracketA x y)))
                | addIntertwines (bracketA y (bracketA z x))
                  (bracketA z (bracketA x y))
                | bracketIntertwines x (bracketA y z)
                | bracketIntertwines y z
                | bracketIntertwines y (bracketA z x)
                | bracketIntertwines z x
                | bracketIntertwines z (bracketA x y)
                | bracketIntertwines x y
                | right zeroB = jac (forward x) (forward y) (forward z)
