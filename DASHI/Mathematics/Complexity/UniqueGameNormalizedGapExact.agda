module DASHI.Mathematics.Complexity.UniqueGameNormalizedGapExact where

-- Khot (2002), original nonnegative normalized Unique Games promise.
-- Preserve the source weight denominator; no gap-hardness reduction claimed.
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Integer using (ℤ; +_; _+_; _*_; _≤_; _<_)
open import Data.Product using (Σ; _×_; _,_)
open import Relation.Nullary.Decidable.Core using (Dec)
open import Relation.Binary.PropositionalEquality using (subst; sym; cong)
import DASHI.Mathematics.Complexity.WeightedUniqueGameEndpointExact as G
import DASHI.Mathematics.Complexity.Karp21FiniteWeightedMaxCutVerifierExact as C
open import Agda.Builtin.Nat using (Nat)

weightSum : ∀ {A : Set} {n} → List (G.Constraint A n) → ℤ
weightSum [] = + 0
weightSum (e ∷ es) = C.weight (G.incidence e) + weightSum es

data NonnegativeWeights {A : Set} {n} : List (G.Constraint A n) → Set where
  nil : NonnegativeWeights []
  cons : ∀ {e es} → (+ 0) ≤ C.weight (G.incidence e) →
    NonnegativeWeights es → NonnegativeWeights (e ∷ es)

record FractionGap : Set where
  field
    denominator low high : ℤ
    positive : (+ 0) < denominator
    lowValid : (+ 0) ≤ low
    separated : low < high
    highValid : high ≤ denominator

module Endpoint {A : Set} (_≟_ : (a b : A) → Dec (a ≡ b)) where
  module E = G.Endpoint _≟_
  open FractionGap

  weightPreserved : ∀ {n} (g : E.Chart n) es →
    weightSum (E.transportGraph g es) ≡ weightSum es
  weightPreserved g [] = refl
  weightPreserved g (G.constraint e p ∷ es)
    rewrite weightPreserved g es = refl

  nonnegativePreserved : ∀ {n} (g : E.Chart n) es →
    NonnegativeWeights es → NonnegativeWeights (E.transportGraph g es)
  nonnegativePreserved g [] nil = nil
  nonnegativePreserved g (G.constraint e p ∷ es) (cons w ws) =
    cons w (nonnegativePreserved g es ws)

  -- Cross multiplication of the *normalized* score, valid only with
  -- positive total weight. No rounding or replacement by signed cut gap.
  Complete : ∀ {n} → FractionGap → List (G.Constraint A n) → Set
  Complete {n} f es = Σ (E.Labeling n)
    (λ a → high f * weightSum es ≤ denominator f * E.score es a)

  Sound : ∀ {n} → FractionGap → List (G.Constraint A n) → Set
  Sound {n} f es = ∀ (a : E.Labeling n) →
    denominator f * E.score es a ≤ low f * weightSum es

  completeForward : ∀ {n} (g : E.Chart n) f es →
    Complete f es → Complete f (E.transportGraph g es)
  completeForward g f es (a , p)
    = E.transportLabeling g a ,
      subst (high f * weightSum (E.transportGraph g es) ≤_)
        (sym (cong (denominator f *_) (E.scorePreserved g a es)))
        (subst (_≤ denominator f * E.score es a)
          (sym (cong (high f *_) (weightPreserved g es))) p)

  completeBackward : ∀ {n} (g : E.Chart n) f es →
    Complete f (E.transportGraph g es) → Complete f es
  completeBackward g f es (a , p)
    = E.recoverLabeling g a ,
      subst (high f * weightSum es ≤_)
        (sym (cong (denominator f *_) (E.scoreRecovered g a es)))
        (subst (_≤ denominator f * E.score (E.transportGraph g es) a)
          (cong (high f *_) (weightPreserved g es)) p)

  soundForward : ∀ {n} (g : E.Chart n) f es →
    Sound f es → Sound f (E.transportGraph g es)
  soundForward g f es p a
    rewrite weightPreserved g es | sym (E.scoreRecovered g a es) =
    p (E.recoverLabeling g a)

  soundBackward : ∀ {n} (g : E.Chart n) f es →
    Sound f (E.transportGraph g es) → Sound f es
  soundBackward g f es p a
    rewrite sym (weightPreserved g es) | sym (E.scorePreserved g a es) =
    p (E.transportLabeling g a)

  record OriginalPromise {n} (es : List (G.Constraint A n)) : Set where
    field
      nonnegative : NonnegativeWeights es
      positiveTotal : (+ 0) < weightSum es

  promiseForward : ∀ {n} (g : E.Chart n) es →
    OriginalPromise es → OriginalPromise (E.transportGraph g es)
  promiseForward g es p = record
    { nonnegative = nonnegativePreserved g es (OriginalPromise.nonnegative p)
    ; positiveTotal = subst ((+ 0) <_) (sym (weightPreserved g es))
        (OriginalPromise.positiveTotal p) }
