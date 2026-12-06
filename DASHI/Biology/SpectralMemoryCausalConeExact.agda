module DASHI.Biology.SpectralMemoryCausalConeExact where

open import DASHI.Core.Prelude using (Nat; zero; suc; _≡_; sym; trans)

-- Standard finite causal dependency induction; DASHI application to Johl
-- Brown's spectral memory proposal. Runtime sibling dashiBRAIN #7.
-- No assertion that a supplied physical graph satisfies the hypotheses.

record Cone (I X : Set) : Set₁ where
  field
    demanded : Nat → I → Set
    dependency : I → I → Set
    step : Nat → (I → X) → I → X
    source reduced : Nat → I → X
    initial : (i : I) → demanded zero i → source zero i ≡ reduced zero i
    closure : (t : Nat) (i j : I) →
      demanded (suc t) i → dependency i j → demanded t j
    localStep : (t : Nat) (i : I) (a b : I → X) →
      ((j : I) → dependency i j → a j ≡ b j) →
      step t a i ≡ step t b i
    sourceLaw : (t : Nat) (i : I) →
      source (suc t) i ≡ step t (source t) i
    reducedLaw : (t : Nat) (i : I) → demanded (suc t) i →
      reduced (suc t) i ≡ step t (reduced t) i

retainedState : {I X : Set} (c : Cone I X) (t : Nat) (i : I) →
  Cone.demanded c t i → Cone.source c t i ≡ Cone.reduced c t i
retainedState c zero i p = Cone.initial c i p
retainedState c (suc t) i p =
  trans (Cone.sourceLaw c t i)
    (trans (Cone.localStep c t i (Cone.source c t) (Cone.reduced c t)
      (λ j dep → retainedState c t j (Cone.closure c t i j p dep)))
      (sym (Cone.reducedLaw c t i p)))

-- A consumer which depends only on retained coordinates is unchanged.
retainedConsumer : {I X Y : Set} (c : Cone I X) (t : Nat)
  (read : (I → X) → Y) →
  ((a b : I → X) → ((i : I) → Cone.demanded c t i → a i ≡ b i) → read a ≡ read b) →
  read (Cone.source c t) ≡ read (Cone.reduced c t)
retainedConsumer c t read local =
  local (Cone.source c t) (Cone.reduced c t) (retainedState c t)
