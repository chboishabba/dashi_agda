module DASHI.Mathematics.Complexity.PNPSemanticFibreSpliceExact where

-- Semantic tags and original deterministic cut splicing.
-- Classical disjoint fibres, Markovization and counting; no new axiom.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Empty using (⊥)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans)

-- The tag is an actual coordinate, not an annotation on syntax.
Tagged : ∀ {X I : Set} → (X → Set) → I → X × I → Set
Tagged P i z = P (proj₁ z) × (proj₂ z ≡ i)

tagWitness : ∀ {X I : Set} (P : X → Set) (i : I) (x : X) →
  P x → Tagged P i (x , i)
tagWitness P i x h = h , refl

projectWitness : ∀ {X I : Set} {P : X → Set} {i : I} {z : X × I} →
  Tagged P i z → P (proj₁ z)
projectWitness = proj₁

disjointTags : ∀ {X I : Set} {P : X → Set} {i j : I} {z : X × I} →
  Tagged P i z → Tagged P j z → i ≡ j
disjointTags a b = trans (sym (proj₂ a)) (proj₂ b)

-- Any inhabited refinements that retain their tag stay semantically
-- distinct, even if every untagged witness is the very same assignment.
distinctRefinement : ∀ {X I : Set} (P : X → Set) (i j : I)
  (R S : X × I → Set) →
  (∀ z → R z → Tagged P i z) →
  (∀ z → S z → Tagged P j z) →
  (z : X × I) → R z → (∀ w → R w → S w) → i ≡ j
distinctRefinement P i j R S hr hs z rz incl =
  disjointTags (hr z rz) (hs z (incl z rz))

run : ∀ {Q A : Set} → (Q → A → Q) → Q → List A → Q
run step q [] = q
run step q (a ∷ as) = run step (step q a) as

-- Reopen a donor suffix at the exact same semantic cut state.
spliceSuffix : ∀ {Q A : Set} (step : Q → A → Q)
  (q r : Q) (as : List A) → q ≡ r →
  run step q as ≡ run step r as
spliceSuffix step q .q as refl = refl

-- A chain may choose a fresh donor at every cut, not just one donor
-- for the entire suffix. State equality and each step are paid.
data Chain {Q A : Set} (step : Q → A → Q) : Q → List A → Q → Set where
  done : ∀ {q} → Chain step q [] q
  edge : ∀ {q r t a as} → step q a ≡ r →
    Chain step r as t → Chain step q (a ∷ as) t

chainSound : ∀ {Q A : Set} {step : Q → A → Q}
  {q t : Q} {as : List A} → Chain step q as t →
  run step q as ≡ t
chainSound done = refl
chainSound (edge {r = r} e rest) with e
... | refl = chainSound rest
