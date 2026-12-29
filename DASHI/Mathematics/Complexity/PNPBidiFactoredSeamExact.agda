{-# OPTIONS --safe #-}
module DASHI.Mathematics.Complexity.PNPBidiFactoredSeamExact where

open import DASHI.Core.Prelude using
  (Bool; true; false; _≡_; refl; sym; trans; Σ; _,_; _×_;
   _⊎_; inj₁; inj₂; ⊥; ⊥-elim)

-- An occurrence port is assigned to exactly one of the two sides.
-- The left factors require all occurrences of one original column
-- to have the same owner. The right factors require one original
-- occurrence per original row. Represent those right factors by an
-- arbitrary predicate; this is an exact quotient, not its acquisition.
record Ports (Col : Set) : Set₁ where
  field
    Occ : Set
    column : Occ → Col
    representative : Col → Occ
    section : (j : Col) → column (representative j) ≡ j

open Ports

expand : ∀ {Col : Set} (P : Ports Col) →
  (Col → Bool) → Occ P → Bool
expand P x p = x (column P p)

contract : ∀ {Col : Set} (P : Ports Col) →
  (Occ P → Bool) → Col → Bool
contract P u j = u (representative P j)

SameColumn : ∀ {Col : Set} (P : Ports Col) →
  (Occ P → Bool) → Set
SameColumn P u =
  (p q : Occ P) → column P p ≡ column P q → u p ≡ u q

congLocal : ∀ {A B : Set} (f : A → B) {a b : A} →
  a ≡ b → f a ≡ f b
congLocal f refl = refl

expandedEqual : ∀ {Col : Set} (P : Ports Col) (x : Col → Bool) →
  SameColumn P (expand P x)
expandedEqual P x p q e = congLocal x e

columnRoundtrip : ∀ {Col : Set} (P : Ports Col)
  (x : Col → Bool) (j : Col) →
  contract P (expand P x) j ≡ x j
columnRoundtrip P x j = congLocal x (section P j)

portRoundtrip : ∀ {Col : Set} (P : Ports Col)
  (u : Occ P → Bool) → SameColumn P u →
  (p : Occ P) → expand P (contract P u) p ≡ u p
portRoundtrip P u equal p =
  equal (representative P (column P p)) p (section P (column P p))

-- The right predicate may be original one-hot payments. Its
-- extensionality is explicit, so the equivalence cannot silently
-- replace the right factors by a relaxation.
jointToSource : ∀ {Col : Set} (P : Ports Col)
  (Right : (Occ P → Bool) → Set) →
  ((u v : Occ P → Bool) →
    ((p : Occ P) → u p ≡ v p) → Right u → Right v) →
  Σ (Occ P → Bool) (λ u → SameColumn P u × Right u) →
  Σ (Col → Bool) (λ x → Right (expand P x))
jointToSource P Right ext (u , (equal , valid)) =
  contract P u , ext u (expand P (contract P u))
    (λ p → sym (portRoundtrip P u equal p)) valid

sourceToJoint : ∀ {Col : Set} (P : Ports Col)
  (Right : (Occ P → Bool) → Set) →
  Σ (Col → Bool) (λ x → Right (expand P x)) →
  Σ (Occ P → Bool) (λ u → SameColumn P u × Right u)
sourceToJoint P Right (x , valid) =
  expand P x , (expandedEqual P x , valid)

-- In a complete identity compatibility submatrix, one exact
-- Cartesian rectangle cannot contain two distinct diagonal entries.
-- This is a structural lemma, not a complexity lower bound on all
-- possible symbolic representations.
identityRectangle : ∀ {S : Set}
  (Left Right : S → Set) →
  ((a b : S) → Left a → Right b → a ≡ b) →
  (a b : S) → Left a → Right a → Left b → Right b → a ≡ b
identityRectangle Left Right sound a b la ra lb rb = sound a b la rb
