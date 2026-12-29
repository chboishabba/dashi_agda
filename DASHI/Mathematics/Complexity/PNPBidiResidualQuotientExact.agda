{-# OPTIONS --safe #-}
module DASHI.Mathematics.Complexity.PNPBidiResidualQuotientExact where

open import DASHI.Core.Prelude using
  (Σ; _×_; _,_; proj₁; proj₂; _⊎_; inj₁; inj₂;
   ⊥; ⊥-elim; _≡_)

-- An original-column cover of precisely the residual row carrier.
record Cover {Row Col : Set} (inc : Col → Row → Set)
  (U : Row → Set) (A : Col → Set) : Set₁ where
  field
    selected : Col → Set
    inBank : (j : Col) → selected j → A j
    inRows : (j : Col) (r : Row) → selected j → inc j r → U r
    pays : (r : Row) → U r → Σ Col (λ j → selected j × inc j r)
    unique : (r : Row) (j k : Col) →
      selected j → selected k → inc j r → inc k r → j ≡ k

weakenBank : ∀ {Row Col : Set} {inc : Col → Row → Set}
  {U : Row → Set} {A B : Col → Set} →
  ((j : Col) → A j → B j) → Cover inc U A → Cover inc U B
weakenBank inclusion c = record
  { selected = Cover.selected c
  ; inBank = λ j p → inclusion j (Cover.inBank c j p)
  ; inRows = Cover.inRows c
  ; pays = Cover.pays c
  ; unique = Cover.unique c
  }

refuseSmaller : ∀ {Row Col : Set} {inc : Col → Row → Set}
  {U : Row → Set} {A B : Col → Set} →
  ((j : Col) → A j → B j) →
  (Cover inc U B → ⊥) → Cover inc U A → ⊥
refuseSmaller inclusion refuse c = refuse (weakenBank inclusion c)

-- The two original factor covers can be joined when their row carriers
-- partition the target. Original uniqueness prevents overpayment.
joinCover : ∀ {Row Col : Set} {inc : Col → Row → Set}
  {U L R : Row → Set} {A B C : Col → Set} →
  ((r : Row) → U r → L r ⊎ R r) →
  ((r : Row) → L r → U r) →
  ((r : Row) → R r → U r) →
  ((r : Row) → L r → R r → ⊥) →
  ((j : Col) → B j → A j) →
  ((j : Col) → C j → A j) →
  Cover inc L B → Cover inc R C → Cover inc U A
joinCover {Row} {Col} {inc} {U} {L} {R} {A} {B} {C}
  split left right disjoint bankL bankR l r = record
  { selected = λ j → Cover.selected l j ⊎ Cover.selected r j
  ; inBank = bank
  ; inRows = inside
  ; pays = pay
  ; unique = once
  }
  where
  bank : (j : Col) → Cover.selected l j ⊎ Cover.selected r j → A j
  bank j (inj₁ p) = bankL j (Cover.inBank l j p)
  bank j (inj₂ p) = bankR j (Cover.inBank r j p)

  inside : (j : Col) (a : Row) →
    Cover.selected l j ⊎ Cover.selected r j → inc j a → U a
  inside j a (inj₁ p) h = left a (Cover.inRows l j a p h)
  inside j a (inj₂ p) h = right a (Cover.inRows r j a p h)

  pay : (a : Row) → U a →
    Σ Col (λ j → (Cover.selected l j ⊎ Cover.selected r j) × inc j a)
  pay a h with split a h
  ... | inj₁ p with Cover.pays l a p
  ...   | j , (s , t) = j , (inj₁ s , t)
  pay a h | inj₂ p with Cover.pays r a p
  ...   | j , (s , t) = j , (inj₂ s , t)

  once : (a : Row) (j k : Col) →
    Cover.selected l j ⊎ Cover.selected r j →
    Cover.selected l k ⊎ Cover.selected r k →
    inc j a → inc k a → j ≡ k
  once a j k (inj₁ p) (inj₁ q) h g = Cover.unique l a j k p q h g
  once a j k (inj₂ p) (inj₂ q) h g = Cover.unique r a j k p q h g
  once a j k (inj₁ p) (inj₂ q) h g =
    ⊥-elim (disjoint a (Cover.inRows l j a p h) (Cover.inRows r k a q g))
  once a j k (inj₂ p) (inj₁ q) h g =
    ⊥-elim (disjoint a (Cover.inRows l k a q g) (Cover.inRows r j a p h))

-- A seam profile is exactly its paid-row predicate. The prefix and local
-- profile must be disjoint, and their union must have the suffix complement.
record ExactSeam {Row : Set} (S P Q : Row → Set) : Set where
  field
    leftInside : (r : Row) → P r → S r
    rightInside : (r : Row) → Q r → S r
    disjoint : (r : Row) → P r → Q r → ⊥
    total : (r : Row) → S r → P r ⊎ Q r

record ThreePayment {Row : Set} (S P B Q : Row → Set) : Set where
  field
    pInside : (r : Row) → P r → S r
    bInside : (r : Row) → B r → S r
    qInside : (r : Row) → Q r → S r
    pbDisjoint : (r : Row) → P r → B r → ⊥
    pqDisjoint : (r : Row) → P r → Q r → ⊥
    bqDisjoint : (r : Row) → B r → Q r → ⊥
    paid : (r : Row) → S r → (P r ⊎ B r) ⊎ Q r

seamJoin : ∀ {Row : Set} {S P B Q : Row → Set} →
  ((r : Row) → P r → B r → ⊥) →
  ExactSeam S (λ r → P r ⊎ B r) Q →
  ThreePayment S P B Q
seamJoin noOverlap e = record
  { pInside = λ r p → ExactSeam.leftInside e r (inj₁ p)
  ; bInside = λ r p → ExactSeam.leftInside e r (inj₂ p)
  ; qInside = ExactSeam.rightInside e
  ; pbDisjoint = noOverlap
  ; pqDisjoint = λ r p q → ExactSeam.disjoint e r (inj₁ p) q
  ; bqDisjoint = λ r p q → ExactSeam.disjoint e r (inj₂ p) q
  ; paid = ExactSeam.total e
  }

seamSplit : ∀ {Row : Set} {S P B Q : Row → Set} →
  ThreePayment S P B Q →
  ((r : Row) → P r → B r → ⊥) ×
  ExactSeam S (λ r → P r ⊎ B r) Q
seamSplit {Row} {S} {P} {B} {Q} t = ThreePayment.pbDisjoint t , record
  { leftInside = inside
  ; rightInside = ThreePayment.qInside t
  ; disjoint = apart
  ; total = ThreePayment.paid t
  }
  where
  inside : (r : Row) → P r ⊎ B r → S r
  inside r (inj₁ p) = ThreePayment.pInside t r p
  inside r (inj₂ p) = ThreePayment.bInside t r p
  apart : (r : Row) → P r ⊎ B r → Q r → ⊥
  apart r (inj₁ p) q = ThreePayment.pqDisjoint t r p q
  apart r (inj₂ p) q = ThreePayment.bqDisjoint t r p q
