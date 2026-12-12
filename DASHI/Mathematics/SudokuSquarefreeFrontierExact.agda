{-# OPTIONS --safe #-}
module DASHI.Mathematics.SudokuSquarefreeFrontierExact where

open import DASHI.Core.Prelude

-- Actual squarefree bit transition: candidate footprint is the three
-- non-cell incidence rows, one cell factor is consumed at each layer.
-- Expiry is the mask of internal rows whose LAST possible incident
-- factor has just been consumed. Boundary rows never expire.

or : Bool → Bool → Bool
or false b = b
or true b = true

and : Bool → Bool → Bool
and false b = false
and true b = b

not : Bool → Bool
not false = true
not true = false

module Frontier (Row : Set) where
  Mask : Set
  Mask = Row → Bool

  union : Mask → Mask → Mask
  union a b q = or (a q) (b q)

  Disjoint : Mask → Mask → Set
  Disjoint a b = ∀ q → and (a q) (b q) ≡ false

  Covers : Mask → Mask → Set
  Covers a required = ∀ q → required q ≡ true → a q ≡ true

  forget : Mask → Mask → Mask
  forget a expired q = and (not (expired q)) (a q)

  next : Mask → Mask → Mask → Mask
  next a term expired = forget (union a term) expired

  record Admitted (a term expired : Mask) : Set where
    field
      noOverlap : Disjoint a term
      finalObligations : Covers (union a term) expired
  open Admitted

  forgetExpired : (a expired : Mask) (q : Row) →
    expired q ≡ true → forget a expired q ≡ false
  forgetExpired a expired q eq rewrite eq = refl

  forgetRetained : (a expired : Mask) (q : Row) →
    expired q ≡ false → forget a expired q ≡ a q
  forgetRetained a expired q eq rewrite eq = refl

  -- Exact last-use cut: if a future term has no expired incidence,
  -- removing the retired coordinates preserves its collision test.
  forgetDisjointForward : (a expired future : Mask) →
    Disjoint a future → Disjoint (forget a expired) future
  forgetDisjointForward a expired future ok q with expired q
  ... | false = ok q
  ... | true = refl

  restoreCollision : (a expired future : Bool) →
    and expired future ≡ false →
    and (and (not expired) a) future ≡ false →
    and a future ≡ false
  restoreCollision a false future absent ok = ok
  restoreCollision false true false absent ok = refl
  restoreCollision true true false absent ok = refl
  restoreCollision a true true () ok

  forgetDisjointBackward : (a expired future : Mask) →
    Disjoint expired future →
    Disjoint (forget a expired) future → Disjoint a future
  forgetDisjointBackward a expired future absent ok q =
    restoreCollision (a q) (expired q) (future q) (absent q) (ok q)

  -- Admitted retirement cannot drop an unpaid internal constraint.
  paidBeforeRetirement : (a term expired : Mask) →
    Admitted a term expired → (q : Row) →
    expired q ≡ true → union a term q ≡ true
  paidBeforeRetirement a term expired ok q eq =
    finalObligations ok q eq

  -- Concrete forward and backward laws on the bit carrier. Future
  -- factors and their expiry masks are disjoint from retired rows.
  -- Therefore equality on retained rows is the exact merge key.
  AgreeOn : Mask → Mask → Mask → Set
  AgreeOn a b retained = ∀ q → retained q ≡ true → a q ≡ b q

  sameNextOnRetained : (a b term expired retained : Mask) →
    AgreeOn a b retained →
    AgreeOn (next a term expired) (next b term expired) retained
  sameNextOnRetained a b term expired retained same q eq
    rewrite same q eq = refl

-- Positive support is not the union of two retained witnesses.
-- A coefficient has the count cap and the union of ALL paths'
-- candidate marks. These membership laws are the actual merge and
-- extension operations of the native coefficient payload.
module Payload (Candidate : Set) where
  infixr 5 _++_
  _++_ : ∀ {A : Set} → List A → List A → List A
  [] ++ ys = ys
  (x ∷ xs) ++ ys = x ∷ (xs ++ ys)

  data Member (i : Candidate) : List Candidate → Set where
    here : ∀ {xs} → Member i (i ∷ xs)
    there : ∀ {x xs} → Member i xs → Member i (x ∷ xs)

  data Supported (i : Candidate) : List (List Candidate) → Set where
    first : ∀ {x xs} → Member i x → Supported i (x ∷ xs)
    later : ∀ {x xs} → Supported i xs → Supported i (x ∷ xs)

  mergeForward : ∀ {i xs ys} →
    Supported i xs ⊎ Supported i ys → Supported i (xs ++ ys)
  mergeForward {xs = []} (inj₁ ())
  mergeForward {xs = []} (inj₂ y) = y
  mergeForward {xs = x ∷ xs} (inj₁ (first p)) = first p
  mergeForward {xs = x ∷ xs} (inj₁ (later p)) =
    later (mergeForward {xs = xs} (inj₁ p))
  mergeForward {xs = x ∷ xs} (inj₂ p) =
    later (mergeForward {xs = xs} (inj₂ p))

  mergeBackward : ∀ {i} (xs ys : List (List Candidate)) →
    Supported i (xs ++ ys) → Supported i xs ⊎ Supported i ys
  mergeBackward [] ys p = inj₂ p
  mergeBackward (x ∷ xs) ys (first p) = inj₁ (first p)
  mergeBackward (x ∷ xs) ys (later p) with mergeBackward xs ys p
  ... | inj₁ q = inj₁ (later q)
  ... | inj₂ q = inj₂ q

  extend : Candidate → List (List Candidate) → List (List Candidate)
  extend c [] = []
  extend c (x ∷ xs) = (c ∷ x) ∷ extend c xs

  data Inhabited : List (List Candidate) → Set where
    nonempty : ∀ {x xs} → Inhabited (x ∷ xs)

  extensionRetains : ∀ {i} (c : Candidate) {xs} →
    Supported i xs → Supported i (extend c xs)
  extensionRetains c (first p) = first (there p)
  extensionRetains c (later p) = later (extensionRetains c p)

  extensionMarks : (c : Candidate) {xs : List (List Candidate)} →
    Inhabited xs → Supported c (extend c xs)
  extensionMarks c nonempty = first here

  extensionOrigin : ∀ {i} (c : Candidate)
    (xs : List (List Candidate)) → Supported i (extend c xs) →
    (i ≡ c × Inhabited xs) ⊎ Supported i xs
  extensionOrigin c [] ()
  extensionOrigin c (x ∷ xs) (first here) = inj₁ (refl , nonempty)
  extensionOrigin c (x ∷ xs) (first (there p)) = inj₂ (first p)
  extensionOrigin c (x ∷ xs) (later p) with extensionOrigin c xs p
  ... | inj₁ (eq , inhabited) = inj₁ (eq , nonempty)
  ... | inj₂ q = inj₂ (later q)

-- Capped arithmetic is already owned by SudokuBandBoundaryJoin.capPlus /
-- capTimes. The remaining concrete lowering is finite list/map layer
-- completeness, the last-use schedule from the actual six-coordinate
-- incidence and native byte-level equivalence, not another inverse axiom.
