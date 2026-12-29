module DASHI.Mathematics.Complexity.PNPTerminalResidualTruncationExact where

-- Finite binary residual presentation. Source-to-tree exactness is
-- a separate obligation; overflow is never promoted to rejection.
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (sym; trans)

data Tree : Nat → Set where
  leaf : Bool → Tree zero
  fork : ∀ {n} → Tree n → Tree n → Tree (suc n)

both : Bool → Bool → Bool
both false b = false
both true b = b

read : ∀ {n} → Tree n → Vec Bool n → Bool
read (leaf b) [] = b
read (fork l r) (false ∷ xs) = read l xs
read (fork l r) (true ∷ xs) = read r xs

empty : (n : Nat) → Tree n
empty zero = leaf false
empty (suc n) = fork (empty n) (empty n)

emptyRead : ∀ {n} (xs : Vec Bool n) → read (empty n) xs ≡ false
emptyRead [] = refl
emptyRead (false ∷ xs) = emptyRead xs
emptyRead (true ∷ xs) = emptyRead xs

Allowed : Set
Allowed = (n : Nat) → Tree n → Bool

survive : ∀ {n} → Allowed → Tree n → Vec Bool n → Bool
survive {zero} allow (leaf b) [] = allow zero (leaf b)
survive {suc n} allow (fork l r) (false ∷ xs) =
  both (allow (suc n) (fork l r)) (survive allow l xs)
survive {suc n} allow (fork l r) (true ∷ xs) =
  both (allow (suc n) (fork l r)) (survive allow r xs)

trim : ∀ {n} → Allowed → Tree n → Tree n
trim {zero} allow (leaf b) with allow zero (leaf b)
... | false = leaf false
... | true = leaf b
trim {suc n} allow (fork l r) with allow (suc n) (fork l r)
... | false = empty (suc n)
... | true = fork (trim allow l) (trim allow r)

trimExact : ∀ {n} (allow : Allowed) (t : Tree n) (xs : Vec Bool n) →
  read (trim allow t) xs ≡ both (survive allow t xs) (read t xs)
trimExact allow (leaf b) [] with allow zero (leaf b)
... | false = refl
... | true = refl
trimExact {suc n} allow (fork l r) (false ∷ xs)
  with allow (suc n) (fork l r)
... | false = emptyRead xs
... | true = trimExact allow l xs
trimExact {suc n} allow (fork l r) (true ∷ xs)
  with allow (suc n) (fork l r)
... | false = emptyRead xs
... | true = trimExact allow r xs

bothTrueRight : ∀ a b → both a b ≡ true → b ≡ true
bothTrueRight false b ()
bothTrueRight true b p = p

trimSound : ∀ {n} (allow : Allowed) (t : Tree n) (xs : Vec Bool n) →
  read (trim allow t) xs ≡ true → read t xs ≡ true
trimSound allow t xs p =
  bothTrueRight (survive allow t xs) (read t xs)
    (trans (sym (trimExact allow t xs)) p)
