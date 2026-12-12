module DASHI.Mathematics.Complexity.RecursiveStrassenCoordinateExact where

-- Strassen (1969). Recursive schedule on the ORIGINAL finite matrix
-- carrier, with explicit splitting and reconstruction. No padding or
-- hidden materialization is part of this power-of-two implementation.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Rational using (ℚ) renaming (_*_ to _×ℚ_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (cong; cong₂)
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicTreeGaugeCanonicalFreeBasisExact as F
import DASHI.Physics.YangMills.BalabanClayGate4FiniteCoordinateMatrixEquivalenceExact as M
import DASHI.Physics.YangMills.BalabanClayGate4FiniteCoordinateMatrixCompositionExact as C
import DASHI.Mathematics.Complexity.FiniteCoordinateLPDualGapExact as Q

size : Nat → Nat
size zero = 1
size (suc k) = size k + size k

append : ∀ {A m n} → F.Vec A m → F.Vec A n → F.Vec A (m + n)
append F.vnil ys = ys
append (x F.v∷ xs) ys = x F.v∷ append xs ys

split : ∀ {A n} m → F.Vec A (m + n) → F.Vec A m × F.Vec A n
split zero xs = F.vnil , xs
split (suc m) (x F.v∷ xs) with split m xs
... | l , r = (x F.v∷ l) , r

joinSplit : ∀ {A n} m (xs : F.Vec A (m + n)) →
  append (proj₁ (split m xs)) (proj₂ (split m xs)) ≡ xs
joinSplit zero xs = refl
joinSplit (suc m) (x F.v∷ xs)
  with split m xs | joinSplit m xs
... | l , r | eq = cong (x F.v∷_) eq

splitAppend : ∀ {A m n} (xs : F.Vec A m) (ys : F.Vec A n) →
  split m (append xs ys) ≡ (xs , ys)
splitAppend F.vnil ys = refl
splitAppend (x F.v∷ xs) ys rewrite splitAppend xs ys = refl

mapV : ∀ {A B n} → (A → B) → F.Vec A n → F.Vec B n
mapV f F.vnil = F.vnil
mapV f (x F.v∷ xs) = f x F.v∷ mapV f xs

zipV : ∀ {A B D n} → (A → B → D) → F.Vec A n → F.Vec B n → F.Vec D n
zipV f F.vnil F.vnil = F.vnil
zipV f (x F.v∷ xs) (y F.v∷ ys) = f x y F.v∷ zipV f xs ys

Mat : Nat → Set
Mat = M.FiniteMatrix ℚ

record Blocks (n : Nat) : Set where
  constructor block
  field a b c d : Mat n
open Blocks

splitBlocks : ∀ n → Mat (n + n) → Blocks n
splitBlocks n x with split n x
... | top , bottom = block
  (mapV (λ r → proj₁ (split n r)) top)
  (mapV (λ r → proj₂ (split n r)) top)
  (mapV (λ r → proj₁ (split n r)) bottom)
  (mapV (λ r → proj₂ (split n r)) bottom)

joinBlocks : ∀ {n} → Blocks n → Mat (n + n)
joinBlocks (block a b c d) =
  append (zipV append a b) (zipV append c d)

joinRows : ∀ {n rows} (x : F.Vec (F.Vec ℚ (n + n)) rows) →
  zipV append (mapV (λ r → proj₁ (split n r)) x)
              (mapV (λ r → proj₂ (split n r)) x) ≡ x
joinRows F.vnil = refl
joinRows {n} (r F.v∷ rs) =
  cong₂ F._v∷_ (joinSplit n r) (joinRows rs)

joinBlocksSplit : ∀ n (x : Mat (n + n)) → joinBlocks (splitBlocks n x) ≡ x
joinBlocksSplit n x with split n x | joinSplit n x
... | top , bottom | eq =
  transLocal (cong₂ append (joinRows top) (joinRows bottom)) eq
  where
  transLocal : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  transLocal refl q = q

add sub : ∀ {n} → Mat n → Mat n → Mat n
add = M.addMatrix Q.algebra
sub = zipV Q.sub

rankSeven : (k : Nat) → Mat (size k) → Mat (size k) → Mat (size k)
rankSeven zero ((a F.v∷ F.vnil) F.v∷ F.vnil)
               ((b F.v∷ F.vnil) F.v∷ F.vnil) =
  ((a ×ℚ b) F.v∷ F.vnil) F.v∷ F.vnil
rankSeven (suc k) A B with splitBlocks (size k) A | splitBlocks (size k) B
... | block a b c d | block e f g h =
  let p = rankSeven k (add a d) (add e h)
      q = rankSeven k (add c d) e
      r = rankSeven k a (sub f h)
      s = rankSeven k d (sub g e)
      t = rankSeven k (add a b) h
      u = rankSeven k (sub c a) (add e f)
      v = rankSeven k (sub b d) (add g h)
  in joinBlocks (block (add (sub (add p s) t) v) (add r t)
    (add q s) (add (add (sub p q) r) u))

reference : (k : Nat) → Mat (size k) → Mat (size k) → Mat (size k)
reference k = C.multiplyMatrix Q.laws

-- Arithmetic schedule counts, exclusive of allocation and movement.
products : Nat → Nat
products zero = 1
products (suc k) = 7 * products k

additions : Nat → Nat
additions zero = 0
additions (suc k) = 7 * additions k + 18 * (size k * size k)

productsAt32 : products 5 ≡ 16807
productsAt32 = refl
additionsAt4 : additions 2 ≡ 198
additionsAt4 = refl

-- The source-facing equality is a remaining theorem, not a field named
-- proof or an inference from the executable regression. Its proof needs
-- the noncommutative block identities and block product of reference.
RankSevenCorrect : Set
RankSevenCorrect = ∀ k (A B : Mat (size k)) → rankSeven k A B ≡ reference k A B
