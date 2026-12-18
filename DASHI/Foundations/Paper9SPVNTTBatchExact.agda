module DASHI.Foundations.Paper9SPVNTTBatchExact where

-- Ordered dual-prime staging: the transform lengths are supplied by
-- the existing exact NTT shape owner. This proves the address geometry
-- and ordering, not shader execution or NTT correctness itself.
open import DASHI.Core.Prelude
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
import DASHI.Foundations.Paper9SPVCarryPrefixExact as C
import DASHI.Foundations.Paper9SPVBlockCarryExact as B

uploadNext : (o n : Nat) → 4 * o + 4 * n ≡ 4 * (o + n)
uploadNext o n = solve 2 (λ x y → con 4 :* x :+ con 4 :* y := con 4 :* (x :+ y)) refl o n

downloadNext : (o n : Nat) → 2 * o + 2 * n ≡ 2 * (o + n)
downloadNext o n = solve 2 (λ x y → con 2 :* x :+ con 2 :* y := con 2 :* (x :+ y)) refl o n

uploadPair : (o n : Nat) → (4 * o + 2 * n) + 2 * n ≡ 4 * (o + n)
uploadPair o n = solve 2 (λ x y → (con 4 :* x :+ con 2 :* y) :+ con 2 :* y := con 4 :* (x :+ y)) refl o n

downloadPair : (o n : Nat) → (2 * o + n) + n ≡ 2 * (o + n)
downloadPair o n = solve 2 (λ x y → (con 2 :* x :+ y) :+ y := con 2 :* (x :+ y)) refl o n

extent : Nat → List Nat → Nat
extent o [] = o
extent o (n ∷ ns) = extent (o + n) ns

extentAppend : (o : Nat) (xs ys : List Nat) →
  extent o (C.append xs ys) ≡ extent (extent o xs) ys
extentAppend o [] ys = refl
extentAppend o (x ∷ xs) ys = extentAppend (o + x) xs ys

-- Consumer results retain the original index order across chunk boundaries.
mapOrdered : ∀ {A D : Set} → (A → D) → List A → List D
mapOrdered f [] = []
mapOrdered f (x ∷ xs) = f x ∷ mapOrdered f xs

mapAppend : ∀ {A D : Set} (f : A → D) (xs ys : List A) →
  mapOrdered f (C.append xs ys) ≡ C.append (mapOrdered f xs) (mapOrdered f ys)
mapAppend f [] ys = refl
mapAppend f (x ∷ xs) ys = cong (λ z → f x ∷ z) (mapAppend f xs ys)

chunkResults : ∀ {A D : Set} → (A → D) → List (List A) → List D
chunkResults f [] = []
chunkResults f (xs ∷ xss) = C.append (mapOrdered f xs) (chunkResults f xss)

chunkOrderExact : ∀ {A D : Set} (f : A → D) (blocks : List (List A)) →
  mapOrdered f (B.flatten blocks) ≡ chunkResults f blocks
chunkOrderExact f [] = refl
chunkOrderExact f (xs ∷ xss) =
  trans (mapAppend f xs (B.flatten xss))
        (cong (C.append (mapOrdered f xs)) (chunkOrderExact f xss))
