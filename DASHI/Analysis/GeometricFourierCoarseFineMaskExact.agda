{-# OPTIONS --safe #-}
module DASHI.Analysis.GeometricFourierCoarseFineMaskExact where

-- Consumer-relative fibre sums, with literal reopening rather than
-- declaring an aggregate to be an invertible representation.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Integer using (ℤ; +_; _+_; _*_)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver
import DASHI.Core.CoarseFineRelativeFibreExact as F
import DASHI.Analysis.GeometricFourierPackedAlgebraExact as A

coarse : A.Triple → ℤ
coarse (A.triple a b c) = a + b + c

fine : A.Triple → ℤ × ℤ
fine (A.triple a b c) = b , c

reopen : ℤ → ℤ × ℤ → A.Triple
reopen s (b , c) = A.triple (A.sub (A.sub s b) c) b c

reopenSum : ∀ a b c → A.sub (A.sub (a + b + c) b) c ≡ a
reopenSum a b c = solve 3
  (λ a b c → a :+ b :+ c :+ con A.minusOne :* b :+ con A.minusOne :* c := a)
  refl a b c

reopenExact : ∀ t → reopen (coarse t) (fine t) ≡ t
reopenExact (A.triple a b c) = A.tripleExt (reopenSum a b c) refl refl

fibre : F.CoarseFineReopening A.Triple
fibre = F.coarseFineReopening ℤ (ℤ × ℤ) coarse fine reopen reopenExact

-- A character constant along this fibre needs only its sum.
weighted : ℤ → A.Triple → ℤ
weighted w (A.triple a b c) = w * a + w * b + w * c

constantCharacterFactors : ∀ w t → weighted w t ≡ w * coarse t
constantCharacterFactors w (A.triple a b c) = solve 4
  (λ w a b c → w :* a :+ w :* b :+ w :* c := w :* (a :+ b :+ c))
  refl w a b c

-- Arbitrary finite fibre length (including empty sum).
sum : List ℤ → ℤ
sum [] = + 0
sum (x ∷ xs) = x + sum xs

weightedSum : ℤ → List ℤ → ℤ
weightedSum w [] = + 0
weightedSum w (x ∷ xs) = w * x + weightedSum w xs

weightedSumFactors : ∀ w xs → weightedSum w xs ≡ w * sum xs
weightedSumFactors w [] =
  solve 1 (λ w → con (+ 0) := w :* con (+ 0)) refl w
weightedSumFactors w (x ∷ xs) rewrite weightedSumFactors w xs =
  solve 3 (λ w x s → w :* x :+ w :* s := w :* (x :+ s)) refl w x (sum xs)

-- Relative tail and sum determine the original representative.
reopenNonempty : ℤ → List ℤ → List ℤ
reopenNonempty s xs = A.sub s (sum xs) ∷ xs

reopenHead : ∀ x s → A.sub (x + s) s ≡ x
reopenHead x s = solve 2
  (λ x s → x :+ s :+ con A.minusOne :* s := x) refl x s

reopenNonemptyExact : ∀ x xs → reopenNonempty (sum (x ∷ xs)) xs ≡ x ∷ xs
reopenNonemptyExact x xs rewrite reopenHead x (sum xs) = refl

-- The finite F3 row-reduction / physical SWAR bitCount transport and
-- literal native address-partition proof remain separate obligations.
