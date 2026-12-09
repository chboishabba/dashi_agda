module DASHI.Analysis.GeometricFourierFibreCacheExact where

-- Literal integer identities for the retained coarse cache. Reuse the
-- original coarse/fine reopening and signed arithmetic owners.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Integer using (ℤ; +_; _+_; _*_)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver
import DASHI.Analysis.GeometricFourierPackedAlgebraExact as A
import DASHI.Analysis.GeometricFourierCoarseFineMaskExact as F

-- An original edit (old -> new) alters a fibre sum by new-old.
editSum : ∀ s old new →
  (s + old) + A.sub new old ≡ s + new
editSum s old new = solve 3
  (λ s o n → s :+ o :+ (n :+ con A.minusOne :* o) := s :+ n)
  refl s old new

-- Coalescing disjoint source edits at one destination is exact.
coalescedEdits : ∀ s a b c d →
  ((s + a + b) + A.sub c a) + A.sub d b ≡ s + c + d
coalescedEdits s a b c d = solve 5
  (λ s a b c d →
    s :+ a :+ b :+ (c :+ con A.minusOne :* a) :+
    (d :+ con A.minusOne :* b) := s :+ c :+ d)
  refl s a b c d

-- Cancellation means no coarse write is needed, not that no fine edit occurred.
cancelEdits : ∀ s d → (s + d) + A.minusOne * d ≡ s
cancelEdits s d = solve 2
  (λ s d → s :+ d :+ con A.minusOne :* d := s) refl s d

-- Refine one ternary parent into three child sums. Only two need be
-- measured when the parent is exact and the children partition it.
thirdChild : ∀ a b c →
  A.sub (A.sub (a + b + c) a) b ≡ c
thirdChild a b c = solve 3
  (λ a b c → a :+ b :+ c :+ con A.minusOne :* a :+
    con A.minusOne :* b := c) refl a b c

-- Arbitrary finite extension index: the retained parent and all other
-- child sums determine the omitted child, via the original finite reopening.
lastChild : ∀ a xs →
  A.sub (a + F.sum xs) (F.sum xs) ≡ a
lastChild a xs = F.reopenHead a (F.sum xs)

-- The following identity is the lattice congruence substitution over Z.
-- Modular inverse existence and finite kernel coverage are separate
-- obligations, not asserted by this ring normalization.
latticeSubstitution : ∀ A₀ B₀ i j t u →
  A₀ * (i + t * u) + B₀ * j ≡ (A₀ * i + B₀ * j) + A₀ * t * u
latticeSubstitution a b i j t u = solve 6
  (λ a b i j t u →
    a :* (i :+ t :* u) :+ b :* j := (a :* i :+ b :* j) :+ a :* t :* u)
  refl a b i j t u
