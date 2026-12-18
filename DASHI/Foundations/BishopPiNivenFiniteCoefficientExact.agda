module DASHI.Foundations.BishopPiNivenFiniteCoefficientExact where

-- Concrete finite integer-scaled Niven polynomial and F''+F=f.
-- No general derivative, integral or arbitrary analytic law assumed.
-- Niven's classical construction; source-written, unaccepted.

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
import Data.Nat.Base as N
import Data.Nat.Properties as NP
import Data.Nat.Combinatorics as Comb
open import Data.Nat.Solver renaming (module +-*-Solver to NSolver)
open NSolver using () renaming
  (solve to ns; _:+_ to _⊕_; _:*_ to _⊗_; con to nk; _:=_ to _⊜_)
open import Data.Integer.Base using (ℤ; +_; _+_; _*_; -_)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans; subst)
import DASHI.Foundations.BishopChudnovskyFactorialHornerSuffixExact as H

length : List ℤ → Nat
length [] = zero
length (_ ∷ xs) = suc (length xs)

at : List ℤ → Nat → ℤ
at [] k = + 0
at (a ∷ xs) zero = a
at (a ∷ xs) (suc k) = at xs k

atHigh : ∀ xs k → length xs N.≤ k → at xs k ≡ + 0
atHigh [] k le = refl
atHigh (a ∷ xs) zero ()
atHigh (a ∷ xs) (suc k) (N.s≤s le) = atHigh xs k le

-- Coefficient of formal second derivative.
weight : Nat → ℤ
weight k = + (suc k N.* suc (suc k))

D2 : (Nat → ℤ) → Nat → ℤ
D2 f k = weight k * f (suc (suc k))

minusOne : ℤ
minusOne = - (+ 1)

adjoint : Nat → (Nat → ℤ) → Nat → ℤ
adjoint zero f k = + 0
adjoint (suc r) f k = f k + minusOne * D2 (adjoint r f) k

jump : Nat → Nat → Nat
jump zero k = k
jump (suc r) k = jump r (suc (suc k))

jumpEq : ∀ r k → jump r k ≡ k N.+ (2 N.* r)
jumpEq zero k = sym (NP.+-identityʳ k)
jumpEq (suc r) k = trans (jumpEq r (suc (suc k)))
  (ns 2 (λ k r → (nk 2 ⊕ k) ⊕ (nk 2 ⊗ r) ⊜ k ⊕ (nk 2 ⊗ (nk 1 ⊕ r))) refl k r)

jumpGrow : ∀ r k → r N.≤ jump r k
jumpGrow r k = subst (r N.≤_) (sym (jumpEq r k))
  (NP.≤-trans (NP.m≤n*m r 2) (NP.m≤n+m (2 N.* r) k))

-- Descending recurrence terminates on actual finite support.
stable : ∀ f b → (∀ k → b N.≤ k → f k ≡ + 0) →
  ∀ r k → b N.≤ jump r k → adjoint (suc r) f k ≡ adjoint r f k
stable f b support zero k le rewrite support k le =
  solve 1 (λ w → con (+ 0) :+ con minusOne :* (w :* con (+ 0)) := con (+ 0)) refl (weight k)
stable f b support (suc r) k le =
  cong (λ v → f k + minusOne * (weight k * v))
    (stable f b support r (suc (suc k)) le)

closed : ∀ xs k → adjoint (length xs) (at xs) k +
  D2 (adjoint (length xs) (at xs)) k ≡ at xs k
closed xs k =
  let r = length xs
      f = at xs
      v = D2 (adjoint r f) k
  in trans
    (cong (_+ v) (sym (stable f r (atHigh xs) r k (jumpGrow r k))))
    (solve 2 (λ a v → (a :+ con minusOne :* v) :+ v := a) refl (f k) v)

-- The coefficient vector represents x^n (a-b*x)^n, i.e. n! f(x).
coefficients : (a b n k count : Nat) → List ℤ
coefficients a b n k zero = []
coefficients a b n k (suc count) =
  ((+ (n Comb.C k)) * (+ (a N.^ (n N.∸ k))) * H.pow (- (+ b)) k)
  ∷ coefficients a b n (suc k) count

shiftZeros : Nat → List ℤ → List ℤ
shiftZeros zero xs = xs
shiftZeros (suc n) xs = (+ 0) ∷ shiftZeros n xs

niven : Nat → Nat → Nat → List ℤ
niven a b n = shiftZeros n (coefficients a b n zero (suc n))

nivenF : Nat → Nat → Nat → Nat → ℤ
nivenF a b n = adjoint (length (niven a b n)) (at (niven a b n))

nivenODE : ∀ a b n k →
  nivenF a b n k + D2 (nivenF a b n) k ≡ at (niven a b n) k
nivenODE a b n k = closed (niven a b n) k
