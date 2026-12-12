module DASHI.Cognition.PNF.X369PlatonicFiniteKeyCeilingExact where

-- Cheng, Liu, Yau, Ré (Plato's Key, 2026): frozen hidden-state swaps.
-- DASHI extension: finite candidate-bank upper bound, not a theorem
-- about unrestricted nonlinear maps. Original Leech-LILA: Kornienko.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Nat.Base using (_≤_; _⊔_; z≤n)
import Data.Nat.Properties as N
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Product using (Σ; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
import DASHI.Core.ConsumerDescentMinimalObserverExact as D

maximum : ∀ {n} → Vec Nat n → Nat
maximum [] = zero
maximum (x ∷ xs) = x ⊔ maximum xs

choiceBound : ∀ {n} (xs : Vec Nat n) (i : Fin n) →
  lookup xs i ≤ maximum xs
choiceBound (x ∷ xs) fzero = N.m≤m⊔n x (maximum xs)
choiceBound (x ∷ xs) (fsuc i) =
  N.≤-trans (choiceBound xs i) (N.m≤n⊔m x (maximum xs))

-- A nonempty finite bank has an actual maximising choice.
attains : ∀ {n} (xs : Vec Nat (suc n)) →
  Σ (Fin (suc n)) (λ i → lookup xs i ≡ maximum xs)
attains {zero} (x ∷ []) rewrite N.⊔-identityʳ x = fzero , refl
attains {suc n} (x ∷ y ∷ ys) with attains (y ∷ ys) | N.≤-total x (maximum (y ∷ ys))
... | i , eq | inj₁ le rewrite N.m≤n⇒m⊔n≡n le = fsuc i , eq
... | i , eq | inj₂ le rewrite N.m≥n⇒m⊔n≡m le = fzero , refl

-- Existing descent criterion, not another compression framework.
-- A chart that preserves the joined consumer must preserve every
-- distinguishing outcome; a single routing readout is not enough.
consumerBound : ∀ {H Z O : Set} (chart : H → Z) (consume : H → O) →
  D.FactorsThrough chart consume → D.FibreConstantFor chart consume
consumerBound chart consume = D.factorsThroughImpliesFibreConstant

-- Sum of independent finite group ceilings; each group's counts already
-- incorporate the demand/context collisions of the chosen chart.
sum : ∀ {n} → Vec Nat n → Nat
sum [] = zero
sum (x ∷ xs) = x + sum xs

maxima : ∀ {n k} → Vec (Vec Nat k) n → Vec Nat n
maxima [] = []
maxima (xs ∷ xss) = maximum xs ∷ maxima xss

chosen : ∀ {n k} → Vec (Vec Nat k) n → Vec (Fin k) n → Vec Nat n
chosen [] [] = []
chosen (xs ∷ xss) (i ∷ is) = lookup xs i ∷ chosen xss is

jointBound : ∀ {n k} (xs : Vec (Vec Nat k) n) (is : Vec (Fin k) n) →
  sum (chosen xs is) ≤ sum (maxima xs)
jointBound [] [] = z≤n
jointBound (xs ∷ xss) (i ∷ is) =
  N.+-mono-≤ (choiceBound xs i) (jointBound xss is)
