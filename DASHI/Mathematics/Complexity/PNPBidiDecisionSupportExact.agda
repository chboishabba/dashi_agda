{-# OPTIONS --safe #-}
module DASHI.Mathematics.Complexity.PNPBidiDecisionSupportExact where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import DASHI.Core.Prelude using (⊥; ⊥-elim; _⊎_; inj₁; inj₂)

positive : Nat → Bool
positive zero = false
positive (suc n) = true

orB : Bool → Bool → Bool
orB false b = b
orB true b = true

andB : Bool → Bool → Bool
andB false b = false
andB true b = b

supportAdd : (a b : Nat) →
  positive (a + b) ≡ orB (positive a) (positive b)
supportAdd zero b = refl
supportAdd (suc a) b = refl

mulZero : (a : Nat) → a * zero ≡ zero
mulZero zero = refl
mulZero (suc a) = mulZero a

supportMul : (a b : Nat) →
  positive (a * b) ≡ andB (positive a) (positive b)
supportMul zero b = refl
supportMul (suc a) zero rewrite mulZero a = refl
supportMul (suc a) (suc b) = refl

record Compatible {Row : Set}
  (R A B : Row → Set) : Set where
  field
    disjoint : (r : Row) → A r → B r → ⊥
    required : (r : Row) → R r → A r ⊎ B r

-- Pair projection retains the actual forward selection and a
-- compatible backward witness, not merely independent marginals.
record Projected {Row : Set}
  (Left Right : (Row → Set) → Set)
  (R A : Row → Set) : Set₁ where
  field
    forward : Left A
    partner : Row → Set
    backward : Right partner
    meet : Compatible R A partner

retainCompatible : ∀ {Row : Set}
  (Left Right : (Row → Set) → Set)
  (R A B : Row → Set) →
  Left A → Right B → Compatible R A B →
  Projected Left Right R A
retainCompatible Left Right R A B a b c = record
  { forward = a ; partner = B ; backward = b ; meet = c }

-- If every other factor lacks an original row, its unique possible
-- forward factor must pay it in any complete backward realization.
uniquePayment : ∀ {Row : Set} (R A Other : Row → Set) →
  ((r : Row) → R r → A r ⊎ Other r) →
  ((r : Row) → R r → Other r → ⊥) →
  (r : Row) → R r → A r
uniquePayment R A Other complete excluded r req with complete r req
... | inj₁ a = a
... | inj₂ b = ⊥-elim (excluded r req b)

mandatoryConflict : ∀ {Row : Set} (A B : Row → Set) →
  ((r : Row) → A r → B r → ⊥) →
  (r : Row) → A r → B r → ⊥
mandatoryConflict A B apart r a b = apart r a b

-- Local projection and envelopes are necessary tests. No assertion
-- that repeated pair projection yields complete global compatibility,
-- or that the complete residual demand-state population is polynomial.
