module DASHI.Crypto.BoundedRecoveryResidualWeldRegression where

-- Exhaustive five-residue fixture for the literal cubic x^3 = x.
-- This is a tiny field identity, not a deployed cryptographic parameter.
open import Agda.Builtin.Nat using (Nat; zero; suc; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)

data F5 : Set where
  r0 r1 r2 r3 r4 : F5

representative : F5 → Nat
representative r0 = 0
representative r1 = 1
representative r2 = 2
representative r3 = 3
representative r4 = 4

mod5 : Nat → Nat
mod5 zero = 0
mod5 (suc zero) = 1
mod5 (suc (suc zero)) = 2
mod5 (suc (suc (suc zero))) = 3
mod5 (suc (suc (suc (suc zero)))) = 4
mod5 (suc (suc (suc (suc (suc n))))) = mod5 n

CubicZero : F5 → Set
CubicZero x = mod5 (representative x * representative x * representative x) ≡ representative x

data SignedTernary : F5 → Set where
  negative : SignedTernary r4
  neutral : SignedTernary r0
  positive : SignedTernary r1

forward : ∀ {x} → SignedTernary x → CubicZero x
forward negative = refl
forward neutral = refl
forward positive = refl

reverse : ∀ {x} → CubicZero x → SignedTernary x
reverse {r0} _ = neutral
reverse {r1} _ = positive
reverse {r2} ()
reverse {r3} ()
reverse {r4} _ = negative
