module DASHI.Foundations.Paper9SPVNTTGroupedCarryExact where

-- Reuse bounded CRT uniqueness and the existing ordered carry owner.
-- Pairing coefficients changes the radix, not their evaluated integer.
open import DASHI.Core.Prelude
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
import DASHI.Foundations.Paper9SPVNTTCRTExact as CRT
import DASHI.Foundations.Paper9SPVCarryPrefixExact as C

eval : Nat → List Nat → Nat
eval b [] = zero
eval b (x ∷ xs) = x + b * eval b xs

group : Nat → List Nat → List Nat
group b [] = []
group b (x ∷ []) = x ∷ []
group b (x ∷ y ∷ xs) = (x + b * y) ∷ group b xs

groupExact : (b : Nat) (xs : List Nat) →
  eval b xs ≡ eval (b * b) (group b xs)
groupExact b [] = refl
groupExact b (x ∷ []) rewrite *-zeroʳ b | *-zeroʳ (b * b) = refl
groupExact b (x ∷ y ∷ xs) =
  trans (solve 4 (λ a c r t → a :+ r :* (c :+ r :* t)
    := (a :+ r :* c) :+ (r :* r) :* t) refl x y b (eval b xs))
    (cong (λ t → (x + b * y) + (b * b) * t) (groupExact b xs))

carryValue : (d : Nat) (xs : List Nat) →
  C.value d xs ≡ eval (suc d) xs
carryValue d [] = refl
carryValue d (x ∷ xs) =
  cong (λ t → x + suc d * t) (carryValue d xs)

-- Concrete radix conversion used by limb_ntt_crt_group_u32.
grouped32 : (xs : List Nat) →
  eval 65536 xs ≡ C.value 4294967295 (group 65536 xs)
grouped32 xs =
  trans (groupExact 65536 xs) (sym (carryValue 4294967295 (group 65536 xs)))

-- Input coefficient equality is paid by CRT.reconstructExact; output
-- normalization is the existing C.reassemble. Neither asserts that
-- a physical SPIR-V execution has supplied correct transform residues.
