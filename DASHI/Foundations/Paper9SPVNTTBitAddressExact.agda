module DASHI.Foundations.Paper9SPVNTTBitAddressExact where

-- Fixed-width bit reversal is structural, never an unbounded permutation.
-- The low digit of the original address is the high digit of its
-- bit-reversed block address. Classical radix-2 indexing.
open import DASHI.Core.Prelude
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)

data Bits : Nat → Set where
  end : Bits zero
  bit : ∀ {n} → Bool → Bits n → Bits (suc n)

snoc : ∀ {n} → Bits n → Bool → Bits (suc n)
snoc end b = bit b end
snoc (bit a as) b = bit a (snoc as b)

reverse : ∀ {n} → Bits n → Bits n
reverse end = end
reverse (bit b bs) = snoc (reverse bs) b

reverseSnoc : ∀ {n} (bs : Bits n) b → reverse (snoc bs b) ≡ bit b (reverse bs)
reverseSnoc end b = refl
reverseSnoc (bit a as) b rewrite reverseSnoc as b = refl

involution : ∀ {n} (bs : Bits n) → reverse (reverse bs) ≡ bs
involution end = refl
involution (bit b bs) =
  trans (reverseSnoc (reverse bs) b) (cong (bit b) (involution bs))

injective : ∀ {n} {a b : Bits n} → reverse a ≡ reverse b → a ≡ b
injective {a = a} {b = b} eq =
  trans (sym (involution a)) (trans (cong reverse eq) (involution b))

digit : Bool → Nat
digit false = zero
digit true = 1

size : Nat → Nat
size zero = 1
size (suc n) = 2 * size n

low high : ∀ {n} → Bits n → Nat
low end = zero
low (bit b bs) = digit b + 2 * low bs
high end = zero
high (bit {n} b bs) = digit b * size n + high bs

snocHigh : ∀ {n} (bs : Bits n) b → high (snoc bs b) ≡ 2 * high bs + digit b
snocHigh end b with b
... | false = refl
... | true = refl
snocHigh (bit {n} a as) b rewrite snocHigh as b =
  solve 4 (λ a s h b →
    a :* (con 2 :* s) :+ (con 2 :* h :+ b) :=
    con 2 :* (a :* s :+ h) :+ b)
    refl (digit a) (size n) (high as) (digit b)

reverseAddress : ∀ {n} (bs : Bits n) → high (reverse bs) ≡ low bs
reverseAddress end = refl
reverseAddress (bit b bs) =
  trans (snocHigh (reverse bs) b)
    (trans (cong (λ x → 2 * x + digit b) (reverseAddress bs))
      (+-comm (2 * low bs) (digit b)))

-- A consecutive block after bit reversal therefore corresponds to
-- one strided original subsequence (high input bits vary, low fixed).
-- Remaining: concrete u32 bitfieldReverse instruction decode and
-- dispatch buffer write correspondence, not another permutation law.

-- A new low-source bit occupies the next strided position. Together
-- with snocHigh this is the actual contiguous-block/strided-source weld.
lowSnoc : ∀ {n} (bs : Bits n) b → low (snoc bs b) ≡ low bs + size n * digit b
lowSnoc end false = refl
lowSnoc end true = refl
lowSnoc (bit {n} a as) b rewrite lowSnoc as b =
  solve 4 (λ a l s b →
    a :+ con 2 :* (l :+ s :* b) :=
    (a :+ con 2 :* l) :+ (con 2 :* s) :* b)
    refl (digit a) (low as) (size n) (digit b)
