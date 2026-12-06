module DASHI.Foundations.Paper9SPVFixedWidthExact where

-- Original operand widths, not a promise from the output buffer.
-- The entire emitted list, including padded columns, is interpreted
-- in the existing carry value carrier. High cells must vanish.
open import DASHI.Core.Prelude
import DASHI.Foundations.Paper9SPVCarryPrefixExact as C

length : List Nat → Nat
length [] = zero
length (_ ∷ xs) = suc (length xs)

data Digits (d : Nat) : List Nat → Set where
  nil : Digits d []
  cons : ∀ {x xs} → x < suc d → Digits d xs → Digits d (x ∷ xs)

digitStep : ∀ d x v → x < suc d → suc (x + suc d * v) ≤ suc d * suc v
digitStep d x v xb =
  subst (suc (x + suc d * v) ≤_) (sym (*-suc (suc d) v))
    (+-mono-≤ xb ≤-refl)

valueBound : ∀ {d xs} → Digits d xs → C.value d xs < (suc d ^ length xs)
valueBound nil = ≤-refl
valueBound {d} (cons {x} {xs} xb rest) =
  ≤-trans (digitStep d x (C.value d xs) xb)
    (*-monoʳ-≤ (suc d) (valueBound rest))

powPositive : ∀ d n → 1 ≤ suc d ^ n
powPositive d zero = ≤-refl
powPositive d (suc n) = *-mono-≤ (s≤s z≤n) (powPositive d n)

strictRight : ∀ a b c → a < b → 1 ≤ c → a * c < b * c
strictRight a b zero ab ()
strictRight a b (suc c) ab pos = *-monoˡ-< (suc c) ab

productWidth : ∀ {d xs ys} → Digits d xs → Digits d ys →
  C.value d xs * C.value d ys < suc d ^ (length xs + length ys)
productWidth {d} {xs} {ys} dx dy =
  subst (C.value d xs * C.value d ys <_) (sym (^-distribˡ-+-* (suc d) (length xs) (length ys)))
    (≤-<-trans (*-monoʳ-≤ (C.value d xs) (<⇒≤ (valueBound dy)))
      (strictRight (C.value d xs) (suc d ^ length xs) (suc d ^ length ys)
        (valueBound dx) (powPositive d (length ys))))

drop : Nat → List Nat → List Nat
drop zero xs = xs
drop (suc n) [] = []
drop (suc n) (_ ∷ xs) = drop n xs

take : Nat → List Nat → List Nat
take zero xs = []
take (suc n) [] = []
take (suc n) (x ∷ xs) = x ∷ take n xs

highContribution : ∀ d n xs →
  (suc d ^ n) * C.value d (drop n xs) ≤ C.value d xs
highContribution d zero xs rewrite *-identityˡ (C.value d xs) = ≤-refl
highContribution d (suc n) [] rewrite *-zeroʳ (suc d ^ n) = z≤n
highContribution d (suc n) (x ∷ xs) =
  ≤-trans
    (subst (_≤ suc d * C.value d xs)
      (sym (*-assoc (suc d) (suc d ^ n) (C.value d (drop n xs))))
      (*-monoʳ-≤ (suc d) (highContribution d n xs)))
    (m≤n+m (suc d * C.value d xs) x)

highZero : ∀ base high total → base * high ≤ total → total < base → high ≡ zero
highZero base zero total contribution bound = refl
highZero base (suc h) total contribution bound =
  ⊥-elim (<-irrefl refl
    (≤-<-trans (≤-trans
      (subst (_≤ base * suc h) (*-identityʳ base)
        (*-monoʳ-≤ base (s≤s z≤n))) contribution) bound))

zeroTailValue : ∀ d n xs → C.value d xs < suc d ^ n →
  C.value d (drop n xs) ≡ zero
zeroTailValue d n xs bound =
  highZero (suc d ^ n) (C.value d (drop n xs)) (C.value d xs)
    (highContribution d n xs) bound

data AllZero : List Nat → Set where
  empty : AllZero []
  cell : ∀ {xs} → AllZero xs → AllZero (zero ∷ xs)

zeroFromLe : ∀ n → n ≤ zero → n ≡ zero
zeroFromLe zero z≤n = refl
zeroFromLe (suc n) ()

zeroCells : ∀ d xs → C.value d xs ≡ zero → AllZero xs
zeroCells d [] eq = empty
zeroCells d (suc x ∷ xs) ()
zeroCells d (zero ∷ xs) eq =
  cell (zeroCells d xs (zeroFromLe (C.value d xs)
    (subst (C.value d xs ≤_) eq
      (subst (_≤ suc d * C.value d xs) (*-identityˡ (C.value d xs))
        (*-monoˡ-≤ (C.value d xs) (s≤s z≤n))))))

-- Preserve the low value after removing the proven all-zero tail.
truncateExact : ∀ d n xs → AllZero (drop n xs) →
  C.value d (take n xs) ≡ C.value d xs
truncateExact d zero xs zeroes = sym (zerosValue xs zeroes)
  where
  zerosValue : ∀ ys → AllZero ys → C.value d ys ≡ zero
  zerosValue [] empty = refl
  zerosValue (zero ∷ ys) (cell h) rewrite zerosValue ys h | *-zeroʳ (suc d) = refl
truncateExact d (suc n) [] zeroes = refl
truncateExact d (suc n) (x ∷ xs) zeroes =
  cong (λ v → x + suc d * v) (truncateExact d n xs zeroes)

-- The bound is independent of the normalization or the chosen backend.
-- This is the exact gate for dropping physical padding/extra carry.
fixedProduct : ∀ {d xs ys} (out : List Nat) → Digits d xs → Digits d ys →
  C.value d out ≡ C.value d xs * C.value d ys →
  AllZero (drop (length xs + length ys) out) ×
  (C.value d (take (length xs + length ys) out) ≡ C.value d xs * C.value d ys)
fixedProduct {d} {xs} {ys} out dx dy exact =
  zeros , trans (truncateExact d (length xs + length ys) out zeros) exact
  where
  bound : C.value d out < suc d ^ (length xs + length ys)
  bound = subst (_< suc d ^ (length xs + length ys)) (sym exact) (productWidth dx dy)
  zeros : AllZero (drop (length xs + length ys) out)
  zeros = zeroCells d (drop (length xs + length ys) out)
    (zeroTailValue d (length xs + length ys) out bound)
