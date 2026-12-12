module DASHI.Algebra.Quantum.ShorGeneralCyclotomicReductionExact where

-- Concrete arbitrary-order rational polynomial construction.
-- High-to-low coefficients; monic division with explicit refusal.
-- The Lean AdjoinRoot / monic-remainder owner supplies the mathematical
-- specification. This native arithmetic is source-written, NOT yet
-- a proved CyclicPhaseCoefficientAuthority or a cross-kernel cast.
open import DASHI.Core.Prelude
open import Data.List.Base using (length; replicate; _++_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; normalize)
import Data.Rational.Base as Rat
open import Data.Nat.Base using (nonZero)
import Data.Nat.DivMod as DM
import Data.Rational.Properties as RP
open import Relation.Nullary using (yes; no)

Poly : Set
Poly = List ℚ

bind : ∀ {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
bind nothing f = nothing
bind (just x) f = f x

trim : Poly → Poly
trim [] = []
trim (x ∷ xs) with RP._≟_ x 0ℚ
... | yes _ = trim xs
... | no _ = x ∷ xs

scale : ℚ → Poly → Poly
scale a [] = []
scale a (x ∷ xs) = Rat._*_ a x ∷ scale a xs

zipAdd : Poly → Poly → Poly
zipAdd [] ys = ys
zipAdd xs [] = xs
zipAdd (x ∷ xs) (y ∷ ys) = Rat._+_ x y ∷ zipAdd xs ys

add : Poly → Poly → Poly
add xs ys = trim (zipAdd
  (replicate (length ys ∸ length xs) 0ℚ ++ xs)
  (replicate (length xs ∸ length ys) 0ℚ ++ ys))

neg : Poly → Poly
neg = scale (Rat.- 1ℚ)

shift : Poly → Nat → Poly
shift xs k = xs ++ replicate k 0ℚ

mul : Poly → Poly → Poly
mul [] ys = []
mul (x ∷ xs) ys =
  add (shift (scale x ys) (length xs)) (mul xs ys)

-- Each successful step cancels the leading term. A finite fuel guard
-- refuses malformed inputs instead of silently returning a remainder.
record Division : Set where
  constructor division
  field quotient remainder : Poly

divideLoop : Nat → Poly → Poly → Poly → Maybe Division
divideLoop fuel p q [] = just (division q [])
divideLoop fuel p q r@(a ∷ as) with length r <? length p
... | yes _ = just (division q r)
... | no _ with fuel
...   | zero = nothing
...   | suc f =
  let k = length r ∸ length p
      term = shift (a ∷ []) k
      residual = add r (neg (shift (scale a p) k))
  in divideLoop f p (add q term) residual

divide : Poly → Poly → Maybe Division
divide p r with trim p
... | [] = nothing
... | a ∷ as with RP._≟_ a 1ℚ
...   | no _ = nothing
...   | yes _ = divideLoop (suc (length r)) (a ∷ as) [] (trim r)

exactQuotient : Poly → Poly → Maybe Poly
exactQuotient p r with divide p r
... | nothing = nothing
... | just (division q []) = just q
... | just (division q (_ ∷ _)) = nothing

remainder : Poly → Poly → Maybe Poly
remainder p r = bind (divide p r) (λ d → just (Division.remainder d))

-- All proper divisors are enumerated by the already constructed
-- predecessor table. No numerical root approximation or factorization
-- of a floating point polynomial enters the construction.
dividesFuel : Nat → Nat → Nat → Bool
dividesFuel fuel d zero = true
dividesFuel zero d (suc n) = false
dividesFuel (suc fuel) d (suc n) with d ≤? suc n
... | yes _ = dividesFuel fuel d (suc n ∸ d)
... | no _ = false

divides : Nat → Nat → Bool
divides zero n = false
divides (suc d) n = dividesFuel (suc n) (suc d) n

Table : Set
Table = List (Nat × Poly)

removeProperDivisors : Nat → Table → Poly → Maybe Poly
removeProperDivisors n [] p = just p
removeProperDivisors n ((d , phi) ∷ ds) p with divides d n
... | false = removeProperDivisors n ds p
... | true = bind (exactQuotient phi p) (removeProperDivisors n ds)

xnMinusOne : Nat → Poly
xnMinusOne zero = []
xnMinusOne (suc n) = 1ℚ ∷ (replicate n 0ℚ ++ (Rat.- 1ℚ ∷ []))

build : Nat → Maybe Table
build zero = just []
build (suc n) = bind (build n) λ previous →
  bind (removeProperDivisors (suc n) previous (xnMinusOne (suc n))) λ phi →
    just ((suc n , phi) ∷ previous)

cyclotomic : Nat → Maybe Poly
cyclotomic n with build n
... | just ((k , phi) ∷ _) = just phi
... | _ = nothing

-- Exact reduced arithmetic for a constructed modulus. Failure is
-- retained; proofs of totality/canonical equality/interpretation are
-- explicit next obligations, not encoded as unproved Boolean success.
module Arithmetic (p : Poly) where
  zeroP : Poly
  zeroP = []
  oneP : Poly
  oneP = 1ℚ ∷ []

  addP : Poly → Poly → Maybe Poly
  addP x y = remainder p (add x y)

  mulP : Poly → Poly → Maybe Poly
  mulP x y = remainder p (mul x y)

  power : Poly → Nat → Maybe Poly
  power x zero = remainder p oneP
  power x (suc n) = bind (power x n) (mulP x)

  root : Maybe Poly
  root = remainder p (1ℚ ∷ 0ℚ ∷ [])

  rootPower : Nat → Maybe Poly
  rootPower n = bind root (λ z → power z n)

  phase : Nat → Nat → Maybe Poly
  phase i j = rootPower (i * j)

-- Literal coefficient arithmetic can now be evaluated for any positive
-- order, including 3, 5, 6, 7, 9, 10 and mixed non-dyadic orders.
-- The field/monic reduction theorem is separately owned in the pinned
-- Lean source. Nothing here asserts that the Agda and Lean kernels
-- have identified those representations.


-- One effective enlarged coefficient carrier for the original positive
-- Nth root and its inverse-square-root normalization. Literal numerator
-- of the classical quadratic Gauss sum (1-X^N)*sum_{a<4N} X^(a*a).
-- The denominator is the positive integer 4N; no factoring oracle.
-- This baseline uses the existing monic producer, retaining refusal.
-- Faithful evaluation at the positive primitive 4Nth root and the
-- classical Gauss evaluation are separate proof obligations.
gaussPolynomial : Nat → Poly
gaussPolynomial zero = []
gaussPolynomial (suc a) =
  add (gaussPolynomial a) (shift (1ℚ ∷ []) (a * a))

normalizationNumerator : Nat → Maybe (Poly × Nat)
normalizationNumerator zero = nothing
normalizationNumerator (suc n) =
  let q = suc n
      m = 4 * q
      numerator = mul (add (1ℚ ∷ []) (neg (shift (1ℚ ∷ []) q))) (gaussPolynomial m)
  in bind (cyclotomic m) λ phi →
       bind (remainder phi numerator) λ r → just (r , m)


-- Half-period Gauss producer, with exponents reduced in the original
-- cyclic order BEFORE constructing the polynomial. N=suc n, modulus
-- fourOrder n = 4N. The positive order is explicit in the constructor.
fourIndex : Nat → Nat
fourIndex n = 3 + 4 * n

fourOrder : Nat → Nat
fourOrder n = suc (fourIndex n)

gaussFolded : Nat → Nat → Poly
gaussFolded zero count = []
gaussFolded (suc m) zero = []
gaussFolded (suc m) (suc a) =
  add (gaussFolded (suc m) a)
    (shift (1ℚ ∷ []) (DM._%_ (a * a) (suc m) {{nonZero}}))

normalizationFoldedInput : Nat → Poly
normalizationFoldedInput n =
  mul (add (1ℚ ∷ []) (neg (shift (1ℚ ∷ []) (suc n))))
      (gaussFolded (fourOrder n) (2 * suc n))

normalizationNumeratorFolded : Nat → Maybe (Poly × Nat)
normalizationNumeratorFolded zero = nothing
normalizationNumeratorFolded (suc n) =
  bind (cyclotomic (fourOrder n)) λ phi →
  bind (remainder phi (normalizationFoldedInput n)) λ r →
  just (r , 2 * suc n)
