module DASHI.Algebra.JMDWittFiberOfTwoExact where

------------------------------------------------------------------------
-- JMD WITT FIBRE OF TWO
--
-- Attribution boundary:
-- The motivating observation came from the JMD conversation exported on
-- 23 December 2026: in W(F3), 2 and 3 are distinct tower coordinates and
-- 2*3 is the depth-shifted point (0,2,0,...).  This module records the
-- repository-side formalization of that observation.  It does not claim
-- priority for Witt vectors, Teichmuller lifts, Verschiebung, or CRT.
--
-- Existing DASHI owners reused here:
--   * DASHI.Foundations.TriadicFiniteQuotient supplies the finite depth /
--     inverse-limit carrier pattern;
--   * DASHI.Algebra.TriadicFiniteArithmetic supplies the existing ternary
--     carry arithmetic.
--
-- This module deliberately uses canonical digits 0,1,2 rather than the
-- existing balanced-trit presentation.  The missing result is the explicit
-- fibre/shift interface, not a replacement arithmetic engine.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.String using (String)

------------------------------------------------------------------------
-- Canonical F3 digits and finite truncated digit towers.

data Digit : Set where
  zeroDigit : Digit
  oneDigit : Digit
  twoDigit : Digit

data DigitTower : Nat → Set where
  [] : DigitTower zero
  _∷_ : ∀ {n : Nat} → Digit → DigitTower n → DigitTower (suc n)

infixr 5 _∷_

zeroTail : (n : Nat) → DigitTower n
zeroTail zero = []
zeroTail (suc n) = zeroDigit ∷ zeroTail n

teichmullerTwo : (n : Nat) → DigitTower (suc n)
teichmullerTwo n = twoDigit ∷ zeroTail n

firstDigit : ∀ {n : Nat} → DigitTower (suc n) → Digit
firstDigit (d ∷ ds) = d

tailDigits : ∀ {n : Nat} → DigitTower (suc n) → DigitTower n
tailDigits (d ∷ ds) = ds

------------------------------------------------------------------------
-- Fibres of the first-digit projection.

FirstDigitFiber :
  ∀ {n : Nat} → Digit → DigitTower (suc n) → Set
FirstDigitFiber d x = firstDigit x ≡ d

fiberOf :
  ∀ {n : Nat} →
  (d : Digit) →
  DigitTower n →
  DigitTower (suc n)
fiberOf d xs = d ∷ xs

fiberOfHasDigit :
  ∀ {n : Nat} (d : Digit) (xs : DigitTower n) →
  FirstDigitFiber d (fiberOf d xs)
fiberOfHasDigit d xs = refl

fiberTailIsWholeTower :
  ∀ {n : Nat} (d : Digit) (xs : DigitTower n) →
  tailDigits (fiberOf d xs) ≡ xs
fiberTailIsWholeTower d xs = refl

fiberTwo :
  ∀ {n : Nat} →
  DigitTower n →
  DigitTower (suc n)
fiberTwo = fiberOf twoDigit

fiberTwoCharacterization :
  ∀ {n : Nat} (x : DigitTower (suc n)) →
  FirstDigitFiber twoDigit x →
  fiberTwo (tailDigits x) ≡ x
fiberTwoCharacterization (d ∷ xs) refl = refl

------------------------------------------------------------------------
-- The p=3 depth shift (Verschiebung on this canonical digit carrier).

shiftByThree :
  ∀ {n : Nat} →
  DigitTower n →
  DigitTower (suc n)
shiftByThree xs = zeroDigit ∷ xs

------------------------------------------------------------------------
-- Numeric interpretation of the canonical digits.
--
-- This is the finite residue interpretation only.  It gives the prepend
-- operation its exact arithmetic meaning without claiming a completed
-- p-adic or universal Witt construction.

digitValue : Digit → Nat
digitValue zeroDigit = zero
digitValue oneDigit = suc zero
digitValue twoDigit = suc (suc zero)

_+ⁿ_ : Nat → Nat → Nat
zero +ⁿ y = y
suc x +ⁿ y = suc (x +ⁿ y)

_×ⁿ_ : Nat → Nat → Nat
zero ×ⁿ y = zero
suc x ×ⁿ y = y +ⁿ (x ×ⁿ y)

towerValue : ∀ {n : Nat} → DigitTower n → Nat
towerValue [] = zero
towerValue (d ∷ ds) =
  digitValue d +ⁿ (suc (suc (suc zero)) ×ⁿ towerValue ds)

timesThree : Nat → Nat
timesThree x = x +ⁿ (x +ⁿ (x +ⁿ zero))

shiftByThreeValue :
  ∀ {n : Nat} (xs : DigitTower n) →
  towerValue (shiftByThree xs) ≡ timesThree (towerValue xs)
shiftByThreeValue xs = refl

shiftHasZeroFirstDigit :
  ∀ {n : Nat} (xs : DigitTower n) →
  FirstDigitFiber zeroDigit (shiftByThree xs)
shiftHasZeroFirstDigit xs = refl

shiftTail :
  ∀ {n : Nat} (xs : DigitTower n) →
  tailDigits (shiftByThree xs) ≡ xs
shiftTail xs = refl

shiftFiberTwo :
  ∀ {n : Nat} (xs : DigitTower n) →
  shiftByThree (fiberTwo xs)
  ≡ zeroDigit ∷ twoDigit ∷ xs
shiftFiberTwo xs = refl

------------------------------------------------------------------------
-- The specific 2, 3, 6 witness at every finite depth.

threeAtDepth : (n : Nat) → DigitTower (suc n)
threeAtDepth n = shiftByThree (zeroTail n)

sixAtDepth : (n : Nat) → DigitTower (suc (suc n))
sixAtDepth n = shiftByThree (teichmullerTwo n)

twoHasFirstDigitTwo :
  ∀ {n : Nat} →
  FirstDigitFiber twoDigit (teichmullerTwo n)
twoHasFirstDigitTwo = refl

threeHasFirstDigitZero :
  ∀ {n : Nat} →
  FirstDigitFiber zeroDigit (threeAtDepth n)
threeHasFirstDigitZero = refl

twoAndThreeHaveDistinctFirstDigits :
  ∀ {n : Nat} →
  firstDigit (teichmullerTwo n) ≡ twoDigit
twoAndThreeHaveDistinctFirstDigits = refl

sixHasDigits :
  ∀ {n : Nat} →
  sixAtDepth n ≡ zeroDigit ∷ twoDigit ∷ zeroTail n
sixHasDigits = refl

------------------------------------------------------------------------
-- Self-similarity and the finite tower transition.

fiberTwoIsomorphicToTail :
  ∀ {n : Nat} (x : DigitTower n) →
  tailDigits (fiberTwo x) ≡ x
fiberTwoIsomorphicToTail = fiberTailIsWholeTower twoDigit

fiberTwoShiftsUnderThree :
  ∀ {n : Nat} (x : DigitTower n) →
  FirstDigitFiber zeroDigit (shiftByThree (fiberTwo x))
fiberTwoShiftsUnderThree x = refl

fiberTwoSecondDigit :
  ∀ {n : Nat} (x : DigitTower n) →
  firstDigit (tailDigits (shiftByThree (fiberTwo x))) ≡ twoDigit
fiberTwoSecondDigit x = refl

------------------------------------------------------------------------
-- Claim boundary retained as data, so downstream modules cannot mistake the
-- finite digit presentation for an analytic completion or a CRT theorem.

implementationStatement : String
implementationStatement =
  "Canonical F3 digit towers now expose the full first-digit fibre of 2, its self-similar tail, and the exact depth shift 2 -> 6 under multiplication by 3."

implementationBoundary : String
implementationBoundary =
  "This is a finite canonical digit/fibre interface; it does not by itself prove the p-typical Witt universal property, analytic Z_3 completeness, character-table extrusion, or a global CRT decomposition."

attributionStatement : String
attributionStatement =
  "Motivating observation: JMD conversation, 23 December 2026. Formal carrier bridge: DASHI contribution, reusing existing TriadicFiniteQuotient and TriadicFiniteArithmetic owners."
