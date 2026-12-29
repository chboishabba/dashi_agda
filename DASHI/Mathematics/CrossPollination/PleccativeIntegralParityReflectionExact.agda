module DASHI.Mathematics.CrossPollination.PleccativeIntegralParityReflectionExact where

-- JMD/DASHI. Natural-magnitude restriction of the selected Basrak
-- cancellation and cyclic product. Retain the existing phase labels.
-- The magnitude projection forgets labels only after proving both
-- operation laws. Source-written; no kernel acceptance claimed.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
import DASHI.Biology.EisensteinThreeSixSymmetryExact as Ph
import DASHI.Mathematics.CrossPollination.PleccativeAssociativeCollapseExact as C

not : Bool → Bool
not false = true
not true = false

xor and : Bool → Bool → Bool
xor false b = b
xor true b = not b
and false b = false
and true b = b

parity : Nat → Bool
parity zero = false
parity (suc n) = not (parity n)

xorFalse : ∀ a → xor a false ≡ a
xorFalse false = refl
xorFalse true = refl

xorNotLeft : ∀ a b → xor (not a) b ≡ not (xor a b)
xorNotLeft false b = refl
xorNotLeft true false = refl
xorNotLeft true true = refl

xorNotBoth : ∀ a b → xor (not a) (not b) ≡ xor a b
xorNotBoth false false = refl
xorNotBoth false true = refl
xorNotBoth true false = refl
xorNotBoth true true = refl

parityAdd : ∀ m n → parity (m + n) ≡ xor (parity m) (parity n)
parityAdd zero n = refl
parityAdd (suc m) n =
  C.trans (C.cong not (parityAdd m n)) (C.sym (xorNotLeft (parity m) (parity n)))

-- |m-n| implemented by simultaneous cancellation, not signed truncation.
gap : Nat → Nat → Nat
gap zero n = n
gap (suc m) zero = suc m
gap (suc m) (suc n) = gap m n

parityGap : ∀ m n → parity (gap m n) ≡ xor (parity m) (parity n)
parityGap zero n = refl
parityGap (suc m) zero = C.sym (xorFalse (parity (suc m)))
parityGap (suc m) (suc n) =
  C.trans (parityGap m n) (C.sym (xorNotBoth (parity m) (parity n)))

xorAnd : ∀ a b → xor b (and a b) ≡ and (not a) b
xorAnd false false = refl
xorAnd false true = refl
xorAnd true false = refl
xorAnd true true = refl

parityMul : ∀ m n → parity (m * n) ≡ and (parity m) (parity n)
parityMul zero n = refl
parityMul (suc m) n =
  C.trans (parityAdd n (m * n))
    (C.trans (C.cong (xor (parity n)) (parityMul m n))
      (xorAnd (parity m) (parity n)))

-- Natural restriction of the same-ray sum / distinct-ray absolute gap.
-- The product magnitude is independent of the cyclic output label.
addMagnitude : Ph.TernaryPhase → Ph.TernaryPhase → Nat → Nat → Nat
addMagnitude Ph.phaseOne Ph.phaseOne = _+_
addMagnitude Ph.phaseOmega Ph.phaseOmega = _+_
addMagnitude Ph.phaseOmegaSquared Ph.phaseOmegaSquared = _+_
addMagnitude Ph.phaseOne Ph.phaseOmega = gap
addMagnitude Ph.phaseOne Ph.phaseOmegaSquared = gap
addMagnitude Ph.phaseOmega Ph.phaseOne = gap
addMagnitude Ph.phaseOmega Ph.phaseOmegaSquared = gap
addMagnitude Ph.phaseOmegaSquared Ph.phaseOne = gap
addMagnitude Ph.phaseOmegaSquared Ph.phaseOmega = gap

sourceAddParity : ∀ p q m n →
  parity (addMagnitude p q m n) ≡ xor (parity m) (parity n)
sourceAddParity Ph.phaseOne Ph.phaseOne = parityAdd
sourceAddParity Ph.phaseOmega Ph.phaseOmega = parityAdd
sourceAddParity Ph.phaseOmegaSquared Ph.phaseOmegaSquared = parityAdd
sourceAddParity Ph.phaseOne Ph.phaseOmega = parityGap
sourceAddParity Ph.phaseOne Ph.phaseOmegaSquared = parityGap
sourceAddParity Ph.phaseOmega Ph.phaseOne = parityGap
sourceAddParity Ph.phaseOmega Ph.phaseOmegaSquared = parityGap
sourceAddParity Ph.phaseOmegaSquared Ph.phaseOne = parityGap
sourceAddParity Ph.phaseOmegaSquared Ph.phaseOmega = parityGap

sourceMulParity : ∀ m n → parity (m * n) ≡ and (parity m) (parity n)
sourceMulParity = parityMul

-- Any identity-preserving associative target respecting the source
-- addition satisfies these particular source equations. They suffice
-- to derive the unique factor, without assuming target commutativity.
module Reflection {A : Set}
  (z : A) (_⊕_ : A → A → A)
  (assoc : ∀ a b c → (a ⊕ b) ⊕ c ≡ a ⊕ (b ⊕ c))
  (leftId : ∀ a → z ⊕ a ≡ a)
  (rightId : ∀ a → a ⊕ z ≡ a)
  (f : Ph.TernaryPhase → Nat → A)
  (zeroLaw : ∀ p → f p zero ≡ z)
  (succLaw : ∀ p n → f p (suc n) ≡ f p n ⊕ f p 1)
  (ab : f Ph.phaseOne 1 ⊕ f Ph.phaseOmega 1 ≡ z)
  (bc : f Ph.phaseOmega 1 ⊕ f Ph.phaseOmegaSquared 1 ≡ z)
  (ac : f Ph.phaseOne 1 ⊕ f Ph.phaseOmegaSquared 1 ≡ z)
  (cb : f Ph.phaseOmegaSquared 1 ⊕ f Ph.phaseOmega 1 ≡ z)
  where

  module T = C.Target z _⊕_ assoc leftId rightId

  u : A
  u = f Ph.phaseOne 1

  unitDouble : u ⊕ u ≡ z
  unitDouble = T.threeCollapse u (f Ph.phaseOmega 1) (f Ph.phaseOmegaSquared 1) ab bc ac cb

  unitSame : ∀ p → f p 1 ≡ u
  unitSame Ph.phaseOne = refl
  unitSame Ph.phaseOmega =
    C.sym (T.oppositeSame u (f Ph.phaseOmegaSquared 1) (f Ph.phaseOmega 1) ac cb)
  unitSame Ph.phaseOmegaSquared =
    C.sym (T.oppositeSame u (f Ph.phaseOmega 1) (f Ph.phaseOmegaSquared 1) ab bc)

  factor : Bool → A
  factor false = z
  factor true = u

  factorSucc : ∀ b → factor b ⊕ u ≡ factor (not b)
  factorSucc false = leftId u
  factorSucc true = unitDouble

  factors : ∀ p n → f p n ≡ factor (parity n)
  factors p zero = zeroLaw p
  factors p (suc n) =
    C.trans (succLaw p n)
      (C.trans (C.cong (λ t → t ⊕ f p 1) (factors p n))
        (C.trans (C.cong (λ t → factor (parity n) ⊕ t) (unitSame p))
          (factorSucc (parity n))))

  factorAdd : ∀ a b → factor (xor a b) ≡ factor a ⊕ factor b
  factorAdd false b = C.sym (leftId (factor b))
  factorAdd true false = C.sym (rightId u)
  factorAdd true true = C.sym unitDouble

  unique : (g : Bool → A) →
    (∀ p n → f p n ≡ g (parity n)) → ∀ b → g b ≡ factor b
  unique g law false = C.trans (C.sym (law Ph.phaseOne zero)) (zeroLaw Ph.phaseOne)
  unique g law true = C.sym (law Ph.phaseOne 1)

  -- If the target has the two product rules of the source (zero
  -- annihilation and 1*1=1), the same unique factor preserves product.
  module Product (_⊗_ : A → A → A)
    (zeroLeft : ∀ a → z ⊗ a ≡ z)
    (zeroRight : ∀ a → a ⊗ z ≡ z)
    (unitSquare : u ⊗ u ≡ u)
    where

    factorMul : ∀ a b → factor (and a b) ≡ factor a ⊗ factor b
    factorMul false b = C.sym (zeroLeft (factor b))
    factorMul true false = C.sym (zeroRight u)
    factorMul true true = C.sym unitSquare
