module DASHI.Crypto.WorldProveKitResidualZeroCheckExact where

-- Source: Setty's Spartan (2020); Arnon/Chiesa/Fenzi/Yogev WHIR (2025);
-- World Foundation ProveKit split-witness R1CS and blinded sumcheck (2026).
-- This is the exact finite selector/fold algebra, not a cryptographic
-- soundness theorem. No field, code proximity or transcript security assumed.
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.List using (List; []; _∷_)
import DASHI.ComputerScience.BinaryBalancedTernarySubcarrierExact as B
import DASHI.Foundations.SSPTritCarrier as SSP
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)

-- A ring supplies these four endpoint laws. Only these laws are used
-- in the Boolean selector proof, which is valid for every depth.
module Selector (F : Set) (zeroF oneF : F)
  (add mul : F → F → F)
  (oneMinus : F → F)
  (leftZeroAdd : ∀ x → add zeroF x ≡ x)
  (rightZeroAdd : ∀ x → add x zeroF ≡ x)
  (leftZeroMul : ∀ x → mul zeroF x ≡ zeroF)
  (leftOneMul : ∀ x → mul oneF x ≡ x)
  (complementZero : oneMinus zeroF ≡ oneF)
  (complementOne : oneMinus oneF ≡ zeroF) where

  data Cube : Nat → Set where
    leaf : F → Cube zero
    branch : ∀ {n} → Cube n → Cube n → Cube (suc n)

  data Address : Nat → Set where
    end : Address zero
    low high : ∀ {n} → Address n → Address (suc n)

  data Point : Nat → Set where
    nil : Point zero
    coord : ∀ {n} → F → Point n → Point (suc n)

  embed : ∀ {n} → Address n → Point n
  embed end = nil
  embed (low p) = coord zeroF (embed p)
  embed (high p) = coord oneF (embed p)

  at : ∀ {n} → Cube n → Address n → F
  at (leaf v) end = v
  at (branch l r) (low p) = at l p
  at (branch l r) (high p) = at r p

  mle : ∀ {n} → Cube n → Point n → F
  mle (leaf v) nil = v
  mle (branch l r) (coord x p) =
    add (mul (oneMinus x) (mle l p)) (mul x (mle r p))

  atZero : ∀ l r → add (mul (oneMinus zeroF) l) (mul zeroF r) ≡ l
  atZero l r rewrite complementZero | leftOneMul l | leftZeroMul r
    | rightZeroAdd l = refl

  atOne : ∀ l r → add (mul (oneMinus oneF) l) (mul oneF r) ≡ r
  atOne l r rewrite complementOne | leftZeroMul l | leftOneMul r
    | leftZeroAdd r = refl

  selectorExact : ∀ {n} (t : Cube n) (p : Address n) → mle t (embed p) ≡ at t p
  selectorExact (leaf v) end = refl
  selectorExact (branch l r) (low p) =
    trans (atZero (mle l (embed p)) (mle r (embed p))) (selectorExact l p)
  selectorExact (branch l r) (high p) =
    trans (atOne (mle l (embed p)) (mle r (embed p))) (selectorExact r p)

  allRowsZero : ∀ {n} → Cube n → Set
  allRowsZero t = ∀ p → at t p ≡ zeroF

  allBooleanChecksZero : ∀ {n} → Cube n → Set
  allBooleanChecksZero t = ∀ p → mle t (embed p) ≡ zeroF

  zeroCheckForward : ∀ {n} (t : Cube n) → allRowsZero t → allBooleanChecksZero t
  zeroCheckForward t h p = trans (selectorExact t p) (h p)

  zeroCheckBackward : ∀ {n} (t : Cube n) → allBooleanChecksZero t → allRowsZero t
  zeroCheckBackward t h p = trans (sym (selectorExact t p)) (h p)

  -- For R1CS, instantiate leaves with (Aw)_i*(Bw)_i-(Cw)_i,
  -- zero-pad to a power of two, bind w to commitments and public input.
  -- A single random challenge is NOT the universal Boolean selector test.
  -- The degree/error theorem and WHIR commitment opening are separate.

  -- Address transport uses the existing DASHI binary embedding (not a
  -- redefinition of ternary digits or a replacement of the field).
  addressBits : ∀ {n} → Address n → List Bool
  addressBits end = []
  addressBits (low p) = false ∷ addressBits p
  addressBits (high p) = true ∷ addressBits p

  signedAddress : ∀ {n} → Address n → List SSP.SSPTrit
  signedAddress p = B.embedBits (addressBits p)

  signedAddressRoundTrip : ∀ {n} (p : Address n) →
    B.decodeEmbeddedBits (signedAddress p) ≡ addressBits p
  signedAddressRoundTrip p = B.binaryTernaryStreamRoundTrip (addressBits p)

  addressBitsInjective : ∀ {n} {p q : Address n} →
    addressBits p ≡ addressBits q → p ≡ q
  addressBitsInjective {p = end} {q = end} eq = refl
  addressBitsInjective {p = low p} {q = low q} eq =
    cong low (addressBitsInjective (tailEq eq))
    where
    tailEq : ∀ {xs ys : List Bool} → (false ∷ xs) ≡ (false ∷ ys) → xs ≡ ys
    tailEq refl = refl
  addressBitsInjective {p = low p} {q = high q} ()
  addressBitsInjective {p = high p} {q = low q} ()
  addressBitsInjective {p = high p} {q = high q} eq =
    cong high (addressBitsInjective (tailEq eq))
    where
    tailEq : ∀ {xs ys : List Bool} → (true ∷ xs) ≡ (true ∷ ys) → xs ≡ ys
    tailEq refl = refl

  signedAddressInjective : ∀ {n} {p q : Address n} →
    signedAddress p ≡ signedAddress q → p ≡ q
  signedAddressInjective {p = p} {q = q} eq =
    addressBitsInjective
      (trans (sym (signedAddressRoundTrip p))
        (trans (cong B.decodeEmbeddedBits eq) (signedAddressRoundTrip q)))

  -- Componentwise residual and product-of-extensions agree at the
  -- Boolean addresses only. Subtraction is an explicit field operation.
  module Residual (sub : F → F → F) where
    residual : ∀ {n} → Cube n → Cube n → Cube n → Cube n
    residual (leaf a) (leaf b) (leaf c) = leaf (sub (mul a b) c)
    residual (branch a a′) (branch b b′) (branch c c′) =
      branch (residual a b c) (residual a′ b′ c′)

    residualAt : ∀ {n} (a b c : Cube n) (p : Address n) →
      at (residual a b c) p ≡ sub (mul (at a p) (at b p)) (at c p)
    residualAt (leaf a) (leaf b) (leaf c) end = refl
    residualAt (branch a a′) (branch b b′) (branch c c′) (low p) =
      residualAt a b c p
    residualAt (branch a a′) (branch b b′) (branch c c′) (high p) =
      residualAt a′ b′ c′ p

    productExtensionAtBoolean : ∀ {n} (a b c : Cube n) (p : Address n) →
      mle (residual a b c) (embed p) ≡
        sub (mul (mle a (embed p)) (mle b (embed p))) (mle c (embed p))
    productExtensionAtBoolean a b c p =
      trans (selectorExact (residual a b c) p)
        (trans (residualAt a b c p)
          (sym (cong₂ sub
            (cong₂ mul (selectorExact a p) (selectorExact b p))
            (selectorExact c p))))

  -- Honest sumcheck round recurrence on a field-point function.
  -- No degree or probabilistic conclusion is inferred from this equality.
  sumBoolean : ∀ {n} → (Point n → F) → F
  sumBoolean {zero} f = f nil
  sumBoolean {suc n} f =
    add (sumBoolean (λ p → f (coord zeroF p)))
        (sumBoolean (λ p → f (coord oneF p)))

  roundPolynomial : ∀ {n} → (Point (suc n) → F) → F → F
  roundPolynomial f t = sumBoolean (λ p → f (coord t p))

  roundConsistency : ∀ {n} (f : Point (suc n) → F) →
    sumBoolean f ≡ add (roundPolynomial f zeroF) (roundPolynomial f oneF)
  roundConsistency f = refl
