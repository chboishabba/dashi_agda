module DASHI.Crypto.WorldProveKitResidualZeroCheckExact where

-- Source: Setty's Spartan (2020); Arnon/Chiesa/Fenzi/Yogev WHIR (2025);
-- World Foundation ProveKit split-witness R1CS and blinded sumcheck (2026).
-- This is the exact finite selector/fold algebra, not a cryptographic
-- soundness theorem. No field, code proximity or transcript security assumed.
open import Agda.Builtin.Bool using (Bool; false; true)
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
