{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanP408WilsonTransferInsertionExact where

------------------------------------------------------------------------
-- P.408 ORIGINAL-WILSON TRANSFER INSERTION CALCULUS
--
-- Source calibration:
--   K. G. Wilson, "Confinement of Quarks", Phys. Rev. D 10 (1974),
--   2445--2459, DOI: 10.1103/PhysRevD.10.2445.
--
-- DASHI contribution:
--   The derivative of a finite Wilson transfer power is the complete
--   noncommutative insertion sum.  This is the forward transfer calculus
--   needed by the same-witness P.408 producer; it is not a claim that the
--   original continuous Haar family has already supplied the uniform floor.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Relation.Binary.PropositionalEquality using (cong; trans)

record DifferentialSemiring : Set₁ where
  field
    Carrier : Set
    zero one : Carrier
    _+_ _*_ : Carrier → Carrier → Carrier
    derivation : Carrier → Carrier

    zeroRight : ∀ x → x + zero ≡ x
    derivativeOne : derivation one ≡ zero
    derivativeProduct : ∀ x y →
      derivation (x * y) ≡
        derivation x * y + x * derivation y

open DifferentialSemiring public

power :
  (A : DifferentialSemiring) →
  Carrier A → Nat → Carrier A
power A K zero = one A
power A K (suc n) = power A K n * K

insertionSum :
  (A : DifferentialSemiring) →
  Carrier A → Carrier A → Nat → Carrier A
insertionSum A K d zero = zero A
insertionSum A K d (suc n) =
  insertionSum A K d n * K + power A K n * d

------------------------------------------------------------------------
-- Exact finite product-rule expansion.
------------------------------------------------------------------------

derivativePower :
  (A : DifferentialSemiring) (K : Carrier A) (n : Nat) →
  derivation A (power A K n)
  ≡ insertionSum A K (derivation A K) n
derivativePower A K zero = derivativeOne A
derivativePower A K (suc n) =
  trans
    (derivativeProduct A (power A K n) K)
    (trans
      (cong
        (λ value → value * K + power A K n * derivation A K)
        (derivativePower A K n))
      refl)

-- The insertion sum is written in chronological order: every position of
-- the differentiated transfer factor occurs once, including both endpoints.
insertionSumExpanded :
  (A : DifferentialSemiring) (K d : Carrier A) (n : Nat) →
  insertionSum A K d (suc n)
  ≡ insertionSum A K d n * K + power A K n * d
insertionSumExpanded A K d n = refl

wilsonTransferDerivativeAtZero :
  (A : DifferentialSemiring) (K : Carrier A) (n : Nat) →
  derivation A (power A K n)
  ≡ insertionSum A K (derivation A K) n
wilsonTransferDerivativeAtZero = derivativePower

------------------------------------------------------------------------
-- The physical Wilson producer must instantiate `derivation A K` with the
-- endpoint derivative of K_t.  Once that source equality is supplied, the
-- theorem above is exactly the full endpoint/interior seam insertion route.
------------------------------------------------------------------------

record WilsonEndpointDerivative (A : DifferentialSemiring) : Set₁ where
  field
    transfer O half : Carrier A
    derivativeAtZero : derivation A transfer ≡
      half * O * transfer + half * transfer * O

open WilsonEndpointDerivative public

wilsonTransferDerivativeWithEndpoint :
  (A : DifferentialSemiring)
  (data : WilsonEndpointDerivative A)
  (n : Nat) →
  derivation A (power A (transfer data) n)
  ≡ insertionSum A (transfer data)
      (half data * O data * transfer data
        + half data * transfer data * O data) n
wilsonTransferDerivativeWithEndpoint A data n =
  trans
    (derivativePower A (transfer data) n)
    (cong
      (λ value → insertionSum A (transfer data) value n)
      (derivativeAtZero data))

wilsonTransferInsertionCalculusLevel : Set
wilsonTransferInsertionCalculusLevel =
  DifferentialSemiring

