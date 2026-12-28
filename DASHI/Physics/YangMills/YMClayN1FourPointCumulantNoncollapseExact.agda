{-# OPTIONS --safe #-}

module DASHI.Physics.YangMills.YMClayN1FourPointCumulantNoncollapseExact where

------------------------------------------------------------------------
-- N1 finite algebraic boundary.
--
-- A nonzero connected four-point cumulant excludes a Gaussian/Wick
-- continuum law.  This module proves that implication on the same
-- scalar carrier.  It does not manufacture the uniform continuum lower
-- bound; that remains the physical N1 input.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Relation.Binary.PropositionalEquality using (sym; trans)
open import Relation.Nullary using (¬_)
open import Data.Empty using (⊥)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; _+_; _-_; _*_; _≤_; _<_)
open import DASHI.Physics.YangMills.CompactLieProofLevel using
  (ProofLevel; machineChecked; conditional)

record CenteredGaugeInvariantObservable : Set₁ where
  field
    observable : Set
    centeredExpectation : observable → ℚ
    centered : ∀ o → centeredExpectation o ≡ 0ℚ

open CenteredGaugeInvariantObservable public

record FourPointUrsellData
    (observable : Set) : Set₁ where
  field
    expectation2 : observable → observable → ℚ
    expectation4 :
      observable → observable → observable → observable → ℚ

    connectedFourPoint :
      observable → observable → observable → observable → ℚ

    connectedDefinition :
      ∀ a b c d →
      connectedFourPoint a b c d ≡
        expectation4 a b c d
        -ℚ
        ((expectation2 a b *ℚ expectation2 c d)
        +ℚ
        ((expectation2 a c *ℚ expectation2 b d)
        +ℚ
        (expectation2 a d *ℚ expectation2 b c)))

open FourPointUrsellData public

record RenormalizedTwoPointNormalization
    {observable : Set}
    (data : FourPointUrsellData observable) : Set₁ where
  field
    left : observable
    right : observable
    normalized :
      expectation2 data left right ≡ 1ℚ

record NonGaussianFourPointWitness
    {observable : Set}
    (data : FourPointUrsellData observable) : Set₁ where
  field
    a : observable
    b : observable
    c : observable
    d : observable

    kappa : ℚ
    kappaNonzero : ¬ (kappa ≡ 0ℚ)
    cumulantIsKappa :
      connectedFourPoint data a b c d ≡ kappa

open NonGaussianFourPointWitness public

record GaussianWickFourPointLaw
    {observable : Set}
    (data : FourPointUrsellData observable) : Set₁ where
  field
    wickZero :
      ∀ a b c d →
      connectedFourPoint data a b c d ≡ 0ℚ

open GaussianWickFourPointLaw public

nonzeroCumulantExcludesGaussian :
  ∀ {observable : Set}
    {data : FourPointUrsellData observable}
    (witness : NonGaussianFourPointWitness data) →
    GaussianWickFourPointLaw data →
    ⊥
nonzeroCumulantExcludesGaussian witness gaussian =
  witness .kappaNonzero
    (trans
      (sym (witness .cumulantIsKappa))
      (gaussian .wickZero
        (witness .a) (witness .b) (witness .c) (witness .d)))

record UniformRenormalizedFourPointBoundary
    {observable : Set}
    (data : FourPointUrsellData observable) : Set₁ where
  field
    twoPointNormalization :
      RenormalizedTwoPointNormalization data

    witnessAtCutoff :
      Nat → NonGaussianFourPointWitness data

    uniformWitness :
      ∀ cutoff →
      connectedFourPoint data
        (NonGaussianFourPointWitness.a (witnessAtCutoff cutoff))
        (NonGaussianFourPointWitness.b (witnessAtCutoff cutoff))
        (NonGaussianFourPointWitness.c (witnessAtCutoff cutoff))
        (NonGaussianFourPointWitness.d (witnessAtCutoff cutoff))
      ≡
      NonGaussianFourPointWitness.kappa
        (witnessAtCutoff cutoff)

open UniformRenormalizedFourPointBoundary public

n1FourPointAlgebraLevel : ProofLevel
n1FourPointAlgebraLevel = machineChecked

n1UniformContinuumNoncollapseLevel : ProofLevel
n1UniformContinuumNoncollapseLevel = conditional

n1ClayPromotion : Bool
n1ClayPromotion = false
