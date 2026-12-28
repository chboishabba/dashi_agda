{-# OPTIONS --safe #-}

module DASHI.Physics.YangMills.BalabanSu3BlockActionIdentityExact where

------------------------------------------------------------------------
-- Phase 2A local refactor.
--
-- This owner deliberately replaces the impossible global FP/minimizer chart
-- with:
--   (i) a local exponential chart with an explicit radius, and
--   (ii) a Wilson expansion around the rooted spanning-tree background with
--        Gaussian completion of the tadpole.
--
-- The records are source-facing contracts; no global Gribov claim is made.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.Nat using (Nat)
open import Relation.Nullary using (¬_)
open import DASHI.Foundations.RealAnalysisAxioms using (ℝ; 0ℝ; _≤ℝ_; _<ℝ_)
open import DASHI.Physics.YangMills.CompactLieProofLevel using
  (ProofLevel; conditional)

record LocalExponentialFPChart (Link Vector : Set) : Set₁ where
  field
    chartRadius : ℝ
    chartRadiusPositive : 0ℝ <ℝ chartRadius

    chartDomain : Vector → Set
    chartCoordinate : Vector → Link
    chartInverse : Link → Vector

    chartInside :
      ∀ vector → chartDomain vector →
      chartRadiusPositive

    chartInverseLaw :
      ∀ vector →
      chartDomain vector →
      chartInverse (chartCoordinate vector) ≡ vector

    chartCoordinateLaw :
      ∀ link →
      chartCoordinate (chartInverse link) ≡ link

    largeFieldComplement : Link → Set
    largeFieldComplementSeparated :
      ∀ link →
      largeFieldComplement link →
      ¬ (chartDomain (chartInverse link))

open LocalExponentialFPChart public

record TreeBackgroundTadpoleShift (Vector : Set) : Set₁ where
  field
    background : Vector
    fluctuation : Vector → Vector
    hessian : Vector → ℝ
    tadpole : Vector → ℝ
    shift : Vector → Vector

    coercive :
      ∀ vector →
      0ℝ <ℝ hessian vector

    shiftedInsideChart :
      ∀ vector →
      shift vector ≡ fluctuation vector

    completedSquare :
      ∀ vector →
      tadpole vector ≡ hessian (shift vector)

open TreeBackgroundTadpoleShift public

record BalabanSu3LocalBlockActionIdentity
    (Link Vector : Set) : Set₁ where
  field
    localChart : LocalExponentialFPChart Link Vector
    treeTadpole : TreeBackgroundTadpoleShift Vector

    treeBackgroundUsed :
      Bool
    treeBackgroundUsedIsTrue :
      treeBackgroundUsed ≡ true

    globalFPChartClaimed :
      Bool
    globalFPChartClaimedIsFalse :
      globalFPChartClaimed ≡ false

    minimizerEqualityRequired :
      Bool
    minimizerEqualityRequiredIsFalse :
      minimizerEqualityRequired ≡ false

open BalabanSu3LocalBlockActionIdentity public

localChartAndTadpoleRefactorLevel : ProofLevel
localChartAndTadpoleRefactorLevel = conditional

clayYangMillsPromoted : Bool
clayYangMillsPromoted = false
