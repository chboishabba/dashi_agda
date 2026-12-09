{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.YMClayPhysicalRGDriftToUniformInfluenceExact where

------------------------------------------------------------------------
-- R445 / R320 / R333 — a quantitative UV RG error-budget theorem.
--
-- Instead of assuming one q < 1 for every UV lattice, prove it from:
--   (i) an actual original physical-cube influence at one scale,
--  (ii) an additive bound on each ORIGINAL R445 RG refinement,
-- (iii) a uniformly summable error budget over all UV refinements.
--
-- The proof is elementary exact rational order algebra, and the
-- conclusion is a shared q0+B independent of refinement depth.
--
-- This source does NOT assert (i)-(iii) for Wilson SU(N); it explicitly
-- reduces the physical problem to the source-native RG comparisons.
-- NOT a Clay solution, not a matrix/Haar/OS theorem.
------------------------------------------------------------------------

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational.Base as ℚ using
  (ℚ; 0ℚ; 1ℚ; NonNegative; _+_; _-_; _*_; _≤_; _<_)
import Data.Rational.Properties as ℚP
import Data.Rational.Tactic.RingSolver as ℚRing
open import Relation.Binary.PropositionalEquality using (subst; sym; cong₂; trans)

-- Total RG drift through the first n original refinement steps.
finiteRGDrift : (Nat → ℚ) → Nat → ℚ
finiteRGDrift increment zero = 0ℚ
finiteRGDrift increment (suc n) =
  finiteRGDrift increment n + increment n

-- Reverse the source clock toward the UV. u,v are the fine and coarse
-- inverse couplings; w,z are their reciprocals (g^2, not g).
-- This lemma needs no rational square root and no upper bound on beta.
-- The source-specific lower bound b and normalization remain actual inputs.
reciprocalUVQuarticPaidByDrop :
  ∀ u v w z b →
  0ℚ ≤ w → 0ℚ ≤ z → 0ℚ ≤ b → w ≤ z →
  u * w ≡ 1ℚ → v * z ≡ 1ℚ →
  b ≤ u - v →
  b * (w * w) + w ≤ z
reciprocalUVQuarticPaidByDrop u v w z b wNN zNN bNN w≤z uw vz b≤step =
  let
    instance
      wNonnegative : NonNegative w
      wNonnegative = ℚ.nonNegative wNN
      zNonnegative : NonNegative z
      zNonnegative = ℚ.nonNegative zNN
      productNonnegative : NonNegative (w * z)
      productNonnegative = ℚP.nonNeg*nonNeg⇒nonNeg w z

    productNN : 0ℚ ≤ w * z
    productNN = ℚP.nonNegative⁻¹ (w * z)

    scaleNN : ∀ a {x y : ℚ} → 0ℚ ≤ a → x ≤ y → a * x ≤ a * y
    scaleNN a aNN x≤y =
      let instance aNonnegative : NonNegative a
                   aNonnegative = ℚ.nonNegative aNN
      in ℚP.*-monoˡ-≤-nonNeg a x≤y

    lower : b * (w * w) ≤ b * (w * z)
    lower = scaleNN b bNN
      (scaleNN w wNN w≤z)

    scaled : (w * z) * b ≤ (w * z) * (u - v)
    scaled = scaleNN (w * z) productNN b≤step

    toStep : b * (w * z) ≤ (w * z) * (u - v)
    toStep = subst (λ x → x ≤ (w * z) * (u - v))
      (ℚP.*-comm (w * z) b) scaled

    rearrange : (w * z) * (u - v) ≡ (u * w) * z - (v * z) * w
    rearrange = ℚRing.solve-∀ u v w z

    cancel : (u * w) * z - (v * z) * w ≡ z - w
    cancel = trans (cong₂ (λ x y → x * z - y * w) uw vz)
      (ℚRing.solve-∀ z w)

    paid : b * (w * w) ≤ z - w
    paid = subst (λ upper → b * (w * w) ≤ upper)
      (trans rearrange cancel)
      (ℚP.≤-trans lower toStep)
  in
  subst (λ upper → b * (w * w) + w ≤ upper)
    (ℚRing.solve-∀ z w)
    (ℚP.+-mono-≤ paid ℚP.≤-refl)

-- The same loss telescope used by physical influence can be paid directly
-- by a decreasing nonnegative source coordinate. No assumed summability.
finiteRGDriftPlusCoordinateBelowReference :
  (increment coordinate : Nat → ℚ) →
  (∀ n → increment n + coordinate (suc n) ≤ coordinate n) →
  ∀ n →
  finiteRGDrift increment n + coordinate n ≤ coordinate zero
finiteRGDriftPlusCoordinateBelowReference increment coordinate step zero =
  subst (λ lower → lower ≤ coordinate zero)
    (sym (ℚP.+-identityˡ (coordinate zero))) ℚP.≤-refl
finiteRGDriftPlusCoordinateBelowReference increment coordinate step (suc n) =
  let
    moved : finiteRGDrift increment n + (increment n + coordinate (suc n))
      ≤ finiteRGDrift increment n + coordinate n
    moved = ℚP.+-mono-≤ ℚP.≤-refl (step n)
    associated : (finiteRGDrift increment n + increment n) + coordinate (suc n)
      ≡ finiteRGDrift increment n + (increment n + coordinate (suc n))
    associated = ℚP.+-assoc
      (finiteRGDrift increment n) (increment n) (coordinate (suc n))
  in
  ℚP.≤-trans
    (subst (λ lower → lower ≤ finiteRGDrift increment n + coordinate n)
      (sym associated) moved)
    (finiteRGDriftPlusCoordinateBelowReference increment coordinate step n)

finiteRGDriftBelowDecreasingCoordinateBudget :
  (increment coordinate : Nat → ℚ) →
  (∀ n → 0ℚ ≤ coordinate n) →
  (∀ n → increment n + coordinate (suc n) ≤ coordinate n) →
  ∀ n → finiteRGDrift increment n ≤ coordinate zero
finiteRGDriftBelowDecreasingCoordinateBudget increment coordinate nn step n =
  ℚP.≤-trans
    (subst (λ lower → lower ≤ finiteRGDrift increment n + coordinate n)
      (ℚP.+-identityʳ (finiteRGDrift increment n))
      (ℚP.+-mono-≤ ℚP.≤-refl (nn n)))
    (finiteRGDriftPlusCoordinateBelowReference increment coordinate step n)

record SelectedPhysicalRGInfluenceBudget : Set₁ where
  field
    -- Physical cube and original Gibbs action fixed by the selected
    -- Wilson/R445 same-object source (not constructed here).
    actualPhysicalCubeSide : ℚ
    actualPhysicalCubeSidePositive : 0ℚ < actualPhysicalCubeSide

    -- This is the actual original weighted block-conditional
    -- Dobrushin coefficient at each selected UV refinement depth.
    selectedPhysicalInfluence : Nat → ℚ

    referenceInfluence : ℚ
    refinementInfluenceIncrease : Nat → ℚ

    referenceInfluenceUpper :
      selectedPhysicalInfluence zero ≤ referenceInfluence

    -- Critical ORIGINAL R445 donor obligation:
    -- compare the SAME selected physical-cube Gibbs conditional at
    -- two adjacent cutoffs, NOT independent finite Haar kernels.
    eachActualRGDriftUpper :
      ∀ n →
      selectedPhysicalInfluence (suc n) ≤
      selectedPhysicalInfluence n + refinementInfluenceIncrease n

    uniformTotalRGErrorBudget : ℚ

    -- This is an infinite collection of finite, cutoff-independent
    -- inequalities. Derive from an actual geometric/polymer tail
    -- estimate; no arbitrary n-dependent bound is sufficient.
    everyFiniteRGDriftBelowBudget :
      ∀ n →
      finiteRGDrift refinementInfluenceIncrease n
      ≤ uniformTotalRGErrorBudget

    -- Can be checked once at the PHYSICAL reference scale.
    referencePlusTotalBudgetStrict :
      referenceInfluence + uniformTotalRGErrorBudget < 1ℚ

open SelectedPhysicalRGInfluenceBudget public

-- Induction on actual RG refinement depth: no dependence on total
-- lattice cutoff volume is introduced by this compiler.
selectedRGInfluenceBelowFiniteDrift :
  (source : SelectedPhysicalRGInfluenceBudget) →
  ∀ n →
  selectedPhysicalInfluence source n
  ≤ referenceInfluence source
    + finiteRGDrift (refinementInfluenceIncrease source) n
selectedRGInfluenceBelowFiniteDrift source zero =
  subst
    (λ upper → selectedPhysicalInfluence source zero ≤ upper)
    (sym (ℚP.+-identityʳ (referenceInfluence source)))
    (referenceInfluenceUpper source)
selectedRGInfluenceBelowFiniteDrift source (suc n) =
  let
    ih = selectedRGInfluenceBelowFiniteDrift source n
    atStep =
      ℚP.≤-trans
        (eachActualRGDriftUpper source n)
        (ℚP.+-mono-≤ ih ℚP.≤-refl)
    reassociate =
      ℚP.+-assoc
        (referenceInfluence source)
        (finiteRGDrift (refinementInfluenceIncrease source) n)
        (refinementInfluenceIncrease source n)
  in
  subst
    (λ upper → selectedPhysicalInfluence source (suc n) ≤ upper)
    reassociate atStep

-- The same strict q = q0+B works at EVERY selected UV refinement depth.
selectedRGInfluenceUniformPhysicalUpper :
  (source : SelectedPhysicalRGInfluenceBudget) →
  ∀ n →
  selectedPhysicalInfluence source n
  ≤ referenceInfluence source + uniformTotalRGErrorBudget source
selectedRGInfluenceUniformPhysicalUpper source n =
  ℚP.≤-trans
    (selectedRGInfluenceBelowFiniteDrift source n)
    (ℚP.+-monoʳ-≤ (referenceInfluence source)
      (everyFiniteRGDriftBelowBudget source n))

-- The proof-bearing STRICT physical margin is passed unchanged;
-- clients cannot erase its dependence on the actual RG sum bound.
selectedRGInfluenceUniformStrictMargin :
  (source : SelectedPhysicalRGInfluenceBudget) →
  referenceInfluence source + uniformTotalRGErrorBudget source < 1ℚ
selectedRGInfluenceUniformStrictMargin source =
  referencePlusTotalBudgetStrict source
