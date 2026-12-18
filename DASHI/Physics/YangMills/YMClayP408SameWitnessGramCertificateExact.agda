{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.YMClayP408SameWitnessGramCertificateExact where

------------------------------------------------------------------------
-- P.408 SAME-WITNESS GRAM CERTIFICATE
--
-- Sources: Wilson, DOI 10.1103/PhysRevD.10.2445; Luescher,
-- DOI 10.1007/BF01614090. The certificate is a DASHI reconstruction and
-- extension, not a claim that either source proves the physical estimate.
------------------------------------------------------------------------

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; _≤_; _+_; _-_; _*)

record SameWitnessGramCertificate : Set₁ where
  field
    markedNormalizationAt : Nat → ℚ
    MAt epsilonAt : Nat → ℚ
    literalNormalizationAt : ∀ cutoff →
      markedNormalizationAt cutoff ≡ MAt cutoff + epsilonAt cutoff

    movingResidualAt normalizationResidualAt : Nat → ℚ
    collectiveResidualAt orderedLimitResidualAt : Nat → ℚ
    residualAt : Nat → ℚ
    residualIdentity : ∀ cutoff →
      residualAt cutoff ≡
        movingResidualAt cutoff + normalizationResidualAt cutoff
        + collectiveResidualAt cutoff + orderedLimitResidualAt cutoff

    grossMargin : ℚ
    residualRate : ℚ
    grossMarginPositive : 0ℚ < grossMargin
    residualRateBelowGross : residualRate < grossMargin
    residualBudgetAt : ∀ cutoff →
      residualAt cutoff ≤ residualRate * markedNormalizationAt cutoff

    -- The actual same-object Moore--Penrose value mᵀ C†m, after the concrete
    -- route identifies it. No alternate normalization is accepted here.
    gramCostAt : Nat → ℚ
    gramVisibilityAt : ∀ cutoff →
      grossMargin * markedNormalizationAt cutoff - residualAt cutoff
      ≤ gramCostAt cutoff

open SameWitnessGramCertificate public

literalReserveAt : SameWitnessGramCertificate → Nat → ℚ
literalReserveAt data cutoff =
  grossMargin data * markedNormalizationAt data cutoff - residualAt data cutoff

sameWitnessReserveIsGramCostBound :
  (data : SameWitnessGramCertificate) → ∀ cutoff →
  literalReserveAt data cutoff ≤ gramCostAt data cutoff
sameWitnessReserveIsGramCostBound data = gramVisibilityAt data

-- Both forward and backward edges consume this one indexed middle object.
sameWitnessBidiMiddle :
  (data : SameWitnessGramCertificate) → ∀ cutoff →
  grossMargin data * markedNormalizationAt data cutoff - residualAt data cutoff
  ≤ gramCostAt data cutoff
sameWitnessBidiMiddle = sameWitnessReserveIsGramCostBound

sameWitnessGramCertificateLevel : Set₁
sameWitnessGramCertificateLevel = SameWitnessGramCertificate
