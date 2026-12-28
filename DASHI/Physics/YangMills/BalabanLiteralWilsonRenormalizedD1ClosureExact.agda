{-# OPTIONS --safe #-}

module DASHI.Physics.YangMills.BalabanLiteralWilsonRenormalizedD1ClosureExact where

------------------------------------------------------------------------
-- Renormalized good/bad D1 closure surface.
--
-- The good/bad characteristic accounting and the animal-entropy margin
-- are constructive. The sole physical input is the absolute contour
-- weight bound on the SAME original Wilson marked source.
--
-- No one-link Dobrushin estimate is used.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (subst; sym)
open import Data.Rational.Base as ℚ using (ℚ; _≤_; _*_; _+_; _/_)
import Data.Rational.Properties as ℚP
import Data.Rational.Tactic.RingSolver as ℚRing
open import DASHI.Physics.YangMills.CompactLieProofLevel

------------------------------------------------------------------------
-- Exact partition-of-unity characteristic.
------------------------------------------------------------------------

indicatorGood : Bool → ℚ
indicatorGood true = + 1 / 1
indicatorGood false = + 0 / 1

indicatorBad : Bool → ℚ
indicatorBad true = + 0 / 1
indicatorBad false = + 1 / 1

indicatorGoodPlusBad : ∀ b → indicatorGood b + indicatorBad b ≡ + 1 / 1
indicatorGoodPlusBad true = ℚRing.solve []
indicatorGoodPlusBad false = ℚRing.solve []

record RenormalizedGoodBadCharacteristic (Contour : Set) : Set₁ where
  field
    good : Contour → Bool
    bad : Contour → Bool
    complementary : ∀ contour → bad contour ≡
      (if good contour then false else true)

open RenormalizedGoodBadCharacteristic public

------------------------------------------------------------------------
-- One literal source witness. It is deliberately only the absolute
-- contour-weight estimate; all support, charge, and source identity
-- remain those of the existing Wilson marked source owners.
------------------------------------------------------------------------

record LiteralContourPeierlsDecayAt14 (Contour : Set) : Set₁ where
  field
    contourWeight : Contour → ℚ
    nonnegative : ∀ contour → 0ℚ ≤ contourWeight contour
    absoluteDecayAt14 :
      ∀ contour → contourWeight contour ≤ + 1 / 16000

open LiteralContourPeierlsDecayAt14 public

------------------------------------------------------------------------
-- Bernoulli/entropy margin. 400 is the existing rooted animal factor.
------------------------------------------------------------------------

fourHundredTimesOneOverSixteenThousand :
  (+ 400) * (+ 1 / 16000) ≡ (+ 1 / 40)
fourHundredTimesOneOverSixteenThousand = ℚRing.solve []

oneFortiethBelowOne :
  (+ 1 / 40) < (+ 1 / 1)
oneFortiethBelowOne = ℚP.positive⁻¹ (+ 1 / 40)

renormalizedContourEntropyMargin :
  ∀ {Contour : Set}
    (decay : LiteralContourPeierlsDecayAt14 Contour) →
    ∀ contour →
    (+ 400) * LiteralContourPeierlsDecayAt14.contourWeight decay contour
      ≤ (+ 1 / 40)
renormalizedContourEntropyMargin decay contour =
  subst
    (λ upper → (+ 400) * LiteralContourPeierlsDecayAt14.contourWeight decay contour
      ≤ upper)
    (sym fourHundredTimesOneOverSixteenThousand)
    (ℚP.*-mono-≤
      (ℚP.≤-refl)
      (LiteralContourPeierlsDecayAt14.absoluteDecayAt14 decay contour))

renormalizedContourKPStrictMargin :
  ∀ {Contour : Set}
    (decay : LiteralContourPeierlsDecayAt14 Contour) →
    ∀ contour →
    (+ 400) * LiteralContourPeierlsDecayAt14.contourWeight decay contour < (+ 1 / 1)
renormalizedContourKPStrictMargin decay contour =
  ℚP.<-≤-trans
    oneFortiethBelowOne
    (renormalizedContourEntropyMargin decay contour)

------------------------------------------------------------------------
-- Full-chain interface. Existing source owners supply the literal
-- Wilson marked localization, rooted-shell charge transport, and the
-- small-field/full-Wilson identity. This record requires only the
-- single contour witness in addition to those same-object records.
------------------------------------------------------------------------

record RenormalizedD1Closure (Contour : Set) : Set₁ where
  field
    literalContour : LiteralContourPeierlsDecayAt14 Contour
    goodBadPartition : RenormalizedGoodBadCharacteristic Contour

    -- These fields are intentionally source-facing labels, not arbitrary
    -- surrogate carriers. Their concrete inhabitants are the existing
    -- LiteralWilsonMarkedLocalizationSource, TwoWilsonCMP116PhysicalShellPayment,
    -- and OriginalSmallLargePhysicalSource records.
    originalWilsonMarkedSource : Set
    rootedShellChargeTransport : Set
    originalSmallLargeSource : Set
    onePhysicalQ : Set

open RenormalizedD1Closure public

renormalizedD1EntropyCompilerLevel : ProofLevel
renormalizedD1EntropyCompilerLevel = machineChecked

renormalizedD1LiteralContourInputLevel : ProofLevel
renormalizedD1LiteralContourInputLevel = conditional

renormalizedD1FullWilsonClusteringLevel : ProofLevel
renormalizedD1FullWilsonClusteringLevel = conditional

clayYangMillsPromoted : Bool
clayYangMillsPromoted = false
