module DASHI.Physics.YangMills.YMClayW1SuccessiveEffectiveBlockingCoreExact where

------------------------------------------------------------------------
-- SOURCE CALIBRATION / DASHI EXTENSION
--
-- Tadeusz Balaban, "Averaging Operations for Lattice Gauge Theories",
-- Communications in Mathematical Physics 98 (1985), 17--51,
-- DOI: 10.1007/BF01211042.  Tadeusz Balaban, "Renormalization Group
-- Approach to Lattice Gauge Field Theories. I", Communications in
-- Mathematical Physics 109 (1987), 249--301, DOI: 10.1007/BF01215223.
-- The finite Haar setting is source calibration.  The nested blocking index,
-- arity transport, effective-density recursion and pair associativity witness
-- below are DASHI reconstructions/extensions.  This module proves no literal
-- CMP98 Q and makes no Clay promotion claim.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; suc; _+_; _*_)
open import Data.Vec.Base using (Vec)
open import Relation.Binary.PropositionalEquality using (cong; trans)

open import DASHI.Foundations.RealAnalysisAxioms using (ℝ)

import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicBondPathBianchiExact as Bond
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Product
import DASHI.Physics.YangMills.YMClaySUNProductHaarGaugeFromOneLinkExact as Bilateral
import DASHI.Physics.YangMills.YMClaySUNWeightedDisjointPairFibreReparamExact as Fibre
import DASHI.Physics.YangMills.YMClayNativePositiveBondEnumerationVectorExact as Codec
import DASHI.Physics.YangMills.YMClayOriginalWilsonF19ConcreteWeightExact as Original

blockingIndex : Nat → Nat
blockingIndex m = m + suc m

coarseSide : Nat → Nat
coarseSide m = suc m

fineSide : Nat → Nat
fineSide m = suc (m + suc m)

record BlockingArities : Set₁ where
  field
    pairCount : Nat → Nat
    spectatorCount : Nat → Nat
    fineCount : Nat → Nat
    pairCountAtBlockingIndex :
      ∀ m → pairCount (blockingIndex m) ≡ fineCount m
    spectatorCountAtBlockingIndex :
      ∀ m → spectatorCount (blockingIndex m) ≡ 14 * fineCount m
    fineCountAtBlockingIndex :
      ∀ m → fineCount (blockingIndex m) ≡ 16 * fineCount m
    codecLength :
      ∀ m →
      Original.twice (pairCount m) + spectatorCount m ≡ fineCount m

open BlockingArities public

coarseSideAtBlockingIndex :
  ∀ m → coarseSide (blockingIndex m) ≡ fineSide m
coarseSideAtBlockingIndex m = refl

fourLinkComposition :
  ∀ {Value : Set} (group : Bond.ExactLinkGroup Value)
    (u₁ u₂ u₃ u₄ : Value) →
  Bond.multiply group (Bond.multiply group u₁ u₂)
    (Bond.multiply group u₃ u₄)
    ≡ Bond.multiply group u₁
        (Bond.multiply group u₂ (Bond.multiply group u₃ u₄))
fourLinkComposition group u₁ u₂ u₃ u₄ =
  Bond.multiplyAssociative group u₁ u₂ (Bond.multiply group u₃ u₄)

module _ {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (oneLink : Product.OneLinkProductHaar (SUN.SUNMatrixElement theory))
    (bilateral : Bilateral.OneLinkSUNBilateralHaar theory oneLink)
    (A : BlockingArities)
    (joinFineBonds :
      (m : Nat) →
      Vec (Fibre.Pair theory oneLink bilateral) (pairCount A m) →
      Vec (SUN.SUNMatrixElement theory) (spectatorCount A m) →
      Vec (SUN.SUNMatrixElement theory) (pairCount A (blockingIndex m)))
    where

  Link : Set
  Link = SUN.SUNMatrixElement theory

  Pair : Set
  Pair = Fibre.Pair theory oneLink bilateral

  Test : Nat → Set
  Test m = Vec Pair (pairCount A m) → Vec Link (spectatorCount A m) → ℝ

  effectiveDensity :
    (m : Nat) → Test m → Vec Link (pairCount A m) → ℝ
  effectiveDensity m weight =
    Fibre.originalAllPairsEffectiveDensity theory oneLink bilateral
      (λ pairs →
        Product.productIntegral oneLink
          (λ spectators → weight pairs spectators))

  liftEffective :
    (m : Nat) →
    (Vec Link (pairCount A (blockingIndex m)) → ℝ) →
    Test m
  liftEffective m density pairs spectators =
    density (joinFineBonds m pairs spectators)

  record SuccessiveEffectiveTower (q : Nat) : Set₁ where
    field
      topWeight : Test (blockingIndex (blockingIndex q))
      middleWeight : Test (blockingIndex q)
      bottomWeight : Test q
      middleIsEffective :
        middleWeight ≡
          liftEffective (blockingIndex q)
            (effectiveDensity (blockingIndex (blockingIndex q)) topWeight)
      bottomIsEffective :
        bottomWeight ≡
          liftEffective q
            (effectiveDensity (blockingIndex q) middleWeight)

  open SuccessiveEffectiveTower public
