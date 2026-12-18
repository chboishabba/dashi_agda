module DASHI.Physics.YangMills.YMClayW1VariableScaleSourceFamilyExact where

------------------------------------------------------------------------
-- PRIMARY SOURCES
--
-- Tadeusz Bałaban, "Averaging Operations for Lattice Gauge Theories",
-- Communications in Mathematical Physics 98 (1985), 17--51,
-- DOI: 10.1007/BF01211042.  The finite Haar/Fubini reindexing below is the
-- DASHI reconstruction of the finite integration layer used by the source
-- averaging construction; it is not a claim that literal CMP98 Q is proved.
--
-- Tadeusz Bałaban, "Renormalization Group Approach to Lattice Gauge Field
-- Theories. I", Communications in Mathematical Physics 109 (1987),
-- 249--301, DOI: 10.1007/BF01215223.
--
-- DASHI CONTRIBUTION
--
-- Construct the four marked-moment columns of the accepted W1 interface at
-- arbitrary pair/spectator arities from one original-product-Haar fine
-- weight.  The construction consumes the existing all-pair arbitrary-weight
-- reparametrization and interleaved-to-coarse-fibre theorems.  It supplies a
-- real producer for the W1 receiver, not a parameter recording its desired
-- conclusion.  The physical Wilson weight, admissible blocking codec, and
-- CMP98/CMP119/CMP122 source identifications remain separate obligations.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.Nat using (Nat)
open import Data.Vec.Base using (Vec)
open import Relation.Binary.PropositionalEquality using (trans)

open import DASHI.Foundations.RealAnalysisAxioms using (ℝ; _*ℝ_)

import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Product
import DASHI.Physics.YangMills.YMClaySUNProductHaarGaugeFromOneLinkExact as Bilateral
import DASHI.Physics.YangMills.YMClaySUNWeightedDisjointPairFibreReparamExact as Fibre
import DASHI.Physics.YangMills.YMClayW1F19IntegratedCovarianceMomentWeldExact as Weld
import DASHI.Physics.YangMills.YMClayW1SourceFamilyNormalizedCovarianceWeldExact as Fam

module _ {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (source : Product.OneLinkProductHaar (SUN.SUNMatrixElement theory))
    (bilateral : Bilateral.OneLinkSUNBilateralHaar theory source)
    where

  Link : Set
  Link = SUN.SUNMatrixElement theory

  Pair : Set
  Pair = Fibre.Pair theory source bilateral

  module Variable (pairCount spectatorCount : Nat → Nat) where

    Test : Set
    Test =
      (m : Nat) →
      Vec Pair (pairCount m) →
      Vec Link (spectatorCount m) →
      ℝ

    fineCoefficient :
      (m : Nat) →
      (Vec Pair (pairCount m) → Vec Link (spectatorCount m) → ℝ) →
      ℝ
    fineCoefficient m weight =
      Fibre.finePairsIntegral theory source bilateral
        (λ pairs →
          Product.productIntegral source
            (λ spectators → weight pairs spectators))

    coarseCoefficient :
      (m : Nat) →
      (Vec Pair (pairCount m) → Vec Link (spectatorCount m) → ℝ) →
      ℝ
    coarseCoefficient m weight =
      Product.productIntegral source
        (λ blocks →
          Fibre.actualAllPairsFibreIntegral theory source bilateral
            (λ pairs →
              Product.productIntegral source
                (λ spectators → weight pairs spectators))
            blocks)

    coefficientEqual :
      (m : Nat) →
      (weight : Vec Pair (pairCount m) → Vec Link (spectatorCount m) → ℝ) →
      fineCoefficient m weight ≡ coarseCoefficient m weight
    coefficientEqual m weight =
      trans
        (Fibre.originalAllPairsWithArbitrarySpectatorWeight
          theory source bilateral weight)
        (Fibre.originalInterleavedIntegralIsCoarseFibre
          theory source bilateral
          (λ pairs →
            Product.productIntegral source
              (λ spectators → weight pairs spectators)))

    variableWeightIndexedSourceFamily :
      (weight :
        (m : Nat) →
        Vec Pair (pairCount m) →
        Vec Link (spectatorCount m) →
        ℝ) →
      Fam.W1IndexedSourceFamily Nat Test
    variableWeightIndexedSourceFamily weight = record
      { familyAt = λ m → record
          { fineZ = fineCoefficient m (weight m)
          ; coarseZ = coarseCoefficient m (weight m)
          ; fineF = λ left →
              fineCoefficient m
                (λ pairs spectators →
                  weight m pairs spectators
                    *ℝ left m pairs spectators)
          ; coarseF = λ left →
              coarseCoefficient m
                (λ pairs spectators →
                  weight m pairs spectators
                    *ℝ left m pairs spectators)
          ; fineG = λ right →
              fineCoefficient m
                (λ pairs spectators →
                  weight m pairs spectators
                    *ℝ right m pairs spectators)
          ; coarseG = λ right →
              coarseCoefficient m
                (λ pairs spectators →
                  weight m pairs spectators
                    *ℝ right m pairs spectators)
          ; fineFG = λ left right →
              fineCoefficient m
                (λ pairs spectators →
                  (weight m pairs spectators
                    *ℝ left m pairs spectators)
                    *ℝ right m pairs spectators)
          ; coarseFG = λ left right →
              coarseCoefficient m
                (λ pairs spectators →
                  (weight m pairs spectators
                    *ℝ left m pairs spectators)
                    *ℝ right m pairs spectators)
          ; fineNormalizerEqualsCoarseNormalizer =
              coefficientEqual m (weight m)
          ; fineFEqualsCoarseF = λ left →
              coefficientEqual m
                (λ pairs spectators →
                  weight m pairs spectators
                    *ℝ left m pairs spectators)
          ; fineGEqualsCoarseG = λ right →
              coefficientEqual m
                (λ pairs spectators →
                  weight m pairs spectators
                    *ℝ right m pairs spectators)
          ; fineFGEqualsCoarseFG = λ left right →
              coefficientEqual m
                (λ pairs spectators →
                  (weight m pairs spectators
                    *ℝ left m pairs spectators)
                    *ℝ right m pairs spectators)
          }
      }

    covarianceAt :
      (weight :
        (m : Nat) →
        Vec Pair (pairCount m) →
        Vec Link (spectatorCount m) →
        ℝ) →
      (normalization : Weld.NormalizedExpectation) →
      (m : Nat) →
      ∀ left right →
        Fam.fineCovariance
          (Fam.W1IndexedSourceFamily.familyAt
            (variableWeightIndexedSourceFamily weight) m)
          normalization left right
          ≡ Fam.coarseCovariance
              (Fam.W1IndexedSourceFamily.familyAt
                (variableWeightIndexedSourceFamily weight) m)
              normalization left right
    covarianceAt weight normalization m left right =
      Fam.covarianceEqualAt
        (variableWeightIndexedSourceFamily weight)
        m normalization left right
