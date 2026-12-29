module DASHI.Physics.YangMills.YMClayW1FiniteRGRealCovarianceSourceExact where

------------------------------------------------------------------------
-- SOURCE CALIBRATION / DASHI EXTENSION
--
-- Tadeusz Bałaban, "Averaging Operations for Lattice Gauge Theories",
-- Communications in Mathematical Physics 98 (1985), 17--51,
-- DOI: 10.1007/BF01211042.  Tadeusz Bałaban, "Renormalization Group
-- Approach to Lattice Gauge Field Theories. I", Communications in
-- Mathematical Physics 109 (1987), 249--301, DOI: 10.1007/BF01215223.
-- The finite Haar disintegration and physical Wilson weight are source
-- calibration.  The real covariance-step inhabitant below is a DASHI
-- reconstruction from the accepted W1 pair-fibre and variable-source
-- modules.  It proves no literal CMP98 Q and makes no Clay promotion claim.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; suc; _+_)
open import Data.Vec.Base using (Vec)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; subst; sym; trans)

open import DASHI.Foundations.RealAnalysisAxioms using
  ( ℝ
  ; 0ℝ
  ; 1ℝ
  ; _+ℝ_
  ; _-ℝ_
  ; _*ℝ_
  ; -ℝ_
  ; _<ℝ_
  ; *-comm
  ; mulZeroˡ
  ; mulOneʳ
  ; negEqSubZero
  ; subEqAddNeg
  ; subMulDistributes
  ; mulSubDistributes
  )

import DASHI.Physics.Closure.NSPeriodicModeInverseNormScaling as Scaling
open import DASHI.Physics.YangMills.BalabanAxiomaticRealPolynomialSolver using
  ( module RealPolynomialSolver )
import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceGaugeExact as Trace
import DASHI.Physics.YangMills.YMClayStrictPositiveRealExponentialCoreExact as Exp
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Product
import DASHI.Physics.YangMills.YMClayFiniteProductHaarOrderedAlgebraExact as Ordered
import DASHI.Physics.YangMills.YMClaySUNProductHaarGaugeFromOneLinkExact as Bilateral
import DASHI.Physics.YangMills.YMClaySUNMatrixProductHaarC3Exact as IntegralCongruence
import DASHI.Physics.YangMills.YMClaySUNWeightedDisjointPairFibreReparamExact as Fibre
import DASHI.Physics.YangMills.YMClayNativePositiveBondEnumerationVectorExact as Codec
import DASHI.Physics.YangMills.YMClaySUNVariablePeriodicProductHaarExact as VariableHaar
import DASHI.Physics.YangMills.YMClaySUNVariablePhysicalCutoffFamilyExact as Phys
import DASHI.Physics.YangMills.YMClayW1ActualVariableWilsonSourceExact as Actual
import DASHI.Physics.YangMills.YMClayW1FiniteRGRealCovarianceTelescopeExact as Tel

open RealPolynomialSolver using (solve; _:=_; _:+_; _:*_; :-_)

module _ {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (exponential : Exp.StrictPositiveRealExponential)
    (beta : Nat → ℝ)
    (oneLink : Product.OneLinkProductHaar (SUN.SUNMatrixElement theory))
    (bilateral : Bilateral.OneLinkSUNBilateralHaar theory oneLink)
    (linear : Ordered.OneLinkOrderedHaarAlgebra oneLink)
    (strict : Ordered.OneLinkStrictlyPositiveIntegration oneLink)
    (divide : ℝ → ℝ → ℝ)
    (inverse : Scaling.OrderedRealInverseAuthority)
    where

  Link : Set
  Link = SUN.SUNMatrixElement theory

  Pair : Set
  Pair = Fibre.Pair theory oneLink bilateral

  negativeOneMul :
    ∀ value → (-ℝ 1ℝ) *ℝ value ≡ -ℝ value
  negativeOneMul value =
    trans
      (cong (λ coefficient → coefficient *ℝ value) (negEqSubZero 1ℝ))
      (trans
        (subMulDistributes 0ℝ 1ℝ value)
        (trans
          (cong₂ _-ℝ_ (mulZeroˡ value)
            (trans (*-comm 1ℝ value) (mulOneʳ value)))
          (sym (negEqSubZero value))))

  productIntegralSub :
    ∀ {n : Nat} (left right : Vec Link n → ℝ) →
    Product.productIntegral oneLink
      (λ links → left links -ℝ right links)
      ≡ Product.productIntegral oneLink left
        -ℝ Product.productIntegral oneLink right
  productIntegralSub {n = n} left right =
    trans
      (IntegralCongruence.productIntegralCongruent oneLink _ _
        (λ links → subEqAddNeg (left links) (right links)))
      (trans
        (Ordered.productIntegralAdd oneLink linear left
          (λ links → -ℝ right links))
        (trans
          (cong₂ _+ℝ_ refl (productIntegralNegAt n right))
          (sym
            (subEqAddNeg (Product.productIntegral oneLink left)
              (Product.productIntegral oneLink right)))))
    where
      productIntegralNegAt :
        ∀ n (observable : Vec Link n → ℝ) →
        Product.productIntegral oneLink (λ links → -ℝ observable links)
          ≡ -ℝ Product.productIntegral oneLink observable
      productIntegralNegAt n observable =
        trans
          (IntegralCongruence.productIntegralCongruent oneLink _ _
            (λ links → sym (negativeOneMul (observable links))))
          (trans
            (Ordered.productIntegralScale oneLink linear (-ℝ 1ℝ) observable)
            (negativeOneMul (Product.productIntegral oneLink observable)))

  physicalWeightPositive :
    (m : Nat) →
    ∀ pairs spectators →
    0ℝ <ℝ Actual.physicalWeight
      theory traceData exponential beta oneLink bilateral divide
      m pairs spectators
  physicalWeightPositive m pairs spectators =
    subst
      (λ value → 0ℝ <ℝ value)
      (sym
        (Phys.physicalFiniteDensitySameWilson
          theory traceData exponential beta oneLink bilateral divide
          (m + suc m)
          (Codec.decodeOriginalBonds (suc (m + suc m))
            (Actual.joinFineBonds
              theory traceData exponential beta oneLink bilateral divide
              m pairs spectators))))
      (VariableHaar.periodicActualDensityStrictPositive
        theory traceData exponential (m + suc m) (beta (m + suc m))
        oneLink (Codec.decodeOriginalBonds (suc (m + suc m))) divide
        (Codec.decodeOriginalBonds (suc (m + suc m))
          (Actual.joinFineBonds
            theory traceData exponential beta oneLink bilateral divide
            m pairs spectators)))

  spectatorWeight :
    (m : Nat) →
    Vec Pair (Actual.pairCount m) → ℝ
  spectatorWeight m pairs =
    Product.productIntegral oneLink
      (λ spectators →
        Actual.physicalWeight
          theory traceData exponential beta oneLink bilateral divide
          m pairs spectators)

  spectatorWeightPositive :
    (m : Nat) →
    ∀ pairs → 0ℝ <ℝ spectatorWeight m pairs
  spectatorWeightPositive m pairs =
    Ordered.productIntegralStrictlyPositive oneLink strict
      (λ spectators →
        Actual.physicalWeight
          theory traceData exponential beta oneLink bilateral divide
          m pairs spectators)
      (physicalWeightPositive m pairs)

  effectiveDensity :
    (m : Nat) →
    Vec Link (Actual.pairCount m) → ℝ
  effectiveDensity m =
    Fibre.originalAllPairsEffectiveDensity theory oneLink bilateral
      (spectatorWeight m)

  effectiveDensityPositive :
    (m : Nat) →
    ∀ coarse → 0ℝ <ℝ effectiveDensity m coarse
  effectiveDensityPositive m =
    Fibre.originalAllPairsFibreDensityStrictlyPositive
      theory oneLink bilateral strict (spectatorWeight m)
      (spectatorWeightPositive m)

  totalWeight :
    (m : Nat) → ℝ
  totalWeight m =
    Product.productIntegral oneLink (effectiveDensity m)

  totalWeightPositive :
    (m : Nat) → 0ℝ <ℝ totalWeight m
  totalWeightPositive m =
    Ordered.productIntegralStrictlyPositive oneLink strict
      (effectiveDensity m) (effectiveDensityPositive m)

  fibreNumerator :
    (m : Nat) →
    (Vec Pair (Actual.pairCount m) → ℝ) →
    Vec Link (Actual.pairCount m) → ℝ
  fibreNumerator m observable =
    Fibre.actualAllPairsFibreIntegral theory oneLink bilateral
      (λ pairs → spectatorWeight m pairs *ℝ observable pairs)

  conditional :
    (m : Nat) →
    (Vec Pair (Actual.pairCount m) → ℝ) →
    Vec Link (Actual.pairCount m) → ℝ
  conditional m observable coarse =
    fibreNumerator m observable coarse
      *ℝ Scaling.reciprocal inverse (effectiveDensity m coarse)

  private
    reorderMul :
      ∀ (den num reciprocal : ℝ) →
      den *ℝ (num *ℝ reciprocal)
        ≡ num *ℝ (reciprocal *ℝ den)
    reorderMul =
      solve 3
        (λ den num reciprocal →
          (den :* (num :* reciprocal))
            := (num :* (reciprocal :* den)))
        refl

  densityTimesConditional :
    (numerator density : ℝ) →
    0ℝ <ℝ density →
    density *ℝ
      (numerator *ℝ Scaling.reciprocal inverse density)
      ≡ numerator
  densityTimesConditional numerator density positive =
    trans
      (reorderMul density numerator
        (Scaling.reciprocal inverse density))
      (trans
        (cong (λ value → numerator *ℝ value)
          (Scaling.reciprocalCancelPositive inverse positive))
        (mulOneʳ numerator))

  fineMoment :
    (m : Nat) →
    (Vec Pair (Actual.pairCount m) → ℝ) → ℝ
  fineMoment m observable =
    Fibre.finePairsIntegral theory oneLink bilateral
      (λ pairs → spectatorWeight m pairs *ℝ observable pairs)

  coarseMoment :
    (m : Nat) →
    (Vec Link (Actual.pairCount m) → ℝ) → ℝ
  coarseMoment m observable =
    Product.productIntegral oneLink
      (λ coarse → effectiveDensity m coarse *ℝ observable coarse)

  fineMomentConditional :
    (m : Nat) →
    ∀ observable →
    fineMoment m observable
      ≡ coarseMoment m (conditional m observable)
  fineMomentConditional m observable =
    trans
      (Fibre.originalAllPairsGeneralWeightedChange
        theory oneLink bilateral integrand)
      (trans
        (Fibre.originalInterleavedIntegralIsCoarseFibre
          theory oneLink bilateral integrand)
        (IntegralCongruence.productIntegralCongruent oneLink _ _
          (λ coarse →
            sym
              (densityTimesConditional
                (fibreNumerator m observable coarse)
                (effectiveDensity m coarse)
                (effectiveDensityPositive m coarse)))))
    where
      integrand : Vec Pair (Actual.pairCount m) → ℝ
      integrand pairs = spectatorWeight m pairs *ℝ observable pairs

  coarseMomentSub :
    (m : Nat) →
    ∀ left right →
    coarseMoment m (λ coarse → left coarse -ℝ right coarse)
      ≡ coarseMoment m left -ℝ coarseMoment m right
  coarseMomentSub m left right =
    trans
      (IntegralCongruence.productIntegralCongruent oneLink _ _
        (λ coarse →
          mulSubDistributes (effectiveDensity m coarse)
            (left coarse) (right coarse)))
      (productIntegralSub
        (λ coarse → effectiveDensity m coarse *ℝ left coarse)
        (λ coarse → effectiveDensity m coarse *ℝ right coarse))

  finiteCovarianceStep :
    (m : Nat) →
    Tel.FiniteRGRealCovarianceStep
      (Vec Pair (Actual.pairCount m))
      (Vec Link (Actual.pairCount m))
  finiteCovarianceStep m = record
    { fineMoment = fineMoment m
    ; coarseMoment = coarseMoment m
    ; conditional = conditional m
    ; totalWeight = totalWeight m
    ; totalWeightPositive = totalWeightPositive m
    ; fineMomentConditional = fineMomentConditional m
    ; coarseMomentSub = coarseMomentSub m
    }

  actualCovarianceDecompositionAt :
    (m : Nat) →
    ∀ left right →
    Tel.fineCovariance inverse (finiteCovarianceStep m) left right
      ≡ Tel.coarseCovariance inverse (finiteCovarianceStep m)
          (Tel.conditional (finiteCovarianceStep m) left)
          (Tel.conditional (finiteCovarianceStep m) right)
        +ℝ Tel.conditionalFibreResidual inverse (finiteCovarianceStep m)
            left right
  actualCovarianceDecompositionAt m =
    Tel.covarianceDecomposition inverse (finiteCovarianceStep m)
