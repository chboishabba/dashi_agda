module DASHI.Physics.YangMills.YMClayOriginalWilsonFiniteTwoSourceJetExact where

------------------------------------------------------------------------
-- Y.01/Y.02 FINITE ORIGINAL WILSON -> TWO MARKED SOURCE JET.
--
-- All finite observables are literal scalar-valued functions on the
-- ORIGINAL changing periodic SU(N) link carrier.  The finite Gibbs
-- measure is exactly YMClaySUNVariablePhysicalCutoffFamilyExact's
-- product-Haar-normalised Wilson measure; no second covariance, measure,
-- group action, beta history or selected J algebra is introduced.
--
-- The first and mixed SECOND FORMAL source jets are the actual
-- normalized Wilson one- and two-insertion expectations.  The formal
-- logarithmic second jet is their connected combination.  Reuse the
-- existing NormalizedTwoSourceConnectedCumulantExact algebraic proof
-- to identify the literal two source directions with this covariance.
--
-- IMPORTANT: a formal jet is NOT a claimed analytic derivative of the
-- actual exponential generating functional.  Its identification with
-- CMP119/CMP116's actual analytic J coordinates and differentiated
-- localized shell remains a named Y.02 physical source theorem.
-- Likewise the compact Borel one-link Haar realization, continuum,
-- physical clustering and Agda kernel acceptance are NOT inferred.
------------------------------------------------------------------------

open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (cong; trans)
open import DASHI.Foundations.RealAnalysisAxioms
  using (ℝ; 0ℝ; 1ℝ; _+ℝ_; _*ℝ_; _-ℝ_; _<ℝ_; _≤ℝ_)

import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.CompactLieGroupCore as Core
import DASHI.Physics.YangMills.CompactLieLatticeGauge as Gauge
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceGaugeExact as Trace
import DASHI.Physics.YangMills.YMClaySUNVariablePeriodicGibbsGaugeExact as Wilson
import DASHI.Physics.YangMills.YMClaySUNVariablePhysicalCutoffFamilyExact as Family
import DASHI.Physics.YangMills.YMClaySUNVariablePeriodicProductHaarExact as ProductHaar
import DASHI.Physics.YangMills.YMClayNativePositiveBondEnumerationVectorExact as Codec
import DASHI.Physics.YangMills.YMClayFiniteProductHaarOrderedAlgebraExact as Ordered
import DASHI.Physics.YangMills.YangMillsPhysicalFiniteMeasureCylinderAlgebraExact as Finite
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Haar
import DASHI.Physics.YangMills.YMClaySUNProductHaarGaugeFromOneLinkExact as Bilateral
import DASHI.Physics.Foundations.CMP119AntigravityRealGibbsDensityPositiveExact as Exp
import DASHI.Physics.YangMills.YMClayStrictPositiveRealExponentialCoreExact as CoreExp
import DASHI.Physics.YangMills.YangMillsClayPinnedPhysicalCarriersExact as Physical
import DASHI.Physics.YangMills.NormalizedTwoSourceConnectedCumulantExact as Cumulant
open Cumulant

module GroupJet
    {Carrier : Set}
    (groupHere : Core.Group Carrier)
    (value : Carrier → ℝ)
    (classValue : Gauge.ClassFunction groupHere value)
    (exponential : Exp.StrictPositiveRealExponential)
    (beta : Nat → ℝ)
    (oneLink : Haar.OneLinkProductHaar Carrier)
    (bilateral : Bilateral.OneLinkGroupBilateralHaar groupHere oneLink)
    (divide : ℝ → ℝ → ℝ)
  where

  coreExponential : CoreExp.StrictPositiveRealExponential
  coreExponential = record
    { expReal = Exp.expReal exponential
    ; expPositive = Exp.expPositive exponential
    }

  OriginalLinks : Nat → Set
  OriginalLinks n = Wilson.GroupPeriodicLinks groupHere n

  OriginalObservable : Nat → Set
  OriginalObservable n = OriginalLinks n → ℝ

  originalWilsonMeasure :
    (n : Nat) → Physical.PhysicalFiniteYMMeasure (OriginalLinks n) ℝ
  originalWilsonMeasure =
    Family.GroupFamily.physicalFiniteCutoffMeasure
      groupHere value classValue coreExponential beta oneLink bilateral divide

  -- Y.01 source anchoring: the measure used by BOTH marked directions
  -- is the literal six-plane Wilson Gibbs density at each physical cutoff.
  originalWilsonDensityIsSelectedWilson :
    ∀ n links →
    Physical.density (originalWilsonMeasure n) links
    ≡ Wilson.periodicGroupGibbsDensity
        groupHere value classValue coreExponential n (beta n) links
  originalWilsonDensityIsSelectedWilson =
    Family.GroupFamily.physicalFiniteDensitySameWilson
      groupHere value classValue coreExponential beta oneLink bilateral divide

  -- This proof is the actual partition identity already derived from one
  -- selected product-Haar source, not a fresh normalization axiom.
  originalWilsonPartitionIsSelectedProductHaar :
    ∀ n →
    Physical.partitionFunction (originalWilsonMeasure n)
    ≡
    (Physical.haarIntegral (originalWilsonMeasure n))
      (Wilson.periodicGroupGibbsDensity
        groupHere value classValue coreExponential n (beta n))
  originalWilsonPartitionIsSelectedProductHaar n = refl

  -- All per-cutoff numerator integration laws come from the ORIGINAL
  -- one-link Haar product, not from a different analytic CMP119 measure.
  originalWilsonFiniteIntegrationLaws :
    (ordered : Ordered.OneLinkOrderedHaarAlgebra oneLink)
    (strictToWeak : ∀ {value} → 0ℝ <ℝ value → 0ℝ ≤ℝ value)
    (n : Nat) →
    Finite.PhysicalFiniteMeasureIntegrationLaws (originalWilsonMeasure n)
  originalWilsonFiniteIntegrationLaws ordered strictToWeak n =
    ProductHaar.GroupProduct.periodicProductIntegrationLaws
      groupHere value classValue coreExponential n (beta n)
      oneLink (Codec.decodeOriginalBonds (suc n)) divide
      ordered strictToWeak

  -- The numerator of the constant insertion is the ORIGINAL Wilson
  -- partition; it cannot be picked independently of the marked source.
  originalWilsonUnitNumeratorIsPartition :
    (ordered : Ordered.OneLinkOrderedHaarAlgebra oneLink)
    (strictToWeak : ∀ {value} → 0ℝ <ℝ value → 0ℝ ≤ℝ value)
    (n : Nat) →
    Finite.unnormalizedNumerator
      (originalWilsonMeasure n) Finite.oneObservable
    ≡ Physical.partitionFunction (originalWilsonMeasure n)
  originalWilsonUnitNumeratorIsPartition ordered strictToWeak n =
    Finite.numeratorOneIsPartitionFunction
      (originalWilsonFiniteIntegrationLaws ordered strictToWeak n)

  -- Actual source numerators are additive on the selected periodic carrier.
  originalWilsonInsertionNumeratorAdd :
    (ordered : Ordered.OneLinkOrderedHaarAlgebra oneLink)
    (strictToWeak : ∀ {value} → 0ℝ <ℝ value → 0ℝ ≤ℝ value)
    (n : Nat) (left right : OriginalObservable n) →
    Finite.unnormalizedNumerator
      (originalWilsonMeasure n) (Finite.addObservable left right)
    ≡
    Finite.unnormalizedNumerator (originalWilsonMeasure n) left
    +ℝ
    Finite.unnormalizedNumerator (originalWilsonMeasure n) right
  originalWilsonInsertionNumeratorAdd ordered strictToWeak n left right =
    Finite.numeratorAdd
      (originalWilsonFiniteIntegrationLaws ordered strictToWeak n)
      left right

  -- Normalization is NOT inherited from an arbitrary divide operation.
  -- Strict positivity is inherited from the actual one-link product Haar;
  -- only the selected real-division cancellation law is a separate scalar
  -- input.  This avoids silently identifying an arbitrary ratio with Z/Z=1.
  originalWilsonExpectationOfUnitIsOne :
    (ordered : Ordered.OneLinkOrderedHaarAlgebra oneLink)
    (strictToWeak : ∀ {value} → 0ℝ <ℝ value → 0ℝ ≤ℝ value)
    (strict : Ordered.OneLinkStrictlyPositiveIntegration oneLink)
    (divideSelf : ∀ denominator →
      0ℝ <ℝ denominator → divide denominator denominator ≡ 1ℝ)
    (n : Nat) →
    Physical.normalizedExpectation (originalWilsonMeasure n)
      Finite.oneObservable ≡ 1ℝ
  originalWilsonExpectationOfUnitIsOne
    ordered strictToWeak strict divideSelf n =
    trans
      (cong
        (λ numerator →
          divide numerator
            (Physical.partitionFunction (originalWilsonMeasure n)))
        (originalWilsonUnitNumeratorIsPartition ordered strictToWeak n))
      (divideSelf
        (Physical.partitionFunction (originalWilsonMeasure n))
        (Family.GroupFamily.physicalFinitePartitionPositive
          groupHere value classValue coreExponential beta oneLink bilateral divide
          strict n))

  originalWilsonExpectation :
    (n : Nat) → OriginalObservable n → ℝ
  originalWilsonExpectation n =
    Physical.normalizedExpectation (originalWilsonMeasure n)

  originalWilsonPair :
    (n : Nat) → OriginalObservable n → OriginalObservable n →
    OriginalObservable n
  originalWilsonPair n left right links = left links *ℝ right links

  -- The genuine n-varying Wilson observable algebra.  Its one- and
  -- two-point expectations are computed on the SAME actual finite measure.
  originalWilsonMomentAlgebra :
    (n : Nat) →
    Cumulant.TwoSourceMomentAlgebra (OriginalObservable n) ℝ
  originalWilsonMomentAlgebra n = record
    { subtract =
        λ left right → left -ℝ right
    ; multiply = _*ℝ_
    ; productObservable =
        originalWilsonPair n
    ; expectation =
        originalWilsonExpectation n
    }

  -- Define coefficients of the normalized FORMAL two-source jet.
  -- This does not assume differentiation under a Haar integral.
  originalWilsonNormalizedJet :
    (n : Nat) →
    Cumulant.NormalizedLogSourceCalculus (originalWilsonMomentAlgebra n)
  originalWilsonNormalizedJet n = record
    { firstSourceDerivative =
        originalWilsonExpectation n
    ; mixedSecondSourceDerivative =
        λ left right →
          originalWilsonExpectation n (originalWilsonPair n left right)
    ; mixedSecondLogDerivative =
        λ left right →
          originalWilsonExpectation n (originalWilsonPair n left right)
          -ℝ
          (originalWilsonExpectation n left
            *ℝ originalWilsonExpectation n right)
    ; normalizedFirstDerivativeMeaning =
        λ observable → refl
    ; normalizedMixedSecondDerivativeMeaning =
        λ left right → refl
    ; normalizedLogHessianRule =
        λ left right → refl
    }

  -- The two source directions are THE ORIGINAL observables themselves.
  -- There is no arbitrary J-index type or extra equality premise.
  originalWilsonLiteralJetDirections :
    (n : Nat) →
    Cumulant.LiteralTwoSourceInsertionMeaning
      (originalWilsonNormalizedJet n) (OriginalObservable n)
  originalWilsonLiteralJetDirections n = record
    { sourceDirectionOf =
        λ observable → observable
    ; literalFirstDerivative =
        originalWilsonExpectation n
    ; literalMixedSecondDerivative =
        λ left right →
          originalWilsonExpectation n (originalWilsonPair n left right)
    ; literalMixedSecondLogDerivative =
        λ left right →
          originalWilsonExpectation n (originalWilsonPair n left right)
          -ℝ
          (originalWilsonExpectation n left
            *ℝ originalWilsonExpectation n right)
    ; firstDirectionAgrees =
        λ observable → refl
    ; secondDirectionAgrees =
        λ left right → refl
    ; logSecondDirectionAgrees =
        λ left right → refl
    }

  originalWilsonMixedJetIsSameFiniteCovariance :
    ∀ n (left right : OriginalObservable n) →
    Cumulant.literalMixedSecondLogDerivative
      (originalWilsonLiteralJetDirections n)
      (Cumulant.sourceDirectionOf (originalWilsonLiteralJetDirections n) left)
      (Cumulant.sourceDirectionOf (originalWilsonLiteralJetDirections n) right)
    ≡
    (originalWilsonExpectation n (originalWilsonPair n left right)
      -ℝ
      (originalWilsonExpectation n left
        *ℝ originalWilsonExpectation n right))
  originalWilsonMixedJetIsSameFiniteCovariance n left right =
    Cumulant.literalMixedLogDerivativeIsConnectedCovariance
      (originalWilsonLiteralJetDirections n) left right

  -- An explicitly named second route checks that the selected covariance
  -- is the very same cumulant of the same finite Wilson moment algebra.
  originalWilsonMixedJetIsOriginalConnectedCumulant :
    ∀ n (left right : OriginalObservable n) →
    Cumulant.literalMixedSecondLogDerivative
      (originalWilsonLiteralJetDirections n)
      (Cumulant.sourceDirectionOf (originalWilsonLiteralJetDirections n) left)
      (Cumulant.sourceDirectionOf (originalWilsonLiteralJetDirections n) right)
    ≡ Cumulant.connectedCovariance
        (originalWilsonMomentAlgebra n) left right
  originalWilsonMixedJetIsOriginalConnectedCumulant n left right =
    Cumulant.literalMixedLogDerivativeIsConnectedCovariance
      (originalWilsonLiteralJetDirections n) left right

-- Audit boundary: this module supplies a closed formal finite-source jet,
-- not a physical CMP116 localization theorem or a Clay solution.


-- Existing matrix API specialized to the actual group source.
module _
    {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (exponential : Exp.StrictPositiveRealExponential)
    (beta : Nat → ℝ)
    (oneLink : Haar.OneLinkProductHaar (SUN.SUNMatrixElement theory))
    (bilateral : Bilateral.OneLinkSUNBilateralHaar theory oneLink)
    (divide : ℝ → ℝ → ℝ)
  where

  open GroupJet (SUN.sunMatrixGroup theory)
    (Trace.matrixWilsonValue traceData) (Trace.sunTraceClass traceData)
    exponential beta oneLink (Bilateral.sunAsGroupBilateral theory oneLink bilateral)
    divide public
