module DASHI.Physics.YangMills.YMClayW1ActualConditionalCovarianceExact where

-- Classical law of total covariance, finite Haar disintegration; source
-- calibration Bałaban CMP 98 (1985), DOI 10.1007/BF01211042 and CMP 109
-- (1987), DOI 10.1007/BF01215223. DASHI attachment to the actual variable
-- pair/spectator effective density. Not literal CMP98 Q or a rate estimate.
-- RealAnalysisAxioms and selected Haar/inverse authorities remain explicit.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.Vec.Base using (Vec)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym; subst)
open import DASHI.Foundations.RealAnalysisAxioms using
  (ℝ; 0ℝ; 1ℝ; _+ℝ_; _-ℝ_; _*ℝ_; _<ℝ_; *-comm; *-assoc;
   *-distribʳ-+; mulSubDistributes; mulOneʳ; addSubCancel; subAddCancel;
   subAddCancelMiddle; +-comm)

import DASHI.Physics.Closure.NSPeriodicModeInverseNormScaling as Inv
import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceGaugeExact as Trace
import DASHI.Physics.YangMills.YMClayStrictPositiveRealExponentialCoreExact as Exp
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Product
import DASHI.Physics.YangMills.YMClayFiniteProductHaarOrderedAlgebraExact as Ordered
import DASHI.Physics.YangMills.YMClaySUNProductHaarGaugeFromOneLinkExact as Bilateral
import DASHI.Physics.YangMills.YMClaySUNWeightedDisjointPairFibreReparamExact as Fibre
import DASHI.Physics.YangMills.YMClaySUNMatrixProductHaarC3Exact as Cong
import DASHI.Physics.YangMills.YMClayW1ActualVariableWilsonSourceExact as Actual
import DASHI.Physics.YangMills.YMClayW1SuccessiveEffectiveBlockingCoreExact as Core
import DASHI.Physics.YangMills.YMClayW1SuccessiveEffectiveBlockingExact as Tower
import DASHI.Physics.YangMills.YMClayW1VariableScaleSourceFamilyExact as Var

module _ {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (exponential : Exp.StrictPositiveRealExponential)
    (beta : Nat → ℝ)
    (oneLink : Product.OneLinkProductHaar (SUN.SUNMatrixElement theory))
    (bilateral : Bilateral.OneLinkSUNBilateralHaar theory oneLink)
    (divide : ℝ → ℝ → ℝ)
    (linear : Ordered.OneLinkOrderedHaarAlgebra oneLink)
    (strict : Ordered.OneLinkStrictlyPositiveIntegration oneLink)
    (inverse : Inv.OrderedRealInverseAuthority)
    where

  Link : Set
  Link = SUN.SUNMatrixElement theory

  Test : Nat → Set
  Test = Tower.Test theory traceData exponential beta oneLink bilateral divide

  D : (m : Nat) → Test m → Vec Link (Actual.pairCount m) → ℝ
  D = Tower.effectiveDensity theory traceData exponential beta oneLink bilateral divide

  lift : (q : Nat) →
    (Vec Link (Actual.pairCount (Core.blockingIndex q)) → ℝ) → Test q
  lift = Tower.liftEffective theory traceData exponential beta oneLink bilateral divide

  descend : (n q : Nat) → Test (Core.iterateBlocking n q) → Test q
  descend = Tower.descendWeight theory traceData exponential beta oneLink bilateral divide

  top : (n q : Nat) → Test (Core.iterateBlocking n q)
  top = Tower.actualTopWeight theory traceData exponential beta oneLink bilateral divide

  module V = Var.Variable theory oneLink bilateral Actual.pairCount Actual.spectatorCount

  PositiveWeight : (m : Nat) → Test m → Set
  PositiveWeight m weight = ∀ pairs spectators → 0ℝ <ℝ weight pairs spectators

  effectivePositive : ∀ m (w : Test m) → PositiveWeight m w →
    ∀ blocks → 0ℝ <ℝ D m w blocks
  effectivePositive m w positive =
    Fibre.originalAllPairsFibreDensityStrictlyPositive theory oneLink bilateral
      strict
      (λ pairs → Product.productIntegral oneLink (λ spectators → w pairs spectators))
      (λ pairs → Ordered.productIntegralStrictlyPositive oneLink strict
        (λ spectators → w pairs spectators) (positive pairs))

  actualTopPositive : ∀ n q → PositiveWeight (Core.iterateBlocking n q) (top n q)
  actualTopPositive n q pairs spectators = Exp.expPositive exponential _

  descendedPositive : ∀ n q (w : Test (Core.iterateBlocking n q)) →
    PositiveWeight (Core.iterateBlocking n q) w →
    PositiveWeight q (descend n q w)
  descendedPositive zero q w positive = positive
  descendedPositive (suc n) q w positive pairs spectators =
    effectivePositive (Core.blockingIndex q)
      (descend n (Core.blockingIndex q) w)
      (descendedPositive n (Core.blockingIndex q) w positive)
      (Tower.join theory traceData exponential beta oneLink bilateral divide
        q pairs spectators)

  actualDescendedPositive : ∀ n q → PositiveWeight q (descend n q (top n q))
  actualDescendedPositive n q =
    descendedPositive n q (top n q) (actualTopPositive n q)

  -- The equality uses reciprocal cancellation ONLY for strictly positive
  -- fibre masses. Truncated good/bad subweights are not admitted here.
  weightedMeanRecovers : ∀ z a → 0ℝ <ℝ z →
    z *ℝ (a *ℝ Inv.reciprocal inverse z) ≡ a
  weightedMeanRecovers z a positive =
    trans (*-comm z (a *ℝ Inv.reciprocal inverse z))
      (trans (*-assoc a (Inv.reciprocal inverse z) z)
        (trans (cong (λ x → a *ℝ x) (Inv.reciprocalCancelPositive inverse positive))
          (mulOneʳ a)))

  module Step (m : Nat) (w : Test m) (positive : PositiveWeight m w) where

    Coarse : Set
    Coarse = Vec Link (Actual.pairCount m)

    mass : Coarse → ℝ
    mass = D m w

    mark : Test m → Coarse → ℝ
    mark f = D m (λ pairs spectators → w pairs spectators *ℝ f pairs spectators)

    mixed : Test m → Test m → Coarse → ℝ
    mixed f g = D m (λ pairs spectators →
      (w pairs spectators *ℝ f pairs spectators) *ℝ g pairs spectators)

    mean : Test m → Coarse → ℝ
    mean f blocks = mark f blocks *ℝ Inv.reciprocal inverse (mass blocks)

    conditionalMixed : Test m → Test m → Coarse → ℝ
    conditionalMixed f g blocks =
      mixed f g blocks *ℝ Inv.reciprocal inverse (mass blocks)

    conditionalCovariance : Test m → Test m → Coarse → ℝ
    conditionalCovariance f g blocks =
      conditionalMixed f g blocks -ℝ (mean f blocks *ℝ mean g blocks)

    meanProductMark : Test m → Test m → Coarse → ℝ
    meanProductMark f g blocks = mass blocks *ℝ (mean f blocks *ℝ mean g blocks)

    residualMark : Test m → Test m → Coarse → ℝ
    residualMark f g blocks = mixed f g blocks -ℝ meanProductMark f g blocks

    meanMarkRecovery : ∀ f blocks → mass blocks *ℝ mean f blocks ≡ mark f blocks
    meanMarkRecovery f blocks =
      weightedMeanRecovers (mass blocks) (mark f blocks)
        (effectivePositive m w positive blocks)

    weightedResidualExact : ∀ f g blocks →
      mass blocks *ℝ conditionalCovariance f g blocks ≡ residualMark f g blocks
    weightedResidualExact f g blocks =
      trans (mulSubDistributes (mass blocks) (conditionalMixed f g blocks)
        (mean f blocks *ℝ mean g blocks))
        (cong (λ x → x -ℝ meanProductMark f g blocks)
          (weightedMeanRecovers (mass blocks) (mixed f g blocks)
            (effectivePositive m w positive blocks)))

    I : (Coarse → ℝ) → ℝ
    I = Product.productIntegral oneLink

    Z : ℝ
    Z = I mass

    globalMassPositive : 0ℝ <ℝ Z
    globalMassPositive = Ordered.productIntegralStrictlyPositive oneLink strict mass
      (effectivePositive m w positive)

    normalize : ℝ → ℝ
    normalize x = x *ℝ Inv.reciprocal inverse Z

    E : (Coarse → ℝ) → ℝ
    E h = normalize (I (λ blocks → mass blocks *ℝ h blocks))

    meanExpectationExact : ∀ f → E (mean f) ≡ normalize (I (mark f))
    meanExpectationExact f =
      cong normalize (Cong.productIntegralCongruent oneLink _ _ (meanMarkRecovery f))

    residualExpectationExact : ∀ f g →
      E (conditionalCovariance f g) ≡ normalize (I (residualMark f g))
    residualExpectationExact f g =
      cong normalize (Cong.productIntegralCongruent oneLink _ _
        (weightedResidualExact f g))

    normalizedMixedSplit : ∀ f g →
      normalize (I (mixed f g))
        ≡ normalize (I (residualMark f g)) +ℝ E (λ blocks → mean f blocks *ℝ mean g blocks)
    normalizedMixedSplit f g =
      trans
        (cong normalize
          (Cong.productIntegralCongruent oneLink _ _
            (λ blocks → sym (subAddCancel (mixed f g blocks) (meanProductMark f g blocks)))))
        (trans (cong normalize (Ordered.productIntegralAdd oneLink linear
          (residualMark f g) (meanProductMark f g)))
          (*-distribʳ-+ (I (residualMark f g)) (I (meanProductMark f g))
            (Inv.reciprocal inverse Z)))

    fineCovariance : Test m → Test m → ℝ
    fineCovariance f g =
      normalize (V.fineCoefficient m (λ pairs spectators →
        (w pairs spectators *ℝ f pairs spectators) *ℝ g pairs spectators))
      -ℝ (normalize (V.fineCoefficient m (λ pairs spectators → w pairs spectators *ℝ f pairs spectators))
        *ℝ normalize (V.fineCoefficient m (λ pairs spectators → w pairs spectators *ℝ g pairs spectators)))

    coarseCovariance : Test m → Test m → ℝ
    coarseCovariance f g = E (λ blocks → mean f blocks *ℝ mean g blocks)
      -ℝ (E (mean f) *ℝ E (mean g))

    totalCovariance : ∀ f g →
      fineCovariance f g ≡ coarseCovariance f g +ℝ E (conditionalCovariance f g)
    totalCovariance f g =
      let
        p = normalize (I (mixed f g))
        c = E (λ blocks → mean f blocks *ℝ mean g blocks)
        b = E (mean f) *ℝ E (mean g)
        r = normalize (I (residualMark f g))
        productExact = cong normalize (V.coefficientEqual m
          (λ pairs spectators → (w pairs spectators *ℝ f pairs spectators) *ℝ g pairs spectators))
        leftExact = trans (cong normalize (V.coefficientEqual m
          (λ pairs spectators → w pairs spectators *ℝ f pairs spectators)))
          (sym (meanExpectationExact f))
        rightExact = trans (cong normalize (V.coefficientEqual m
          (λ pairs spectators → w pairs spectators *ℝ g pairs spectators)))
          (sym (meanExpectationExact g))
        residualDifference : p -ℝ c ≡ r
        residualDifference = trans (cong (λ x → x -ℝ c) (normalizedMixedSplit f g))
          (addSubCancel r c)
      in
      trans (cong (λ x → x -ℝ
        (normalize (V.fineCoefficient m (λ pairs spectators → w pairs spectators *ℝ f pairs spectators))
         *ℝ normalize (V.fineCoefficient m (λ pairs spectators → w pairs spectators *ℝ g pairs spectators))))
        productExact)
      (trans (cong (λ x → p -ℝ
        (x *ℝ normalize (V.fineCoefficient m (λ pairs spectators → w pairs spectators *ℝ g pairs spectators))))
        leftExact)
      (trans (cong (λ x → p -ℝ (E (mean f) *ℝ x)) rightExact)
      (trans (sym (subAddCancelMiddle p c b))
      (trans (cong (λ x → x +ℝ (c -ℝ b)) residualDifference)
      (trans (+-comm r (c -ℝ b))
        (cong (λ x → (c -ℝ b) +ℝ x) (sym (residualExpectationExact f g))))))))

    -- The same normalizer really is the original fine mass.
    originalNormalizerExact : V.fineCoefficient m w ≡ Z
    originalNormalizerExact = V.coefficientEqual m w

  -- Every member of the one-top-source finite trajectory now has a
  -- strictly positive conditional density, hence the same source
  -- total-covariance theorem applies at every depth.
  module ActualStep (n q : Nat) =
    Step q (descend n q (top n q)) (actualDescendedPositive n q)
