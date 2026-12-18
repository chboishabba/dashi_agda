module DASHI.Analysis.BishopMachinFiniteHornerOuterLimitExact where

-- Johl Brown / DASHI: uniform outer-cutoff certificate for the
-- ORIGINAL finite atan stage, using Bishop Horner evaluation.
-- The concurrently implemented BishopMachinOriginalCayleyTerminalExact
-- remains the terminal owner; this is a stronger uniform comparison
-- usable by other original-series consumers, not a new pi authority.

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Integer.Base using (+_)
open import Data.Rational.Unnormalised using (1ℚᵘ; _/_)
import Data.Rational.Unnormalised.Properties as UP
open import Relation.Nullary.Decidable.Core using (toWitness)
import Data.Rational.Base as Q using (ℚ)
import Real as R
import RealProperties as RP
import Sequence as Seq
import DASHI.Analysis.BishopOriginalFiniteCauchyWeightedExact as S
import DASHI.Analysis.BishopOriginalFiniteDividedPowerChainExact as D
import DASHI.Analysis.BishopMachinOriginalPositiveCoefficientExact as M
import DASHI.Analysis.BishopMachinOriginalPositiveCoefficientBoundExact as B
import DASHI.Analysis.BishopOriginalFinitePolynomialEvaluationExact as E
import DASHI.Analysis.BishopMachinFiniteHornerTailExact as H
import DASHI.Analysis.BishopMachinFiniteHornerSourceWeldExact as W
import DASHI.Analysis.BishopMachinOriginalAtanFiniteStageLimitExact as Stage
import DASHI.Analysis.BishopMachinOriginalCayleyFinitePrefixExact as Prefix
import DASHI.Analysis.BishopMachinRationalCayleyToOriginalComplexExact as Bridge
import DASHI.Analysis.BishopComplexSeriesConvergenceExact as C
import DASHI.Moonshine.AbelBishopFactorialComplexImaginaryAxisTwoStepExact as Axis
import DASHI.Moonshine.AbelBishopFactorialImaginaryAxisAllCutoffsExact as All
import DASHI.Moonshine.AbelBishopOriginalComplexCarrierWeldExact as Weld
import DASHI.Moonshine.AbelBishopFactorialComplexImaginaryAxisFiniteReindexExact as Reindex
import DASHI.Moonshine.BishopMachinSetoidComplexInstanceExact as Route
import DASHI.Physics.YangMills.BalabanClayGate4BishopHalfRadiusRealEstimatesExact as I
import DASHI.Physics.YangMills.YangMillsSubmissionBishopCutsetExact as Round11
import DASHI.Analysis.BishopPowerFirstOrderDifferenceFactorisationExact as Power

open S using (_≤_; z≤; s≤)
open RP using (≃-refl; ≃-symm; ≃-trans)
open E using (transC)

degreeEnough : ∀ n → n ≤ I.evenExponent n
degreeEnough zero = z≤
degreeEnough (suc n) = s≤ (S.leStep (degreeEnough n))

halfBelowOne : R._<_ H.half R.1ℝ
halfBelowOne = RP.p<q⇒p⋆<q⋆ (+ 1 / 2) 1ℚᵘ
  (toWitness {a? = UP._<?_ (+ 1 / 2) 1ℚᵘ} _)

module Point (q : Q.ℚ) (tnn : R.NonNegative (Bridge.embedQ q))
  (small : R._≤_ (Bridge.embedQ q) H.half) where

  t : R.ℝ
  t = Bridge.embedQ q

  module Tail = H.AtRadius t tnn small

  error : Nat → R.ℝ
  error n = Tail.budget (suc n)

  radiusInside : R._<_ (R.∣ t ∣) R.1ℝ
  radiusInside = RP.<-respˡ-≃ (≃-symm (RP.nonNegx⇒∣x∣≃x tnn))
    (RP.≤-<-trans small halfBelowOne)

  errorConverges : Seq._ConvergesTo_ error R.0ℝ
  errorConverges =
    Seq.xₙ→x∧x≃y⇒xₙ→y
      (Seq.xₙyₙ→x₀y₀
        (H.eight , Power.constantConverges H.eight)
        (R.0ℝ , Seq.fast-xₙ⊆yₙ∧yₙ→y⇒xₙ→y
          (Seq.shift-is-subsequence (λ n → R.pow t n) 1)
          (R.0ℝ , Seq.∣r∣<1⇒rⁿ→0 radiusInside)))
      (RP.*-zeroʳ H.eight)

  target : Nat → C.BishopComplex
  target n = W.embed (Prefix.prefix q n)

  finiteOriginal : Nat → Nat → C.BishopComplex
  finiteOriginal n m =
    C.complex
      (Seq.SeriesOf (Reindex.factorialImaginaryRealTerm (Stage.doubleInput t n)) (suc m))
      (Seq.SeriesOf (Reindex.factorialImaginaryImagTerm (Stage.doubleInput t n)) (suc m))

  finiteOuterComparison : ∀ n m → n ≤ m → Tail.ErrorBound (suc n) (finiteOriginal n m) (target n)
  finiteOuterComparison n m nm =
    let
      d = I.evenExponent n
      a = M.truncate M.input d
      b = D.outer a m
      p = E.outerCount (suc d) m
      z = Tail.z
      comparison = Tail.finiteCompositionTail d m n (degreeEnough n) nm
      left : C._≈C_ (E.eval z b (suc n + p)) (finiteOriginal n m)
      left = transC
        (E.evalPad z b p (suc n + p) (B.lePlusRight (suc n) p)
          (E.outerSupport a (suc d) (E.supportTruncate M.input d) m))
        (transC (E.evalOuter z a (suc d) (E.supportTruncate M.input d) m)
          (transC (W.factorialPrefixCong (W.innerTruncatedEval t n) (suc m))
            (W.factorialPrefixReadback (Axis.imaginaryAxis (Stage.doubleInput t n)) (suc m))))
      right = W.canonicalEval q n
    in
    RP.≤-respˡ-≃ (RP.∣-∣-cong (RP.+-cong (proj₁ left) (RP.-‿cong (proj₁ right)))) (proj₁ comparison) ,
    RP.≤-respˡ-≃ (RP.∣-∣-cong (RP.+-cong (proj₂ left) (RP.-‿cong (proj₂ right)))) (proj₂ comparison)

  originalPhase : Round11.BishopCutset → Nat → C.BishopComplex
  originalPhase inputs n = Weld.toSeries (Stage.finitePhase inputs t n)

  realOuterLimit : ∀ inputs n →
    Seq._ConvergesTo_ (λ j → C.re (finiteOriginal n (n + j))) (C.re (originalPhase inputs n))
  realOuterLimit inputs n =
    Seq.fast-xₙ⊆yₙ∧yₙ→y⇒xₙ→y
      (Seq.shift-is-subsequence
        (Seq.SeriesOf (Reindex.factorialImaginaryRealTerm (Stage.doubleInput t n))) (suc n))
      (C.re (originalPhase inputs n) ,
        C.realConverges (All.originalBishopImaginaryFactorialIsNativeExp
          (Route.machinTranscendentals inputs) (Stage.doubleInput t n)))

  imagOuterLimit : ∀ inputs n →
    Seq._ConvergesTo_ (λ j → C.im (finiteOriginal n (n + j))) (C.im (originalPhase inputs n))
  imagOuterLimit inputs n =
    Seq.fast-xₙ⊆yₙ∧yₙ→y⇒xₙ→y
      (Seq.shift-is-subsequence
        (Seq.SeriesOf (Reindex.factorialImaginaryImagTerm (Stage.doubleInput t n))) (suc n))
      (C.im (originalPhase inputs n) ,
        C.imagConverges (All.originalBishopImaginaryFactorialIsNativeExp
          (Route.machinTranscendentals inputs) (Stage.doubleInput t n)))

  absDifferenceLimit : ∀ (f : Nat → R.ℝ) value fixed bound →
    Seq._ConvergesTo_ f value →
    (∀ j → R._≤_ (R.∣ R._-_ (f j) fixed ∣) bound) →
    R._≤_ (R.∣ R._-_ value fixed ∣) bound
  absDifferenceLimit f value fixed bound conv finite =
    Seq.xₙ≤y⇒limxₙ≤y finite
      (R.∣ R._-_ value fixed ∣ ,
        Seq.∣xₙ∣→∣x₀∣
          (R._-_ value fixed ,
            Seq.xₙ+yₙ→x₀+y₀ (value , conv)
              (R.-_ fixed , Power.constantConverges (R.-_ fixed))))

  phaseRealBound : ∀ inputs n →
    R._≤_ (R.∣ R._-_ (C.re (originalPhase inputs n)) (C.re (target n)) ∣) (R.∣ error n ∣)
  phaseRealBound inputs n =
    RP.≤-trans
      (absDifferenceLimit (λ j → C.re (finiteOriginal n (n + j)))
        (C.re (originalPhase inputs n)) (C.re (target n)) (error n)
        (realOuterLimit inputs n)
        (λ j → proj₁ (finiteOuterComparison n (n + j) (B.lePlusLeft n j))))
      RP.x≤∣x∣

  phaseImagBound : ∀ inputs n →
    R._≤_ (R.∣ R._-_ (C.im (originalPhase inputs n)) (C.im (target n)) ∣) (R.∣ error n ∣)
  phaseImagBound inputs n =
    RP.≤-trans
      (absDifferenceLimit (λ j → C.im (finiteOriginal n (n + j)))
        (C.im (originalPhase inputs n)) (C.im (target n)) (error n)
        (imagOuterLimit inputs n)
        (λ j → proj₂ (finiteOuterComparison n (n + j) (B.lePlusLeft n j))))
      RP.x≤∣x∣
