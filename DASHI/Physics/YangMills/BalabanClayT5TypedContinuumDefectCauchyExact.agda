module DASHI.Physics.YangMills.BalabanClayT5TypedContinuumDefectCauchyExact where

------------------------------------------------------------------------
-- TYPED T5 CONTINUUM DEFECT TELESCOPING -> EXPLICIT CAUCHY MODULUS
--
-- The historical configured T5 ABI stores
--
--   expectationDifferenceIsDefect
--   finiteTailControlsTelescopingDifference
--   continuumDefectLimitExists
--
-- only as Set-valued names.  They cannot consume the rational dyadic theorem
-- proved in BalabanClayT5ConfiguredDyadicTailSummationExact.
--
-- This module isolates exactly the two physical facts needed for the
-- quantitative continuum argument on one typed carrier.  It deliberately
-- does not depend on the legacy Set-valued continuum-limit fields:
--
--   (1) |delta_k(O)| <= (1/4) 2^{-k};
--   (2) E_k(O) - E_{k+N}(O) is exactly the signed finite defect sum.
--
-- The absolute finite-tail estimate and uniform Cauchy modulus are then
-- machine theorems.  No rational limit is manufactured here: ℚ is not
-- complete, so passage from this modulus to an actual continuum expectation
-- belongs to the repository's completion / measure-topology machinery.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.Nat.Base using (_+_)
open import Data.Nat.Properties using (+-comm; +-suc; +-identityʳ)
open import Data.Rational.Base as ℚ using
  (ℚ; 0ℚ; _+_; _-_; _≤_; ∣_∣)
import Data.Rational.Properties as ℚP
open import Relation.Binary.PropositionalEquality using (subst; sym; trans; cong)
import Data.Rational.Tactic.RingSolver as Ring

open import DASHI.Physics.YangMills.CompactLieProofLevel
import DASHI.Analysis.CanonicalRationalMetric as Metric
import DASHI.Analysis.FastCauchyReals as Fast
import DASHI.Physics.YangMills.BalabanClayT5ConfiguredGeometricTailExact as Tail
import DASHI.Physics.YangMills.BalabanClayT5ConfiguredPhysicalTailMomentInstanceExact as Configured
import DASHI.Physics.YangMills.BalabanClayT5ConfiguredDyadicTailSummationExact as Sum

------------------------------------------------------------------------
-- Literal successor iteration used by the exact telescoping endpoint.
-- Keeping this recursive definition local avoids smuggling in a separate
-- cutoff arithmetic convention.
------------------------------------------------------------------------

advance : Nat → Nat → Nat
advance start count = start + count

record TypedContinuumDefectCauchyData (Observable : Set) : Set₁ where
  field
    -- Canonical A3 carrier.  This deliberately does NOT contain the legacy
    -- Set-valued continuumDefectLimitExists / finiteTailControls... fields.
    expectation : Nat → Observable → ℚ
    oneStepDefect : Nat → Observable → ℚ

    -- Physical A1 input in the form actually needed by a metric/Cauchy theorem.
    oneStepDefectAbsoluteBound :
      ∀ cutoff observable →
      ∣ oneStepDefect cutoff observable ∣
      ≤ Tail.rootedShellTail cutoff

    -- Narrow remaining A3 physical seam: exact same-observable telescoping.
    telescopingExpectationDifferenceExact :
      ∀ start count observable →
      expectation start observable
        - expectation (advance start count) observable
      ≡ Sum.defectPartial
          (λ cutoff → oneStepDefect cutoff observable)
          start count

open TypedContinuumDefectCauchyData public

------------------------------------------------------------------------
-- Absolute finite defect sum.
------------------------------------------------------------------------

-- Do not ask the source to prove every finite signed telescope again.
-- Its actual adjacent expectation difference determines the defect; the
-- only quantitative input is the absolute bound on that same difference.
actualAdjacentDefect :
  ∀ {Observable : Set} →
  (Nat → Observable → ℚ) → Nat → Observable → ℚ
actualAdjacentDefect E cutoff observable =
  E cutoff observable - E (suc cutoff) observable

actualAdjacentDefectTelescopes :
  ∀ {Observable : Set} (E : Nat → Observable → ℚ) start count observable →
  E start observable - E (advance start count) observable
  ≡ Sum.defectPartial (λ cutoff → actualAdjacentDefect E cutoff observable) start count
actualAdjacentDefectTelescopes E start zero observable
  rewrite +-identityʳ start = Ring.solve-∀ (E start observable)
actualAdjacentDefectTelescopes E start (suc count) observable
  rewrite +-suc start count =
  trans
    (Ring.solve-∀ (E start observable) (E (suc start) observable)
      (E (advance (suc start) count) observable))
    (cong (λ rest → actualAdjacentDefect E start observable + rest)
      (actualAdjacentDefectTelescopes E (suc start) count observable))

typedContinuumDefectFromActualAdjacent :
  ∀ {Observable : Set} (E : Nat → Observable → ℚ) →
  (∀ cutoff observable →
    ∣ actualAdjacentDefect E cutoff observable ∣ ≤ Tail.rootedShellTail cutoff) →
  TypedContinuumDefectCauchyData Observable
typedContinuumDefectFromActualAdjacent E absoluteBound = record
  { expectation = E
  ; oneStepDefect = actualAdjacentDefect E
  ; oneStepDefectAbsoluteBound = absoluteBound
  ; telescopingExpectationDifferenceExact = actualAdjacentDefectTelescopes E
  }

-- A non-dyadic actual RG estimate may be paid by the existing decreasing
-- source coordinate (e.g. the squared-coupling reciprocal plus regulator).
-- This is the same expectation telescope, NOT an assumption of a geometric
-- tail for an asymptotically free g² clock.
rationalSelfDifferenceZero : ∀ x → x - x ≡ 0ℚ
rationalSelfDifferenceZero = Ring.solve-∀

expectationDifferencePaidByCoordinate :
  ∀ {Observable : Set} (E : Nat → Observable → ℚ)
    (coordinate : Nat → Observable → ℚ) →
  (∀ cutoff observable →
    ∣ actualAdjacentDefect E cutoff observable ∣ + coordinate (suc cutoff) observable
    ≤ coordinate cutoff observable) →
  ∀ start count observable →
  ∣ E start observable - E (advance start count) observable ∣
    + coordinate (advance start count) observable ≤ coordinate start observable
expectationDifferencePaidByCoordinate E coordinate step start zero observable
  rewrite +-identityʳ start
        | rationalSelfDifferenceZero (E start observable)
        | Metric.absZeroℚ
        | ℚP.+-identityˡ (coordinate start observable) = ℚP.≤-refl
expectationDifferencePaidByCoordinate E coordinate step start (suc count) observable
  rewrite +-suc start count =
  let
    first = ∣ actualAdjacentDefect E start observable ∣
    next = suc start
    endpoint = advance next count
    rest = ∣ E next observable - E endpoint observable ∣
    tail = coordinate endpoint observable
    triangle = Metric.absDifferenceTriangle
      (E start observable) (E next observable) (E endpoint observable)
    associated : (first + rest) + tail ≡ first + (rest + tail)
    associated = ℚP.+-assoc first rest tail
    tailPaid = expectationDifferencePaidByCoordinate E coordinate step next count observable
    summed : first + (rest + tail) ≤ first + coordinate next observable
    summed = ℚP.+-mono-≤ ℚP.≤-refl tailPaid
  in
  ℚP.≤-trans
    (subst (λ bound →
      ∣ E start observable - E endpoint observable ∣ + tail ≤ bound)
      associated (ℚP.+-mono-≤ triangle ℚP.≤-refl))
    (ℚP.≤-trans summed (step start observable))

absoluteDefectPartialBelowFiniteDyadicTail :
  ∀ {Observable} →
  (dataSet : TypedContinuumDefectCauchyData Observable) →
  ∀ start count observable →
  ∣ Sum.defectPartial
      (λ cutoff →
        oneStepDefect dataSet cutoff observable)
      start count ∣
  ≤ Configured.finiteDyadicTail start count
absoluteDefectPartialBelowFiniteDyadicTail dataSet start zero observable
  rewrite Metric.absZeroℚ =
  ℚP.≤-refl
absoluteDefectPartialBelowFiniteDyadicTail dataSet start (suc count) observable =
  ℚP.≤-trans
    (ℚP.∣p+q∣≤∣p∣+∣q∣
      (oneStepDefect dataSet start observable)
      (Sum.defectPartial
        (λ cutoff →
          oneStepDefect dataSet cutoff observable)
        (suc start) count))
    (ℚP.+-mono-≤
      (oneStepDefectAbsoluteBound dataSet start observable)
      (absoluteDefectPartialBelowFiniteDyadicTail
        dataSet (suc start) count observable))

absoluteDefectPartialBelowInfiniteMajorant :
  ∀ {Observable} →
  (dataSet : TypedContinuumDefectCauchyData Observable) →
  ∀ start count observable →
  ∣ Sum.defectPartial
      (λ cutoff →
        oneStepDefect dataSet cutoff observable)
      start count ∣
  ≤ Configured.configuredInfiniteTailMajorant start
absoluteDefectPartialBelowInfiniteMajorant dataSet start count observable =
  ℚP.≤-trans
    (absoluteDefectPartialBelowFiniteDyadicTail
      dataSet start count observable)
    (Sum.configuredFiniteDyadicTailBelowInfiniteMajorant start count)

------------------------------------------------------------------------
-- Exact physical telescoping + absolute defect summation -> Cauchy modulus.
------------------------------------------------------------------------

expectationDifferenceBelowFiniteDyadicTail :
  ∀ {Observable} →
  (dataSet : TypedContinuumDefectCauchyData Observable) →
  ∀ start count observable →
  ∣ expectation dataSet start observable
      - expectation dataSet (advance start count) observable ∣
  ≤ Configured.finiteDyadicTail start count
expectationDifferenceBelowFiniteDyadicTail dataSet start count observable =
  subst
    (λ difference →
      ∣ difference ∣ ≤ Configured.finiteDyadicTail start count)
    (sym
      (telescopingExpectationDifferenceExact
        dataSet start count observable))
    (absoluteDefectPartialBelowFiniteDyadicTail
      dataSet start count observable)

expectationCauchyModulus :
  ∀ {Observable} →
  (dataSet : TypedContinuumDefectCauchyData Observable) →
  ∀ start count observable →
  ∣ expectation dataSet start observable
      - expectation dataSet (advance start count) observable ∣
  ≤ Configured.configuredInfiniteTailMajorant start
expectationCauchyModulus dataSet start count observable =
  ℚP.≤-trans
    (expectationDifferenceBelowFiniteDyadicTail
      dataSet start count observable)
    (Sum.configuredFiniteDyadicTailBelowInfiniteMajorant start count)

------------------------------------------------------------------------
-- Canonical proposition exported to legacy/topology consumers.
------------------------------------------------------------------------

ExpectationHasConfiguredCauchyModulus :
  ∀ {Observable} →
  TypedContinuumDefectCauchyData Observable →
  Observable → Set
ExpectationHasConfiguredCauchyModulus dataSet observable =
  ∀ start count →
  ∣ expectation dataSet start observable
      - expectation dataSet (advance start count) observable ∣
  ≤ Configured.configuredInfiniteTailMajorant start

expectationHasConfiguredCauchyModulus :
  ∀ {Observable} →
  (dataSet : TypedContinuumDefectCauchyData Observable) →
  ∀ observable →
  ExpectationHasConfiguredCauchyModulus dataSet observable
expectationHasConfiguredCauchyModulus dataSet observable =
  λ start count →
    expectationCauchyModulus dataSet start count observable

------------------------------------------------------------------------
-- Completion-side scalar realization.
--
-- The configured tail is exactly the next canonical dyadic error.  Therefore
-- the tail theorem gives a genuine FastCauchyReal representative without
-- asserting convergence inside ℚ.
------------------------------------------------------------------------

powHalfIsCanonicalDyadic : ∀ depth →
  Tail.powHalf depth ≡ Metric.dyadicQ depth
powHalfIsCanonicalDyadic zero = refl
powHalfIsCanonicalDyadic (suc depth)
  rewrite powHalfIsCanonicalDyadic depth =
  refl

configuredInfiniteTailIsNextDyadic : ∀ depth →
  Configured.configuredInfiniteTailMajorant depth
  ≡ Metric.dyadicQ (suc depth)
configuredInfiniteTailIsNextDyadic depth
  rewrite powHalfIsCanonicalDyadic depth =
  refl

configuredInfiniteTailBelowCurrentDyadic : ∀ depth →
  Configured.configuredInfiniteTailMajorant depth
  ≤ Metric.dyadicQ depth
configuredInfiniteTailBelowCurrentDyadic depth =
  subst
    (λ lower → lower ≤ Metric.dyadicQ depth)
    (sym (configuredInfiniteTailIsNextDyadic depth))
    (Metric.dyadicOneStep depth)

expectationPairFastCauchy :
  ∀ {Observable} →
  (dataSet : TypedContinuumDefectCauchyData Observable) →
  (observable : Observable) →
  ∀ m n →
  ∣ expectation dataSet m observable
      - expectation dataSet n observable ∣
  ≤ Metric.dyadicQ m + Metric.dyadicQ n
expectationPairFastCauchy dataSet observable m n =
  let
    common : Nat
    common = m + n

    mToCommon :
      ∣ expectation dataSet m observable
          - expectation dataSet common observable ∣
      ≤ Configured.configuredInfiniteTailMajorant m
    mToCommon =
      expectationCauchyModulus dataSet m n observable

    nToCommonRaw :
      ∣ expectation dataSet n observable
          - expectation dataSet (n + m) observable ∣
      ≤ Configured.configuredInfiniteTailMajorant n
    nToCommonRaw =
      expectationCauchyModulus dataSet n m observable

    nToCommon :
      ∣ expectation dataSet n observable
          - expectation dataSet common observable ∣
      ≤ Configured.configuredInfiniteTailMajorant n
    nToCommon =
      subst
        (λ endpoint →
          ∣ expectation dataSet n observable
              - expectation dataSet endpoint observable ∣
          ≤ Configured.configuredInfiniteTailMajorant n)
        (+-comm n m)
        nToCommonRaw

    commonToN :
      ∣ expectation dataSet common observable
          - expectation dataSet n observable ∣
      ≤ Configured.configuredInfiniteTailMajorant n
    commonToN =
      subst
        (λ magnitude →
          magnitude ≤ Configured.configuredInfiniteTailMajorant n)
        (Metric.absDifferenceSymmetry
          (expectation dataSet n observable)
          (expectation dataSet common observable))
        nToCommon

    triangle :
      ∣ expectation dataSet m observable
          - expectation dataSet n observable ∣
      ≤
        ∣ expectation dataSet m observable
            - expectation dataSet common observable ∣
        +
        ∣ expectation dataSet common observable
            - expectation dataSet n observable ∣
    triangle =
      Metric.absDifferenceTriangle
        (expectation dataSet m observable)
        (expectation dataSet common observable)
        (expectation dataSet n observable)

    tailBound :
      ∣ expectation dataSet m observable
          - expectation dataSet n observable ∣
      ≤ Configured.configuredInfiniteTailMajorant m
        + Configured.configuredInfiniteTailMajorant n
    tailBound =
      ℚP.≤-trans
        triangle
        (ℚP.+-mono-≤ mToCommon commonToN)
  in
  ℚP.≤-trans
    tailBound
    (ℚP.+-mono-≤
      (configuredInfiniteTailBelowCurrentDyadic m)
      (configuredInfiniteTailBelowCurrentDyadic n))

expectationFastCauchyReal :
  ∀ {Observable} →
  TypedContinuumDefectCauchyData Observable →
  Observable →
  Fast.FastCauchyReal Metric.canonicalRationalMetricAuthority
expectationFastCauchyReal dataSet observable = record
  { approximate = λ depth → expectation dataSet depth observable
  ; fastCauchy = expectationPairFastCauchy dataSet observable
  }

typedExpectationFastRealCompilerLevel : ProofLevel
typedExpectationFastRealCompilerLevel = machineChecked

typedAbsoluteDefectSummationLevel : ProofLevel
typedAbsoluteDefectSummationLevel = machineChecked

typedTelescopingToCauchyCompilerLevel : ProofLevel
typedTelescopingToCauchyCompilerLevel = machineChecked

physicalAbsoluteOneStepDefectLevel : ProofLevel
physicalAbsoluteOneStepDefectLevel = conditional

physicalTypedTelescopingIdentityLevel : ProofLevel
physicalTypedTelescopingIdentityLevel = conditional

-- Deliberately separate: a Cauchy sequence of rationals need not converge to
-- a rational.  The completion / continuum-measure realization is a downstream
-- attachment, not a consequence in the rational carrier itself.
completionOrTopologyRealizationAfterCauchyLevel : ProofLevel
completionOrTopologyRealizationAfterCauchyLevel = conditional
