module DASHI.Physics.YangMills.YMClayE1OriginalSUNFiniteCylinderLawsExact where

------------------------------------------------------------------------
-- E1: finite normalized state laws of the ACTUAL variable-size SU(N)
-- Wilson/Haar family, reusing the existing normalized physical numerator
-- algebra AT EACH distinct cutoff carrier.
--
-- The only finite-source inputs below are actual integration laws and
-- original partition nonvanishing. There are NO independent finite
-- normalization/linearity/positivity assumptions.
--
-- This is finite mathematics. It does not assert a physical continuum
-- limit, clustering, spectral gap, noncollapse, or all compact simple G.
-- The real arithmetic is the repository's explicit non-safe axiom socket.
------------------------------------------------------------------------

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.List.Base using (List)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Data.Unit using (⊤; tt)
open import Data.Nat.Base using (_≤_; _+_; _∸_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans; subst)
import Data.Nat.Properties as ℕP using (+-suc; +-comm; +-identityʳ; m∸n+n≡m; ≤-refl)
open import DASHI.Foundations.RealAnalysisAxioms
  using (ℝ; 0ℝ; 1ℝ; _+ℝ_; _-ℝ_; _*ℝ_; absℝ; _≤ℝ_; _<ℝ_; *-comm;
         absZero; subSelf; strictToNonnegative; ≤ℝ-refl; ≤ℝ-trans;
         absAddSubadditive; absSubadditive; absNeg; negℝ-sub;
         subAddCancelMiddle; +-mono-≤; *-distribʳ-+; mulOneʳ)

import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.CompactLieGroupCore as Core
import DASHI.Physics.YangMills.CompactLieLatticeGauge as Gauge
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceGaugeExact as Trace
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Haar
import DASHI.Physics.YangMills.YMClayFiniteProductHaarOrderedAlgebraExact as Ordered
import DASHI.Physics.YangMills.YMClaySUNProductHaarGaugeFromOneLinkExact as Bilateral
import DASHI.Physics.YangMills.YMClayOriginalWilsonFiniteTwoSourceJetExact as Original
import DASHI.Physics.YangMills.YMClaySUNVariablePhysicalCutoffFamilyExact as Family
import DASHI.Physics.YangMills.YMClayStrictPositiveRealExponentialCoreExact as CoreExp
import DASHI.Physics.Foundations.CMP119AntigravityRealGibbsDensityPositiveExact as Exp
import DASHI.Physics.YangMills.YMClayE1OriginalSUNDependentCylinderExact as Native
import DASHI.Physics.YangMills.YMClaySUNVariablePeriodicGibbsGaugeExact as Variable
import DASHI.Physics.YangMills.BalabanClayGate4LiteralPeriodicPlaquetteWitnessExact as Plaquette
import DASHI.Physics.YangMills.YMClayE1VariableCutoffCylinderLimitExact as E1
import DASHI.Physics.YangMills.YMClayOriginalVariableWilsonCovarianceSourceExact as OriginalWilson
import DASHI.Physics.YangMills.YangMillsClayPinnedPhysicalCarriersExact as Physical
import DASHI.Physics.YangMills.YangMillsPhysicalFiniteMeasureCylinderAlgebraExact as Finite
import DASHI.Physics.YangMills.YangMillsFinitePhysicalMeasureLimitExact as Limit
import DASHI.Physics.YangMills.YMClayOriginalWilsonContinuousA2BridgeExact as A2
import DASHI.Physics.YangMills.BalabanRealSequenceLimitByVanishingErrorExact as Seq
import DASHI.Physics.YangMills.BalabanCanonicalRealLimitAlgebraExact as RealLimit
import DASHI.Physics.YangMills.BalabanNormalizedExpectationConvergenceExact as Quotient
import DASHI.Physics.YangMills.BalabanNormalizedCylinderExpectationLimitExact as Division
import DASHI.Physics.YangMills.BalabanScalarCylinderExpectationLimitExact as SharedCylinder
import DASHI.Physics.YangMills.BalabanClayT5PhysicalMeasureGramContinuityExact as Gram
import DASHI.Physics.YangMills.BalabanClayT5OSGramTopologyExact as OS

module GroupSelectedFinite
    {Carrier : Set}
    (groupHere : Core.Group Carrier)
    (value : Carrier → ℝ)
    (classValue : Gauge.ClassFunction groupHere value)
    (exponential : Exp.StrictPositiveRealExponential)
    (beta : Nat → ℝ)
    (oneLink : Haar.OneLinkProductHaar Carrier)
    (bilateral : Bilateral.OneLinkGroupBilateralHaar groupHere oneLink)
    (algebra : SharedCylinder.ScalarCylinderLimitAlgebra ℝ)
    (quotient : Quotient.RealQuotientConvergenceAuthority
      (SharedCylinder.Converges algebra))
    (division : Division.RealDivisionAlgebra algebra quotient)
  where

  coreExponential : CoreExp.StrictPositiveRealExponential
  coreExponential = record
    { expReal = Exp.expReal exponential
    ; expPositive = Exp.expPositive exponential
    }

  nativeMeasure :
    (n : Nat) →
    Physical.PhysicalFiniteYMMeasure
      (Native.GroupCylinder.ActualLinks groupHere value classValue exponential beta oneLink
        bilateral (Quotient.divide quotient) n) ℝ
  nativeMeasure = Native.GroupCylinder.actualOriginalWilsonMeasureAt
    groupHere value classValue exponential beta oneLink bilateral
    (Quotient.divide quotient)

  nativeExpectation :
    (n : Nat) →
    Native.GroupCylinder.Cylinder groupHere value classValue exponential beta oneLink
      bilateral (Quotient.divide quotient) → ℝ
  nativeExpectation = Native.GroupCylinder.actualOriginalWilsonCylinderExpectation
    groupHere value classValue exponential beta oneLink bilateral
    (Quotient.divide quotient)

  record ActualNativeFiniteIntegration : Set₁ where
    field
      integrals : ∀ n →
        Finite.PhysicalFiniteMeasureIntegrationLaws
          (nativeMeasure n)

      nonzero : ∀ n →
        Quotient.Nonzero quotient
          (Physical.partitionFunction (nativeMeasure n))

  open ActualNativeFiniteIntegration public

  constructActualNativeFiniteIntegration :
    (ordered : Ordered.OneLinkOrderedHaarAlgebra oneLink) →
    (strictToWeak : ∀ {value} → 0ℝ <ℝ value → 0ℝ ≤ℝ value) →
    (strict : Ordered.OneLinkStrictlyPositiveIntegration oneLink) →
    (strictToNonzero : ∀ value → 0ℝ <ℝ value → Quotient.Nonzero quotient value) →
    ActualNativeFiniteIntegration
  constructActualNativeFiniteIntegration ordered strictToWeak strict strictToNonzero =
    record
      { integrals = λ n →
          Original.GroupJet.originalWilsonFiniteIntegrationLaws
            groupHere value classValue exponential beta oneLink bilateral
            (Quotient.divide quotient) ordered strictToWeak n
      ; nonzero = λ n →
          strictToNonzero
            (Physical.partitionFunction (nativeMeasure n))
            (Family.GroupFamily.physicalFinitePartitionPositive
              groupHere value classValue coreExponential beta oneLink bilateral
              (Quotient.divide quotient) strict n)
      }

  -- The finite laws use the actual varying-cutoff measure directly.
  -- No constant-family total limit or continuum quotient theorem is used.
  nativeExpectationZero :
    (source : ActualNativeFiniteIntegration) →
    ∀ n →
    nativeExpectation n
      (Native.GroupCylinder.zeroCylinder groupHere value classValue exponential beta oneLink
        bilateral (Quotient.divide quotient))
    ≡ 0ℝ
  nativeExpectationZero source n =
    Limit.singlePhysicalFiniteExpectationZero division
      (nativeMeasure n) (integrals source n) (nonzero source n)

  nativeExpectationOne :
    (source : ActualNativeFiniteIntegration) →
    ∀ n →
    nativeExpectation n
      (Native.GroupCylinder.oneCylinder groupHere value classValue exponential beta oneLink
        bilateral (Quotient.divide quotient))
    ≡ 1ℝ
  nativeExpectationOne source n =
    Limit.singlePhysicalFiniteExpectationOne division
      (nativeMeasure n) (integrals source n) (nonzero source n)

  nativeExpectationAdd :
    (source : ActualNativeFiniteIntegration) →
    ∀ n left right →
    nativeExpectation n
      (Native.GroupCylinder.addCylinder groupHere value classValue exponential beta oneLink
        bilateral (Quotient.divide quotient) left right)
    ≡ nativeExpectation n left +ℝ nativeExpectation n right
  nativeExpectationAdd source n left right =
    Limit.singlePhysicalFiniteExpectationAdd division
      (nativeMeasure n) (integrals source n) (nonzero source n)
      (λ links → left n links) (λ links → right n links)

  nativeExpectationScale :
    (source : ActualNativeFiniteIntegration) →
    ∀ n scalar cylinder →
    nativeExpectation n
      (Native.GroupCylinder.scaleCylinder groupHere value classValue exponential beta oneLink
        bilateral (Quotient.divide quotient) scalar cylinder)
    ≡ scalar *ℝ nativeExpectation n cylinder
  nativeExpectationScale source n scalar cylinder =
    Limit.singlePhysicalFiniteExpectationScale division
      (nativeMeasure n) (integrals source n) (nonzero source n)
      scalar (λ links → cylinder n links)

  nativeExpectationPositive :
    (source : ActualNativeFiniteIntegration) →
    ∀ n cylinder →
    (∀ links → 0ℝ ≤ℝ cylinder n links) →
    0ℝ ≤ℝ nativeExpectation n cylinder
  nativeExpectationPositive source n cylinder positive =
    Limit.singlePhysicalFiniteExpectationPositive division
      (nativeMeasure n) (integrals source n) (nonzero source n)
      (λ links → cylinder n links) positive

  ----------------------------------------------------------------------
  -- ONE ORIGINAL SOURCE: finite integration laws plus the genuinely
  -- source-selected convergence witness are the ONLY inputs. The
  -- generic E1 carrier's five finite-state laws are calculated above.
  --
  -- This does not manufacture convergence or claim ordinary limits
  -- from an arbitrary function Nat -> Real -> Real.
  ----------------------------------------------------------------------


  -- Genuine sequential (epsilon--N) convergence in the selected real
  -- scalar carrier. Unlike the old `limit : (Nat -> Real) -> Real`
  -- boundary, this is NOT reflexively true for arbitrary cutoff words.
  PhysicalRealConverges : (Nat → ℝ) → ℝ → Set
  PhysicalRealConverges sequence target =
    ∀ epsilon → 0ℝ <ℝ epsilon →
      Σ Nat (λ threshold →
        ∀ n → threshold ≤ n →
          absℝ (sequence n -ℝ target) ≤ℝ epsilon)

  -- Constructive sequential Cauchy law with the harmless factor two kept
  -- explicit.  This is the exact conclusion supplied by a uniform vanishing
  -- telescoping tail; it still does not manufacture a limit.
  PhysicalRealCauchy : (Nat → ℝ) → Set
  PhysicalRealCauchy sequence =
    ∀ epsilon → 0ℝ <ℝ epsilon →
      Σ Nat (λ threshold →
        ∀ left right → threshold ≤ left → threshold ≤ right →
          absℝ (sequence left -ℝ sequence right)
            ≤ℝ (1ℝ +ℝ 1ℝ) *ℝ epsilon)

  -- DASHI finite telescoping on the actual real carrier.  This is the
  -- real-valued counterpart of the rational summable RG increment
  -- owner; no assertion of a rational-valued Wilson expectation.
  realCutoffAdvance : Nat → Nat → Nat
  realCutoffAdvance start zero = start
  realCutoffAdvance start (suc count) =
    realCutoffAdvance (suc start) count

  realCutoffTail : (Nat → ℝ) → Nat → Nat → ℝ
  realCutoffTail increment start zero = 0ℝ
  realCutoffTail increment start (suc count) =
    realCutoffTail increment (suc start) count +ℝ increment start

  realCutoffDifferenceBelowTail :
    (sequence increment : Nat → ℝ) →
    (∀ n → absℝ (sequence (suc n) -ℝ sequence n) ≤ℝ increment n) →
    ∀ start count →
    absℝ (sequence (realCutoffAdvance start count) -ℝ sequence start)
      ≤ℝ realCutoffTail increment start count
  realCutoffDifferenceBelowTail sequence increment step start zero =
    subst (λ x → x ≤ℝ 0ℝ)
      (sym (trans (cong absℝ (subSelf (sequence start))) absZero))
      ≤ℝ-refl
  realCutoffDifferenceBelowTail sequence increment step start (suc count) =
    let
      a = sequence (realCutoffAdvance (suc start) count)
      b = sequence (suc start)
      d = sequence start
    in
    ≤ℝ-trans
      (subst (λ x → absℝ x ≤ℝ absℝ (a -ℝ b) +ℝ absℝ (b -ℝ d))
        (subAddCancelMiddle a b d)
        (absAddSubadditive (a -ℝ b) (b -ℝ d)))
      (+-mono-≤
        (realCutoffDifferenceBelowTail sequence increment step (suc start) count)
        (step start))

  realCutoffAdvanceIsAdd :
    ∀ start count → realCutoffAdvance start count ≡ start + count
  realCutoffAdvanceIsAdd start zero = sym (ℕP.+-identityʳ start)
  realCutoffAdvanceIsAdd start (suc count) =
    trans (realCutoffAdvanceIsAdd (suc start) count)
      (sym (ℕP.+-suc start count))

  realCutoffAdvanceWitness :
    ∀ start finish → start ≤ finish →
    realCutoffAdvance start (finish ∸ start) ≡ finish
  realCutoffAdvanceWitness start finish start≤finish =
    trans (realCutoffAdvanceIsAdd start (finish ∸ start))
      (trans (ℕP.+-comm start (finish ∸ start))
        (ℕP.m∸n+n≡m start≤finish))

  absDifferenceCommute :
    ∀ a b → absℝ (b -ℝ a) ≡ absℝ (a -ℝ b)
  absDifferenceCommute a b =
    trans (sym (cong absℝ (negℝ-sub a b))) (absNeg (a -ℝ b))

  twoTimes :
    ∀ a → (1ℝ +ℝ 1ℝ) *ℝ a ≡ a +ℝ a
  twoTimes a =
    trans (*-distribʳ-+ 1ℝ 1ℝ a)
      (cong₂ _+ℝ_
        (trans (*-comm 1ℝ a) (mulOneʳ a))
        (trans (*-comm 1ℝ a) (mulOneʳ a)))

  -- The E1 telescope yields a genuine constructive Cauchy sequence as soon
  -- as the adjacent real increments have a uniform vanishing cutoff tail.
  -- This is deliberately only the Cauchy half: no limit or completeness
  -- theorem is assumed here.
  physicalCauchyFromVanishingCutoffTail :
    (sequence increment : Nat → ℝ) →
    (∀ n → absℝ (sequence (suc n) -ℝ sequence n) ≤ℝ increment n) →
    (∀ epsilon → 0ℝ <ℝ epsilon →
      Σ Nat (λ threshold →
        ∀ start count → threshold ≤ start →
          realCutoffTail increment start count ≤ℝ epsilon)) →
    PhysicalRealCauchy sequence
  physicalCauchyFromVanishingCutoffTail sequence increment step tailVanishes
      epsilon positive
    with tailVanishes epsilon positive
  ... | threshold , tailBound =
    threshold , λ left right leftBeyond rightBeyond →
      let
        leftCount = left ∸ threshold
        rightCount = right ∸ threshold
        leftWitness =
          realCutoffAdvanceWitness threshold left leftBeyond
        rightWitness =
          realCutoffAdvanceWitness threshold right rightBeyond
        leftTail =
          subst
            (λ x → absℝ (sequence x -ℝ sequence threshold)
              ≤ℝ realCutoffTail increment threshold leftCount)
            leftWitness
            (realCutoffDifferenceBelowTail
              sequence increment step threshold leftCount)
        rightTail' =
          subst
            (λ x → absℝ (sequence x -ℝ sequence threshold)
              ≤ℝ realCutoffTail increment threshold rightCount)
            rightWitness
            (realCutoffDifferenceBelowTail
              sequence increment step threshold rightCount)
        rightTail =
          subst
            (λ x → x ≤ℝ realCutoffTail increment threshold rightCount)
            (absDifferenceCommute (sequence threshold) (sequence right))
            rightTail'
        triangle =
          ≤ℝ-trans
            (subst
              (λ x → absℝ x
                ≤ℝ absℝ (sequence left -ℝ sequence threshold)
                  +ℝ absℝ (sequence threshold -ℝ sequence right))
              (subAddCancelMiddle
                (sequence left) (sequence threshold) (sequence right))
              (absAddSubadditive
                (sequence left -ℝ sequence threshold)
                (sequence threshold -ℝ sequence right)))
            (+-mono-≤ leftTail rightTail)
        tailsBounded =
          +-mono-≤
            (tailBound threshold leftCount ℕP.≤-refl)
            (tailBound threshold rightCount ℕP.≤-refl)
        factorTwo =
          subst
            (λ x → realCutoffTail increment threshold leftCount
              +ℝ realCutoffTail increment threshold rightCount ≤ℝ x)
            (sym (twoTimes epsilon))
            tailsBounded
      in
      ≤ℝ-trans triangle factorTwo

  physicalConstantConverges :
    ∀ value → PhysicalRealConverges (λ _ → value) value
  physicalConstantConverges value epsilon positive =
    zero , λ n _ →
      subst (λ x → x ≤ℝ epsilon)
        (sym (trans (cong absℝ (subSelf value)) absZero))
        (strictToNonnegative positive)

  physicalConvergenceCongruent :
    ∀ first second target →
    (∀ n → first n ≡ second n) →
    PhysicalRealConverges second target →
    PhysicalRealConverges first target
  physicalConvergenceCongruent first second target same converges epsilon positive
    with converges epsilon positive
  ... | threshold , bound =
    threshold , λ n beyond →
      subst (λ x → absℝ (x -ℝ target) ≤ℝ epsilon)
        (sym (same n)) (bound n beyond)

  -- These are STANDARD physical-real topology theorems, not Yang--Mills
  -- convergence evidence. They must be instantiated by an actual real
  -- analysis development (rather than a postulated all-sequence lim).
  record PhysicalRealSequentialConvergenceLaws : Set₁ where
    field
      convergenceUnique :
        ∀ sequence left right →
        PhysicalRealConverges sequence left →
        PhysicalRealConverges sequence right →
        left ≡ right

      constantConverges :
        ∀ value →
        PhysicalRealConverges (λ _ → value) value

      addConverges :
        ∀ left right leftLimit rightLimit →
        PhysicalRealConverges left leftLimit →
        PhysicalRealConverges right rightLimit →
        PhysicalRealConverges
          (λ n → left n +ℝ right n)
          (leftLimit +ℝ rightLimit)

      multiplyConstantConverges :
        ∀ scalar sequence target →
        PhysicalRealConverges sequence target →
        PhysicalRealConverges
          (λ n → scalar *ℝ sequence n)
          (scalar *ℝ target)

      nonnegativeClosed :
        ∀ sequence target →
        PhysicalRealConverges sequence target →
        (∀ n → 0ℝ ≤ℝ sequence n) →
        0ℝ ≤ℝ target

      convergenceCongruent :
        ∀ first second target →
        (∀ n → first n ≡ second n) →
        PhysicalRealConverges second target →
        PhysicalRealConverges first target

  open PhysicalRealSequentialConvergenceLaws public

  realSelectedScalarLaws :
    PhysicalRealSequentialConvergenceLaws →
    E1.SelectedScalarConvergence ℝ
  realSelectedScalarLaws topology = record
    { zero = 0ℝ
    ; one = 1ℝ
    ; add = _+ℝ_
    ; multiply = _*ℝ_
    ; Nonnegative =
        λ value → 0ℝ ≤ℝ value
    ; Converges =
        PhysicalRealConverges
    ; convergenceUnique =
        convergenceUnique topology
    ; constantConverges =
        constantConverges topology
    ; addConverges =
        addConverges topology
    ; multiplyConstantConverges =
        multiplyConstantConverges topology
    ; nonnegativeClosed =
        nonnegativeClosed topology
    ; convergenceCongruent =
        convergenceCongruent topology
    }

  ----------------------------------------------------------------------
  -- Genuine continuum observable selection: never quantify convergence
  -- over ALL arbitrary n-dependent sections! The latter includes
  -- alternating constants and need not converge.
  --
  -- This chosen algebra carries literal realizations and their
  -- pointwise finite algebra laws. No independent expectation is added.
  ----------------------------------------------------------------------

  record SelectedNativeCylinderAlgebra : Set₁ where
    field
      Observable : Set
      selectedSection : Observable →
        Native.GroupCylinder.Cylinder groupHere value classValue exponential beta oneLink
          bilateral (Quotient.divide quotient)

      zeroObservable oneObservable : Observable
      addObservable : Observable → Observable → Observable
      scalarObservable : ℝ → Observable → Observable

      zeroMeaning :
        ∀ n links →
        selectedSection zeroObservable n links ≡ 0ℝ

      oneMeaning :
        ∀ n links →
        selectedSection oneObservable n links ≡ 1ℝ

      addMeaning :
        ∀ n left right links →
        selectedSection (addObservable left right) n links
        ≡ selectedSection left n links +ℝ selectedSection right n links

      scalarMeaning :
        ∀ n scalar observable links →
        selectedSection (scalarObservable scalar observable) n links
        ≡ scalar *ℝ selectedSection observable n links

      Nonnegative : Observable → Set
      nonnegativeMeaning :
        ∀ observable →
        Nonnegative observable →
        ∀ n links → 0ℝ ≤ℝ selectedSection observable n links

      -- This is the actual gauge action on each original n-dependent
      -- Wilson link carrier, not a new abstract gauge-invariance token.
      gaugeInvariantSelection :
        ∀ observable →
        OriginalWilson.GroupCovariance.OriginalGaugeInvariantSection
          groupHere value classValue exponential beta oneLink bilateral
          (Quotient.divide quotient)
          (selectedSection observable)

  open SelectedNativeCylinderAlgebra public

  selectedRealization :
    (selection : SelectedNativeCylinderAlgebra) →
    E1.CylinderRealization
      (Native.GroupCylinder.ActualLinks groupHere value classValue exponential beta oneLink
        bilateral (Quotient.divide quotient))
      (Observable selection) ℝ
  selectedRealization selection = record
    { realization =
        λ n observable → selectedSection selection observable n
    ; zeroObservable = zeroObservable selection
    ; oneObservable = oneObservable selection
    ; addObservable = addObservable selection
    ; scalarObservable = scalarObservable selection
    }

  nativeExpectationExtensional :
    (n : Nat)
    (left right :
      Native.GroupCylinder.Cylinder groupHere value classValue exponential beta oneLink
        bilateral (Quotient.divide quotient)) →
    (∀ links → left n links ≡ right n links) →
    nativeExpectation n left ≡ nativeExpectation n right
  nativeExpectationExtensional n left right same =
    OriginalWilson.GroupCovariance.originalWilsonExpectationExtensional
      groupHere value classValue exponential beta oneLink bilateral
      (Quotient.divide quotient)
      n (left n) (right n) same

  nativeSelectedExpectationZero :
    (finite : ActualNativeFiniteIntegration)
    (selection : SelectedNativeCylinderAlgebra) →
    ∀ n →
    nativeExpectation n (selectedSection selection (zeroObservable selection))
      ≡ 0ℝ
  nativeSelectedExpectationZero finite selection n =
    trans
      (nativeExpectationExtensional n
        (selectedSection selection (zeroObservable selection))
        (Native.GroupCylinder.zeroCylinder groupHere value classValue exponential beta oneLink
          bilateral (Quotient.divide quotient))
        (zeroMeaning selection n))
      (nativeExpectationZero finite n)

  nativeSelectedExpectationOne :
    (finite : ActualNativeFiniteIntegration)
    (selection : SelectedNativeCylinderAlgebra) →
    ∀ n →
    nativeExpectation n (selectedSection selection (oneObservable selection))
      ≡ 1ℝ
  nativeSelectedExpectationOne finite selection n =
    trans
      (nativeExpectationExtensional n
        (selectedSection selection (oneObservable selection))
        (Native.GroupCylinder.oneCylinder groupHere value classValue exponential beta oneLink
          bilateral (Quotient.divide quotient))
        (oneMeaning selection n))
      (nativeExpectationOne finite n)

  nativeSelectedExpectationAdd :
    (finite : ActualNativeFiniteIntegration)
    (selection : SelectedNativeCylinderAlgebra) →
    ∀ n left right →
    nativeExpectation n
      (selectedSection selection (addObservable selection left right))
    ≡
    nativeExpectation n (selectedSection selection left)
      +ℝ nativeExpectation n (selectedSection selection right)
  nativeSelectedExpectationAdd finite selection n left right =
    trans
      (nativeExpectationExtensional n
        (selectedSection selection (addObservable selection left right))
        (λ cutoff links →
          selectedSection selection left cutoff links
            +ℝ selectedSection selection right cutoff links)
        (addMeaning selection n left right))
      (nativeExpectationAdd finite n
        (selectedSection selection left)
        (selectedSection selection right))

  nativeSelectedExpectationScale :
    (finite : ActualNativeFiniteIntegration)
    (selection : SelectedNativeCylinderAlgebra) →
    ∀ n scalar observable →
    nativeExpectation n
      (selectedSection selection
        (scalarObservable selection scalar observable))
    ≡
    scalar *ℝ nativeExpectation n
      (selectedSection selection observable)
  nativeSelectedExpectationScale finite selection n scalar observable =
    trans
      (nativeExpectationExtensional n
        (selectedSection selection
          (scalarObservable selection scalar observable))
        (λ cutoff links →
          scalar *ℝ selectedSection selection observable cutoff links)
        (scalarMeaning selection n scalar observable))
      (nativeExpectationScale finite n scalar
        (selectedSection selection observable))

  record ActualSelectedOriginalSUNConvergence
      (finite : ActualNativeFiniteIntegration)
      (selection : SelectedNativeCylinderAlgebra) : Set₁ where
    field
      continuumExpectation : Observable selection → ℝ

      originalWilsonCylinderConverges :
        ∀ observable →
        PhysicalRealConverges
          (λ n → nativeExpectation n
            (selectedSection selection observable))
          (continuumExpectation observable)

  open ActualSelectedOriginalSUNConvergence public

  -- A faithful, physically selectable original E1 source:
  -- actual native finite Wilson measures; derived finite scalar laws;
  -- proof-bearing gauge-invariant selected cylinder representation;
  -- one explicit selected physical convergence theorem.
  nativeSUNAsDependentE1Source :
    (finite : ActualNativeFiniteIntegration)
    (selection : SelectedNativeCylinderAlgebra)
    (topology : PhysicalRealSequentialConvergenceLaws)
    (selected : ActualSelectedOriginalSUNConvergence finite selection) →
    E1.ActualVariableCutoffCylinderFamily
      (Native.GroupCylinder.ActualLinks groupHere value classValue exponential beta oneLink
        bilateral (Quotient.divide quotient))
      (λ n → Physical.PhysicalFiniteYMMeasure
        (Native.GroupCylinder.ActualLinks groupHere value classValue exponential beta oneLink
          bilateral (Quotient.divide quotient) n) ℝ)
      (Observable selection)
      ℝ
      (selectedRealization selection)
      (realSelectedScalarLaws topology)
  nativeSUNAsDependentE1Source finite selection topology selected = record
    { finitePhysicalMeasure =
        nativeMeasure
    -- Historical compatibility only: this total source cannot be physical Haar.
    ; Admitted = λ _ _ _ → ⊤
    ; originalNormalizedExpectation =
        λ n measure test _ → Physical.normalizedExpectation measure test
    ; selectedAdmission = λ _ _ → tt
    ; finiteExpectation =
        λ n observable →
          nativeExpectation n (selectedSection selection observable)
    ; finiteExpectationIsOriginalWilson =
        λ n observable → refl
    ; finiteZero =
        nativeSelectedExpectationZero finite selection
    ; finiteOne =
        nativeSelectedExpectationOne finite selection
    ; finiteAdd =
        nativeSelectedExpectationAdd finite selection
    ; finiteScale =
        nativeSelectedExpectationScale finite selection
    ; PositiveCylinder =
        Nonnegative selection
    ; finitePositive =
        λ n observable positive →
          nativeExpectationPositive finite n
            (selectedSection selection observable)
            (nonnegativeMeaning selection observable positive n)
    ; continuumExpectation =
        continuumExpectation selected
    ; originalWilsonConverges =
        originalWilsonCylinderConverges selected
    }

  ------------------------------------------------------------------------
  -- Native E1 source into the existing shared continuum consumers.
  -- The selected producer itself has no legacy total-limit parameter.
  ------------------------------------------------------------------------

  nativeSelectedSharedCylinderData :
    (finite : ActualNativeFiniteIntegration)
    (selection : SelectedNativeCylinderAlgebra)
    (topology : PhysicalRealSequentialConvergenceLaws)
    (selected : ActualSelectedOriginalSUNConvergence finite selection) →
    SharedCylinder.ScalarCylinderExpectationLimitData
      (Observable selection) ℝ
      (E1.selectedAsSharedCylinderAlgebra
        (realSelectedScalarLaws topology) _≤ℝ_
        (λ value proof → proof) (λ value proof → proof))
  nativeSelectedSharedCylinderData finite selection topology selected =
    E1.variableCutoffAsSharedCylinderData
      (nativeSUNAsDependentE1Source finite selection topology selected)
      _≤ℝ_ (λ value proof → proof) (λ value proof → proof)

  nativeSelectedSharedGramLimit :
    (finite : ActualNativeFiniteIntegration)
    (selection : SelectedNativeCylinderAlgebra)
    (topology : PhysicalRealSequentialConvergenceLaws)
    (selected : ActualSelectedOriginalSUNConvergence finite selection)
    (reflect : Observable selection → Observable selection)
    (product : Observable selection → Observable selection → Observable selection)
    (TestFamily : Set)
    (decode : TestFamily → Gram.PhysicalOSFiniteTestFamily
      (Observable selection) ℝ) →
    let source = nativeSUNAsDependentE1Source finite selection topology selected
    in
    (∀ n family → 0ℝ ≤ℝ
      Gram.physicalReflectedGramQuadraticForm
        (E1.selectedGramOperations source (λ value → value) reflect product)
        (E1.finiteExpectation source n) (decode family)) →
    OS.OSGramLimitData (Observable selection → ℝ) TestFamily ℝ
  nativeSelectedSharedGramLimit finite selection topology selected
      reflect product TestFamily decode finiteRP =
    E1.selectedVariableCutoffOSGramLimit
      (nativeSUNAsDependentE1Source finite selection topology selected)
      (λ value → value) reflect product TestFamily decode finiteRP

  -- These are identity witnesses for the actual native finite and continuum
  -- expectation functionals. They are NOT convergence witnesses; the latter
  -- come from originalWilsonCylinderConverges, not reflexivity.
  nativeSelectedSharedFiniteIsOriginal :
    (finite : ActualNativeFiniteIntegration)
    (selection : SelectedNativeCylinderAlgebra)
    (topology : PhysicalRealSequentialConvergenceLaws)
    (selected : ActualSelectedOriginalSUNConvergence finite selection) →
    ∀ n observable →
    SharedCylinder.finiteExpectation
      (nativeSelectedSharedCylinderData finite selection topology selected)
      n observable ≡ nativeExpectation n (selectedSection selection observable)
  nativeSelectedSharedFiniteIsOriginal finite selection topology selected n observable =
    refl

  nativeSelectedSharedContinuumIsSelected :
    (finite : ActualNativeFiniteIntegration)
    (selection : SelectedNativeCylinderAlgebra)
    (topology : PhysicalRealSequentialConvergenceLaws)
    (selected : ActualSelectedOriginalSUNConvergence finite selection) →
    ∀ observable →
    SharedCylinder.limitExpectation
      (nativeSelectedSharedCylinderData finite selection topology selected)
      observable ≡ continuumExpectation selected observable
  nativeSelectedSharedContinuumIsSelected finite selection topology selected observable =
    refl



-- Original matrix-specific observables and A2 adapters remain specialized.
module SelectedFinite
    {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (exponential : Exp.StrictPositiveRealExponential)
    (beta : Nat → ℝ)
    (oneLink : Haar.OneLinkProductHaar (SUN.SUNMatrixElement theory))
    (bilateral : Bilateral.OneLinkSUNBilateralHaar theory oneLink)
    (algebra : SharedCylinder.ScalarCylinderLimitAlgebra ℝ)
    (quotient : Quotient.RealQuotientConvergenceAuthority
      (SharedCylinder.Converges algebra))
    (division : Division.RealDivisionAlgebra algebra quotient)
  where

  open GroupSelectedFinite (SUN.sunMatrixGroup theory)
    (Trace.matrixWilsonValue traceData) (Trace.sunTraceClass traceData)
    exponential beta oneLink (Bilateral.sunAsGroupBilateral theory oneLink bilateral)
    algebra quotient division public

  ----------------------------------------------------------------------
  -- A CONCRETE NONEMPTY SELECTED ALGEBRA from the actual original
  -- gauge-invariant local plaquette trace at the canonical origin.
  -- No arbitrary new physical observable carrier: the syntax evaluates
  -- at EVERY n to the genuine original Wilson link configuration.
  --
  -- Warning: this plaquette is microscopic; a fixed physical-size
  -- local continuum observable and its UV renormalization remain E1.
  ----------------------------------------------------------------------

  data OriginWilsonPolynomial : Set where
    zeroP oneP plaquetteP : OriginWilsonPolynomial
    addP multiplyP :
      OriginWilsonPolynomial → OriginWilsonPolynomial →
      OriginWilsonPolynomial
    scaleP : ℝ → OriginWilsonPolynomial → OriginWilsonPolynomial

  evalOriginWilsonPolynomial :
    OriginWilsonPolynomial →
    Native.Cylinder theory traceData exponential beta oneLink
      bilateral (Quotient.divide quotient)
  evalOriginWilsonPolynomial zeroP =
    OriginalWilson.originalZeroCylinderSection
      theory traceData exponential beta oneLink bilateral
      (Quotient.divide quotient)
  evalOriginWilsonPolynomial oneP =
    OriginalWilson.originalUnitCylinderSection
      theory traceData exponential beta oneLink bilateral
      (Quotient.divide quotient)
  evalOriginWilsonPolynomial plaquetteP =
    OriginalWilson.originalLocalPlaquetteTraceSection
      theory traceData exponential beta oneLink bilateral
      (Quotient.divide quotient)
  evalOriginWilsonPolynomial (addP left right) n links =
    evalOriginWilsonPolynomial left n links
      +ℝ evalOriginWilsonPolynomial right n links
  evalOriginWilsonPolynomial (multiplyP left right) n links =
    evalOriginWilsonPolynomial left n links
      *ℝ evalOriginWilsonPolynomial right n links
  evalOriginWilsonPolynomial (scaleP scalar expr) n links =
    scalar *ℝ evalOriginWilsonPolynomial expr n links

  originPolynomialGaugeInvariant :
    (expr : OriginWilsonPolynomial) →
    OriginalWilson.OriginalGaugeInvariantSection
      theory traceData exponential beta oneLink bilateral
      (Quotient.divide quotient)
      (evalOriginWilsonPolynomial expr)
  originPolynomialGaugeInvariant zeroP =
    OriginalWilson.originalGaugeInvariantZeroCylinder
      theory traceData exponential beta oneLink bilateral
      (Quotient.divide quotient)
  originPolynomialGaugeInvariant oneP =
    OriginalWilson.originalGaugeInvariantUnitCylinder
      theory traceData exponential beta oneLink bilateral
      (Quotient.divide quotient)
  originPolynomialGaugeInvariant plaquetteP =
    OriginalWilson.originalLocalPlaquetteTraceIsGaugeInvariantSection
      theory traceData exponential beta oneLink bilateral
      (Quotient.divide quotient)
  originPolynomialGaugeInvariant (addP left right) =
    OriginalWilson.originalGaugeInvariantSectionAdd
      theory traceData exponential beta oneLink bilateral
      (Quotient.divide quotient)
      (evalOriginWilsonPolynomial left)
      (evalOriginWilsonPolynomial right)
      (originPolynomialGaugeInvariant left)
      (originPolynomialGaugeInvariant right)
  originPolynomialGaugeInvariant (multiplyP left right) =
    OriginalWilson.originalGaugeInvariantSectionProduct
      theory traceData exponential beta oneLink bilateral
      (Quotient.divide quotient)
      (evalOriginWilsonPolynomial left)
      (evalOriginWilsonPolynomial right)
      (originPolynomialGaugeInvariant left)
      (originPolynomialGaugeInvariant right)
  originPolynomialGaugeInvariant (scaleP scalar expr) =
    OriginalWilson.originalGaugeInvariantSectionScale
      theory traceData exponential beta oneLink bilateral
      (Quotient.divide quotient)
      scalar (evalOriginWilsonPolynomial expr)
      (originPolynomialGaugeInvariant expr)

  originWilsonPolynomialSelectedAlgebra :
    SelectedNativeCylinderAlgebra
  originWilsonPolynomialSelectedAlgebra = record
    { Observable = OriginWilsonPolynomial
    ; selectedSection =
        evalOriginWilsonPolynomial
    ; zeroObservable = zeroP
    ; oneObservable = oneP
    ; addObservable = addP
    ; scalarObservable = scaleP
    ; zeroMeaning =
        λ n links → refl
    ; oneMeaning =
        λ n links → refl
    ; addMeaning =
        λ n left right links → refl
    ; scalarMeaning =
        λ n scalar expr links → refl
    ; Nonnegative =
        λ expr → ∀ n links →
          0ℝ ≤ℝ evalOriginWilsonPolynomial expr n links
    ; nonnegativeMeaning =
        λ expr positive n links → positive n links
    ; gaugeInvariantSelection =
        originPolynomialGaugeInvariant
    }


  ------------------------------------------------------------------------
  -- A2 source-first finite-cutoff *real SU(N) Wilson* expectation adapter.
  --
  -- Unlike a new abstract ContinuousExpectationAlgebra parameter, this
  -- value is constructed from the existing native Wilson finite measure,
  -- its integration/partition laws, and the ORIGINAL Wilson extensionality
  -- proof.  No finite enumeration of continuous SU(N) is used.
  --
  -- This does NOT construct the genuine complex trace range/normalized
  -- physical deficit, the selected continuous clamp, true compact Borel
  -- Haar semantics or the P-CONT/P-MATCH/P-SMALL physical rates.
  ------------------------------------------------------------------------

  originalSUNFixedCutoffA2Expectation :
    (finite : ActualNativeFiniteIntegration)
    (arithmetic : A2.ContinuousWilsonArithmetic quotient)
    (n : Nat) →
    A2.ContinuousExpectationAlgebra
      (Native.ActualLinks theory traceData exponential beta oneLink
        bilateral (Quotient.divide quotient) n)
  originalSUNFixedCutoffA2Expectation finite arithmetic n =
    let
      measure = nativeMeasure n
      integration = integrals finite n
      partitionNZ = nonzero finite n
      E = Limit.singlePhysicalFiniteExpectation quotient measure
      addLaw = Limit.singlePhysicalFiniteExpectationAdd division measure integration partitionNZ
      scaleLaw = Limit.singlePhysicalFiniteExpectationScale division measure integration partitionNZ
      extLaw =
        OriginalWilson.originalWilsonExpectationExtensional
          theory traceData exponential beta oneLink bilateral
          (Quotient.divide quotient) n
    in record
      { E = E
      ; EZero =
          Limit.singlePhysicalFiniteExpectationZero division measure integration partitionNZ
      ; EOne =
          Limit.singlePhysicalFiniteExpectationOne division measure integration partitionNZ
      ; EAdd = addLaw
      ; EScale = scaleLaw
      ; EPositive =
          Limit.singlePhysicalFiniteExpectationPositive division measure integration partitionNZ
      ; EExt = extLaw
      ; ECenteredProduct =
          A2.ContinuousWilsonArithmetic.centeredProductExpectation
            arithmetic E addLaw scaleLaw extLaw
      }

  -- Important signed-order check: the new A2 pair covariance writes
  -- E(g)E(f); the native original Wilson definition writes E(f)E(g).
  -- Equality uses precisely the sourced real scalar commutativity, not
  -- any equality between physical effective and bare coarse laws.
  originalSUNFixedCutoffA2CovarianceIsOriginal :
    (finite : ActualNativeFiniteIntegration)
    (arithmetic : A2.ContinuousWilsonArithmetic quotient)
    (n : Nat)
    (f g : Native.ActualLinks theory traceData exponential beta oneLink
       bilateral (Quotient.divide quotient) n → ℝ) →
    let
      source = originalSUNFixedCutoffA2Expectation finite arithmetic n
      E = A2.ContinuousExpectationAlgebra.E source
    in
      (E (λ links → f links *ℝ g links) -ℝ
        E g *ℝ E f)
      ≡
      OriginalWilson.originalWilsonConnectedCovariance
        theory traceData exponential beta oneLink bilateral
        (Quotient.divide quotient) n f g
  originalSUNFixedCutoffA2CovarianceIsOriginal finite arithmetic n f g =
    let
      source = originalSUNFixedCutoffA2Expectation finite arithmetic n
      E = A2.ContinuousExpectationAlgebra.E source
    in
      cong (λ value →
        E (λ links → f links *ℝ g links) -ℝ value)
        (*-comm (E g) (E f))


  ------------------------------------------------------------------------
  -- Literal native SU(N) plaquette / gauge geometry for A2.  These are
  -- the same original periodic positive Wilson plaquette holonomies,
  -- not a synthetic "ContinuousWilsonSourceContract" object.
  --
  -- The abstract SUNMatrixRealTrace contains only CYCLICITY, not the
  -- genuine |Re Tr(U)/N|≤1 theorem. The two physical trace-range proofs
  -- below therefore remain EXPLICIT INPUTS from a certified complex
  -- unitary matrix/real trace implementation; do not derive them from
  -- cyclicity or silently assume them.
  ------------------------------------------------------------------------

  originalSUNRawPlaquetteDeficit :
    (n : Nat) → Plaquette.PeriodicPlaquette n →
    Native.ActualLinks theory traceData exponential beta oneLink
      bilateral (Quotient.divide quotient) n → ℝ
  originalSUNRawPlaquetteDeficit n p links =
    1ℝ -ℝ
      Trace.matrixWilsonValue traceData
        (Variable.periodicSUNPositivePlaquette theory n links p)

  originalSUNRawPlaquetteDeficitGaugeInvariant :
    (n : Nat) (p : Plaquette.PeriodicPlaquette n) →
    OriginalWilson.originalGaugeInvariant
      theory traceData exponential beta oneLink bilateral
      (Quotient.divide quotient) n
      (originalSUNRawPlaquetteDeficit n p)
  originalSUNRawPlaquetteDeficitGaugeInvariant n p gamma links =
    cong (λ trace → 1ℝ -ℝ trace)
      (Variable.periodicSUNPositivePlaquetteGaugeTrace
        theory traceData n links gamma p)

  -- This constructor pays the configuration/plaquette/gauge/expectation
  -- geometry of A2 from the ACTUAL original Wilson family. Only the
  -- physical normalized-complex-trace range remains an external source
  -- theorem; normalized Haar laws are already in the native finite record.
  originalSUNFixedCutoffA2Source :
    (finite : ActualNativeFiniteIntegration)
    (arithmetic : A2.ContinuousWilsonArithmetic quotient)
    (n : Nat) →
    (rawDeficitNonnegative :
      ∀ p links → 0ℝ ≤ℝ originalSUNRawPlaquetteDeficit n p links) →
    (rawDeficitAtMostTwo :
      ∀ p links → originalSUNRawPlaquetteDeficit n p links
        ≤ℝ (1ℝ +ℝ 1ℝ)) →
    A2.ContinuousWilsonSourceContract
  originalSUNFixedCutoffA2Source finite arithmetic n lower upper =
    record
      { Configuration =
          Native.ActualLinks theory traceData exponential beta oneLink
            bilateral (Quotient.divide quotient) n
      ; PlaquetteIndex =
          Plaquette.PeriodicPlaquette n
      ; expectation =
          originalSUNFixedCutoffA2Expectation finite arithmetic n
      ; deficit =
          originalSUNRawPlaquetteDeficit n
      ; deficitNonnegative = lower
      ; deficitLeTwo = upper
      ; gaugeInvariant =
          OriginalWilson.originalGaugeInvariant
            theory traceData exponential beta oneLink bilateral
            (Quotient.divide quotient) n
      ; deficitGaugeInvariant =
          originalSUNRawPlaquetteDeficitGaugeInvariant n
      }


  ------------------------------------------------------------------------
  -- Native gauge-invariant A2 CONTOUR geometry, not just a syntactic
  -- arbitrary list: for every finite original periodic plaquette list,
  -- its A2 soft union cutoff is invariant under the original on-site
  -- SU(N) gauge transform. The "connecting" property and physical rate
  -- still demand a source-selected geometric contour family.
  ------------------------------------------------------------------------

  originalSUNFixedCutoffA2ContourGaugeInvariant :
    (finite : ActualNativeFiniteIntegration)
    (arithmetic : A2.ContinuousWilsonArithmetic quotient)
    (clampSource : A2.ContinuousClampSource)
    (n : Nat)
    (rawDeficitNonnegative :
      ∀ p links → 0ℝ ≤ℝ originalSUNRawPlaquetteDeficit n p links)
    (rawDeficitAtMostTwo :
      ∀ p links → originalSUNRawPlaquetteDeficit n p links
        ≤ℝ (1ℝ +ℝ 1ℝ))
    (contours : List (List (Plaquette.PeriodicPlaquette n))) →
    OriginalWilson.originalGaugeInvariant
      theory traceData exponential beta oneLink bilateral
      (Quotient.divide quotient) n
      (A2.badContourCutoff quotient arithmetic clampSource
        (originalSUNFixedCutoffA2Source
          finite arithmetic n rawDeficitNonnegative rawDeficitAtMostTwo)
        contours)
  originalSUNFixedCutoffA2ContourGaugeInvariant
      finite arithmetic clampSource n lower upper contours gamma links =
    A2.badContourCutoffNaturality
      quotient arithmetic clampSource
      (originalSUNFixedCutoffA2Source finite arithmetic n lower upper)
      (λ config → Variable.periodicSUNGaugeTransform theory n config gamma)
      (λ p config →
        A2.ContinuousClampSource.congruent clampSource
          (cong
            (λ raw → Quotient.divide quotient raw (1ℝ +ℝ 1ℝ))
            (originalSUNRawPlaquetteDeficitGaugeInvariant
              n p gamma config)))
      contours links



------------------------------------------------------------------------
-- Compatibility entry points retain the old argument order and definition
-- of fixedCutoffFiniteLaws, but all actual finite and selected proof bodies
-- are shared with SelectedFinite. New physical callers should enter the
-- named module with their genuine relational scalar/quotient algebra.
------------------------------------------------------------------------
module _
    {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (exponential : Exp.StrictPositiveRealExponential)
    (beta : Nat → ℝ)
    (oneLink : Haar.OneLinkProductHaar (SUN.SUNMatrixElement theory))
    (bilateral : Bilateral.OneLinkSUNBilateralHaar theory oneLink)
    {sequenceLimit : Seq.RealSequenceLimitByVanishingError}
    (limitLaws : RealLimit.CanonicalRealLimitLaws sequenceLimit)
    (quotient :
      Quotient.RealQuotientConvergenceAuthority
        (RealLimit.Converges sequenceLimit))
    (division :
      Division.RealDivisionAlgebra
        (RealLimit.canonicalCylinderAlgebra limitLaws) quotient)
  where

  open SelectedFinite theory traceData exponential beta oneLink bilateral
    (RealLimit.canonicalCylinderAlgebra limitLaws) quotient division public

  fixedCutoffFiniteLaws :
    ActualNativeFiniteIntegration →
    (n : Nat) →
    Limit.FinitePhysicalNormalizedFamily
      (Native.ActualLinks theory traceData exponential beta
        oneLink bilateral (Quotient.divide quotient) n)
      {sequenceLimit = sequenceLimit} limitLaws quotient division
  fixedCutoffFiniteLaws source n = record
    { finiteMeasure = λ _ → nativeMeasure n
    ; integrationLaws = λ _ → integrals source n
    ; partitionNonzero = λ _ → nonzero source n
    }

