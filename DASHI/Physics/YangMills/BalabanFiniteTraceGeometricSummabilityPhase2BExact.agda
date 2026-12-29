module DASHI.Physics.YangMills.BalabanFiniteTraceGeometricSummabilityPhase2BExact where

------------------------------------------------------------------------
-- PHASE 2B ROUTE C: FINITE TRACE-INDEXED GEOMETRIC SUMMABILITY
--
-- Source boundary:
--   Roman Kotecký and David Preiss, "Cluster Expansion for Abstract Polymer
--   Models", Communications in Mathematical Physics 103 (1986), 491--498.
--   DOI: 10.1007/BF01211762.
--
-- DASHI reconstruction: the finite trace carrier and its 8^depth word count
-- come from BalabanPeriodicTracePolymerExact and
-- BalabanRootedPolymerWordEntropyExact.  The finite geometric recurrence and
-- its bound are transported from BalabanStepVFiniteGeometricBackendExact.
-- This module does not identify the original-Wilson SU(3) activity with the
-- trace weight; that activity-to-trace domination is the explicit residual
-- obstruction below.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.List.Base using (length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Relation.Binary.PropositionalEquality using (sym; subst)

open import DASHI.Physics.YangMills.CompactLieProofLevel
import DASHI.Physics.YangMills.BalabanPeriodicTracePolymerExact as Trace
import DASHI.Physics.YangMills.BalabanRootedPolymerWordEntropyExact as Entropy
import DASHI.Physics.YangMills.BalabanStepVFiniteGeometricBackendExact as Backend

------------------------------------------------------------------------
-- The literal trace-indexed carrier/count surface.
------------------------------------------------------------------------

traceCarrier : Nat → Set
traceCarrier scale = Trace.PeriodicTracePolymer scale

-- The useful source-owned count is exposed without changing its authority.
traceWordCountIsEightPower : ∀ depth →
  length (Entropy.allSignedWords depth) ≡ Entropy.pow8 depth
traceWordCountIsEightPower = Entropy.allSignedWordsLength

------------------------------------------------------------------------
-- Literal finite-shell transport.
--
-- This is the algebraic part of the conditioned KP bridge.  It sums the
-- caller's actual shell terms and uses the literal 8^depth cardinality;
-- it does not identify an original-Wilson activity with a trace weight.
-- That identification remains the named physical gap below.
------------------------------------------------------------------------

finiteSum :
  ∀ {Scalar : Set} (kernel : Backend.OrderedSemiringKernel Scalar) {A : Set} →
  List A → (A → Scalar) → Scalar
finiteSum kernel [] f = Backend.zero kernel
finiteSum kernel (x ∷ xs) f =
  Backend.add kernel (f x) (finiteSum kernel xs f)

repeatedSum :
  ∀ {Scalar : Set} (kernel : Backend.OrderedSemiringKernel Scalar) →
  Nat → Scalar → Scalar
repeatedSum kernel zero value = Backend.zero kernel
repeatedSum kernel (suc count) value =
  Backend.add kernel value (repeatedSum kernel count value)

finiteSumBelowRepeatedUpper :
  ∀ {Scalar : Set} (kernel : Backend.OrderedSemiringKernel Scalar)
    {A : Set} (xs : List A) (f : A → Scalar) (upper : Scalar) →
  Backend.LessEqual kernel (Backend.zero kernel) upper →
  (∀ {x} → x ∈ xs → Backend.LessEqual kernel (f x) upper) →
  Backend.LessEqual kernel
    (finiteSum kernel xs f)
    (repeatedSum kernel (length xs) upper)
finiteSumBelowRepeatedUpper kernel [] f upper 0≤upper pointwise =
  Backend.reflexive kernel (Backend.zero kernel)
finiteSumBelowRepeatedUpper kernel (x ∷ xs) f upper 0≤upper pointwise =
  Backend.addMonotone kernel
    (pointwise {x = x} (here refl))
    (finiteSumBelowRepeatedUpper kernel xs f upper 0≤upper
      (λ {x = y} y∈xs → pointwise (there y∈xs)))

record ConditionedTraceShellInput
    {Scalar : Set} (kernel : Backend.OrderedSemiringKernel Scalar)
    (TraceIndex : Set) (shell : Nat → List TraceIndex)
    (term : TraceIndex → Scalar) : Set₁ where
  field
    termUpperValue : Nat → Scalar
    shellLength : ∀ depth → length (shell depth) ≡ Entropy.pow8 depth
    upperNonnegative : ∀ depth →
      Backend.LessEqual kernel (Backend.zero kernel) (termUpperValue depth)
    termUpper : ∀ depth {trace} → trace ∈ shell depth →
      Backend.LessEqual kernel (term trace) (termUpperValue depth)

open ConditionedTraceShellInput public

conditionedTraceShellSumBoundedByEightPowerCopies :
  ∀ {Scalar : Set} (kernel : Backend.OrderedSemiringKernel Scalar)
    {TraceIndex : Set} (shell : Nat → List TraceIndex)
    (term : TraceIndex → Scalar)
    (input : ConditionedTraceShellInput kernel TraceIndex shell term)
    (depth : Nat) →
  Backend.LessEqual kernel
    (finiteSum kernel (shell depth) term)
    (repeatedSum kernel (Entropy.pow8 depth) (termUpperValue input depth))
conditionedTraceShellSumBoundedByEightPowerCopies kernel shell term input depth =
  subst
    (λ count →
      Backend.LessEqual kernel
        (finiteSum kernel (shell depth) term)
        (repeatedSum kernel count (termUpperValue input depth)))
    (shellLength input depth)
    (finiteSumBelowRepeatedUpper kernel (shell depth) term
      (termUpperValue input depth)
      (upperNonnegative input depth)
      (termUpper input depth))

-- The remaining one-step numerical estimate is deliberately an input: this
-- theorem only transports it to every finite depth.  In the real instance it
-- is the place where the explicit condition
--   8 * exp(-beta * epsilon) <= rho <= 1/2000
-- and the corresponding power identity must be supplied.
conditionedTraceShellSumBelowRatioPower :
  ∀ {Scalar : Set} (kernel : Backend.OrderedSemiringKernel Scalar)
    {TraceIndex : Set} (shell : Nat → List TraceIndex)
    (term : TraceIndex → Scalar)
    (input : ConditionedTraceShellInput kernel TraceIndex shell term)
    (rho : Scalar) →
    (∀ depth →
      Backend.LessEqual kernel
        (repeatedSum kernel (Entropy.pow8 depth)
          (termUpperValue input depth))
        (Backend.power kernel rho depth)) →
    ∀ depth →
    Backend.LessEqual kernel
      (finiteSum kernel (shell depth) term)
      (Backend.power kernel rho depth)
conditionedTraceShellSumBelowRatioPower kernel shell term input rho
    transport depth =
  Backend.transitive kernel
    (conditionedTraceShellSumBoundedByEightPowerCopies
      kernel shell term input depth)
    (transport depth)


------------------------------------------------------------------------
-- Depth aggregation: conditioned shell bounds become the backend finite
-- geometric partial sum. This is finite induction only; it does not take
-- an infinite limit and does not supply the physical one-step estimate.
------------------------------------------------------------------------

depthSum :
  ∀ {Scalar : Set} (kernel : Backend.OrderedSemiringKernel Scalar) →
  (Nat → Scalar) → Nat → Scalar
depthSum kernel shellSum zero = Backend.zero kernel
depthSum kernel shellSum (suc count) =
  Backend.add kernel
    (depthSum kernel shellSum count)
    (shellSum count)

depthSumBelowGeometricPartial :
  ∀ {Scalar : Set} (kernel : Backend.OrderedSemiringKernel Scalar)
    (shellSum : Nat → Scalar) (rho : Scalar) →
    (∀ depth →
      Backend.LessEqual kernel
        (shellSum depth)
        (Backend.power kernel rho depth)) →
    ∀ count →
    Backend.LessEqual kernel
      (depthSum kernel shellSum count)
      (Backend.geometricPartialSum kernel rho count)
depthSumBelowGeometricPartial kernel shellSum rho bound zero =
  Backend.reflexive kernel (Backend.zero kernel)
depthSumBelowGeometricPartial kernel shellSum rho bound (suc count) =
  Backend.addMonotone kernel
    (depthSumBelowGeometricPartial kernel shellSum rho bound count)
    (bound count)



depthSumBelowUniformBound :
  ∀ {Scalar : Set}
    (kernel : Backend.OrderedSemiringKernel Scalar)
    (shellSum : Nat → Scalar) (rho : Scalar)
    (bound : Backend.FiniteGeometricUniformBound kernel rho) →
    (∀ depth →
      Backend.LessEqual kernel
        (shellSum depth)
        (Backend.power kernel rho depth)) →
    ∀ count →
    Backend.LessEqual kernel
      (depthSum kernel shellSum count)
      (Backend.uniformBound bound)
depthSumBelowUniformBound kernel shellSum rho bound shellBound count =
  Backend.transitive kernel
    (depthSumBelowGeometricPartial kernel shellSum rho shellBound count)
    (Backend.allFinitePartialSumsBounded bound count)


------------------------------------------------------------------------
-- Finite geometric transport.
------------------------------------------------------------------------

record TraceFiniteGeometricSummability
    {Scalar : Set}
    (backend : Backend.StepVScalarBackend Scalar)
    (complete : Backend.CompleteStepVFiniteSumBackend Scalar backend)
    : Set₁ where
  field
    -- The finite trace-indexed shell sum is the backend geometric partial sum.
    tracePartialSum : Nat → Scalar
    tracePartialSumIsGeometric : ∀ count →
      tracePartialSum count
      ≡ Backend.geometricPartialSum
          (Backend.kernel backend)
          (Backend.weightedRatio complete)
          count

    -- The index set being summed is the literal rooted trace word carrier.
    traceIndexCount : Nat → Nat
    traceIndexCountIsEightPower : ∀ depth →
      traceIndexCount depth ≡ Entropy.pow8 depth

open TraceFiniteGeometricSummability public

finiteTracePartialSumsBounded :
  ∀ {Scalar : Set}
    {backend : Backend.StepVScalarBackend Scalar}
    {complete : Backend.CompleteStepVFiniteSumBackend Scalar backend}
    (summability : TraceFiniteGeometricSummability backend complete)
    (count : Nat) →
  Backend.LessEqual (Backend.kernel backend)
    (tracePartialSum summability count)
    (Backend.uniformBound
      (Backend.finiteGeometricBound complete))
finiteTracePartialSumsBounded
  {Scalar = Scalar} {backend = backend} {complete = complete}
  summability count =
  subst
    (λ value → Backend.LessEqual (Backend.kernel backend) value
      (Backend.uniformBound (Backend.finiteGeometricBound complete)))
    (sym (tracePartialSumIsGeometric summability count))
    (Backend.allFinitePartialSumsBounded
      (Backend.finiteGeometricBound complete)
      count)

------------------------------------------------------------------------
-- The remaining physical bridge is named, typed, and not discharged here.
------------------------------------------------------------------------

record OriginalWilsonSU3ActivityToTraceDominationGap
    {ActivityConfiguration TraceIndex Scalar : Set}
    (LessEqual : Scalar → Scalar → Set)
    (activity : TraceIndex → ActivityConfiguration → Scalar)
    (traceWeight : TraceIndex → Scalar)
    : Set₁ where
  field
    actualActivityToTraceBound :
      ∀ trace configuration →
      LessEqual
        (activity trace configuration)
        (traceWeight trace)

originalWilsonActivityToTraceDominationIsOpen : Bool
originalWilsonActivityToTraceDominationIsOpen = true

finiteTraceGeometricSummabilityLevel : ProofLevel
finiteTraceGeometricSummabilityLevel = machineChecked

originalWilsonActivityToTraceDominationLevel : ProofLevel
originalWilsonActivityToTraceDominationLevel = conditional
