{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanConnectedCovarianceExpectationLimitRound278Exact where

------------------------------------------------------------------------
-- ROUND278 / SELECTED EXPECTATIONS -> CONNECTED-COVARIANCE MAGNITUDE LIMIT
--
-- R276 showed that canonical B1 needs only a one-sided finite upper plus
-- convergence to the exact spectral correlation.  The T5 expectation lane
-- already owns convergence of every selected bounded observable to the SAME
-- continuum measure.  Connected covariance therefore needs no separate
-- measure-limit theorem once the selected tests F, G and FG are present.
--
-- This file isolates the standard scalar-topology algebra:
--
--   E_n[FG] -> E[FG]
--   E_n[F]  -> E[F]
--   E_n[G]  -> E[G]
--
-- implies
--
--   | E_n[FG] - E_n[F] E_n[G] |
--       ->
--   | E[FG] - E[F] E[G] |.
--
-- Multiplication, negation and magnitude continuity are explicit authority
-- fields; they are not inferred from an opaque word such as "real".
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)

open import DASHI.Physics.YangMills.CompactLieProofLevel
import DASHI.Physics.YangMills.BalabanClayT5PhysicalMeasureGramContinuityExact as Gram

record ScalarCovarianceConvergenceExtension
    {Measure Observable Scalar : Set}
    (dataSet : Gram.PhysicalMeasureConvergenceData Measure Observable Scalar)
    : Set₁ where
  field
    negate magnitude : Scalar → Scalar

    multiplyConverges :
      (firstSequence secondSequence : Nat → Scalar)
      (firstLimit secondLimit : Scalar) →
      Gram.Converges (Gram.scalarConvergence dataSet)
        firstSequence firstLimit →
      Gram.Converges (Gram.scalarConvergence dataSet)
        secondSequence secondLimit →
      Gram.Converges (Gram.scalarConvergence dataSet)
        (λ cutoff →
          Gram.multiply (Gram.operations dataSet)
            (firstSequence cutoff) (secondSequence cutoff))
        (Gram.multiply (Gram.operations dataSet) firstLimit secondLimit)

    negateConverges :
      (sequence : Nat → Scalar) (limit : Scalar) →
      Gram.Converges (Gram.scalarConvergence dataSet) sequence limit →
      Gram.Converges (Gram.scalarConvergence dataSet)
        (λ cutoff → negate (sequence cutoff))
        (negate limit)

    magnitudeConverges :
      (sequence : Nat → Scalar) (limit : Scalar) →
      Gram.Converges (Gram.scalarConvergence dataSet) sequence limit →
      Gram.Converges (Gram.scalarConvergence dataSet)
        (λ cutoff → magnitude (sequence cutoff))
        (magnitude limit)

open ScalarCovarianceConvergenceExtension public

connectedCovarianceValue :
  ∀ {Measure Observable Scalar}
    {dataSet : Gram.PhysicalMeasureConvergenceData Measure Observable Scalar} →
  ScalarCovarianceConvergenceExtension dataSet →
  Measure → Observable → Observable → Scalar
connectedCovarianceValue {dataSet = dataSet} extension measure left right =
  Gram.add (Gram.operations dataSet)
    (Gram.expectation (Gram.operations dataSet) measure
      (Gram.multiplyObservable (Gram.operations dataSet) left right))
    (negate extension
      (Gram.multiply (Gram.operations dataSet)
        (Gram.expectation (Gram.operations dataSet) measure left)
        (Gram.expectation (Gram.operations dataSet) measure right)))

connectedCovarianceMagnitude :
  ∀ {Measure Observable Scalar}
    {dataSet : Gram.PhysicalMeasureConvergenceData Measure Observable Scalar} →
  ScalarCovarianceConvergenceExtension dataSet →
  Measure → Observable → Observable → Scalar
connectedCovarianceMagnitude extension measure left right =
  magnitude extension (connectedCovarianceValue extension measure left right)

record SelectedConnectedCovarianceTests
    {Measure Observable Scalar : Set}
    (dataSet : Gram.PhysicalMeasureConvergenceData Measure Observable Scalar)
    : Set₁ where
  field
    Index : Set
    left right : Index → Observable

    leftBounded : ∀ index →
      Gram.BoundedObservable dataSet (left index)
    rightBounded : ∀ index →
      Gram.BoundedObservable dataSet (right index)
    productBounded : ∀ index →
      Gram.BoundedObservable dataSet
        (Gram.multiplyObservable (Gram.operations dataSet)
          (left index) (right index))

open SelectedConnectedCovarianceTests public

selectedExpectationConverges :
  ∀ {Measure Observable Scalar}
    (dataSet : Gram.PhysicalMeasureConvergenceData Measure Observable Scalar)
    observable →
  Gram.BoundedObservable dataSet observable →
  Gram.Converges (Gram.scalarConvergence dataSet)
    (λ cutoff →
      Gram.expectation (Gram.operations dataSet)
        (Gram.measureSequence dataSet cutoff) observable)
    (Gram.expectation (Gram.operations dataSet)
      (Gram.continuumMeasure dataSet) observable)
selectedExpectationConverges dataSet observable bounded =
  Gram.boundedWeakConvergenceImpliesExpectationConvergence
    dataSet observable bounded

-- Shared selected three-moment proof. The Gram carrier is optional here:
-- native varying-cutoff E1 already owns its actual moment convergence and
-- must not manufacture boundedness or a total limit to call this argument.
threeSelectedMomentsCovarianceConverges :
  ∀ {Scalar} {zeroValue : Scalar} {addValue multiplyValue : Scalar → Scalar → Scalar}
    (algebra : Gram.ScalarConvergenceAlgebra Scalar zeroValue addValue multiplyValue)
    (neg : Scalar → Scalar)
    (productClosed : ∀ (x y : Nat → Scalar) a b →
      Gram.Converges algebra x a → Gram.Converges algebra y b →
      Gram.Converges algebra (λ n → multiplyValue (x n) (y n)) (multiplyValue a b))
    (negationClosed : ∀ (x : Nat → Scalar) a →
      Gram.Converges algebra x a →
      Gram.Converges algebra (λ n → neg (x n)) (neg a))
    (left right mixed : Nat → Scalar) (l r m : Scalar) →
  Gram.Converges algebra left l →
  Gram.Converges algebra right r →
  Gram.Converges algebra mixed m →
  Gram.Converges algebra
    (λ n → addValue (mixed n) (neg (multiplyValue (left n) (right n))))
    (addValue m (neg (multiplyValue l r)))
threeSelectedMomentsCovarianceConverges {multiplyValue = multiplyValue}
    algebra neg productClosed negationClosed left right mixed l r m
    leftConv rightConv mixedConv =
  Gram.addConverges algebra mixed m
    (λ n → neg (multiplyValue (left n) (right n)))
    (neg (multiplyValue l r)) mixedConv
    (negationClosed (λ n → multiplyValue (left n) (right n))
      (multiplyValue l r)
      (productClosed left right l r leftConv rightConv))

selectedConnectedCovarianceConverges :
  ∀ {Measure Observable Scalar}
    {dataSet : Gram.PhysicalMeasureConvergenceData Measure Observable Scalar}
    (extension : ScalarCovarianceConvergenceExtension dataSet)
    (tests : SelectedConnectedCovarianceTests dataSet)
    (index : Index tests) →
  Gram.Converges (Gram.scalarConvergence dataSet)
    (λ cutoff →
      connectedCovarianceValue extension
        (Gram.measureSequence dataSet cutoff)
        (left tests index) (right tests index))
    (connectedCovarianceValue extension
      (Gram.continuumMeasure dataSet)
      (left tests index) (right tests index))
selectedConnectedCovarianceConverges
    {dataSet = dataSet} extension tests index =
  let
    operations = Gram.operations dataSet
    leftObservable = left tests index
    rightObservable = right tests index
    productObservable =
      Gram.multiplyObservable operations leftObservable rightObservable

    productExpectationSequence = λ cutoff →
      Gram.expectation operations
        (Gram.measureSequence dataSet cutoff) productObservable
    productExpectationLimit =
      Gram.expectation operations (Gram.continuumMeasure dataSet) productObservable

    leftExpectationSequence = λ cutoff →
      Gram.expectation operations
        (Gram.measureSequence dataSet cutoff) leftObservable
    leftExpectationLimit =
      Gram.expectation operations (Gram.continuumMeasure dataSet) leftObservable

    rightExpectationSequence = λ cutoff →
      Gram.expectation operations
        (Gram.measureSequence dataSet cutoff) rightObservable
    rightExpectationLimit =
      Gram.expectation operations (Gram.continuumMeasure dataSet) rightObservable

    productObservableConverges =
      selectedExpectationConverges dataSet productObservable
        (productBounded tests index)
    leftConverges =
      selectedExpectationConverges dataSet leftObservable (leftBounded tests index)
    rightConverges =
      selectedExpectationConverges dataSet rightObservable (rightBounded tests index)

  in threeSelectedMomentsCovarianceConverges
    (Gram.scalarConvergence dataSet)
    (negate extension) (multiplyConverges extension) (negateConverges extension)
    leftExpectationSequence rightExpectationSequence productExpectationSequence
    leftExpectationLimit rightExpectationLimit productExpectationLimit
    leftConverges rightConverges productObservableConverges


selectedConnectedCovarianceMagnitudeConverges :
  ∀ {Measure Observable Scalar}
    {dataSet : Gram.PhysicalMeasureConvergenceData Measure Observable Scalar}
    (extension : ScalarCovarianceConvergenceExtension dataSet)
    (tests : SelectedConnectedCovarianceTests dataSet)
    (index : Index tests) →
  Gram.Converges (Gram.scalarConvergence dataSet)
    (λ cutoff →
      connectedCovarianceMagnitude extension
        (Gram.measureSequence dataSet cutoff)
        (left tests index) (right tests index))
    (connectedCovarianceMagnitude extension
      (Gram.continuumMeasure dataSet)
      (left tests index) (right tests index))
selectedConnectedCovarianceMagnitudeConverges
    {dataSet = dataSet} extension tests index =
  magnitudeConverges extension
    (λ cutoff →
      connectedCovarianceValue extension
        (Gram.measureSequence dataSet cutoff)
        (left tests index) (right tests index))
    (connectedCovarianceValue extension
      (Gram.continuumMeasure dataSet)
      (left tests index) (right tests index))
    (selectedConnectedCovarianceConverges extension tests index)

-- Direct order transport on the actual selected scalar, including real
-- expectations bounded by embedded rational envelopes. No rationality of
-- the expectations, second covariance carrier, or uniform-in-test amplitude
-- is required. The selected Index can include support pairs and all times.
selectedConnectedCovarianceMagnitudeUpper :
  ∀ {Measure Observable Scalar}
    {dataSet : Gram.PhysicalMeasureConvergenceData Measure Observable Scalar}
    (extension : ScalarCovarianceConvergenceExtension dataSet)
    (tests : SelectedConnectedCovarianceTests dataSet)
    (LessEqual : Scalar → Scalar → Set)
    (upperClosed : ∀ sequence target bound →
      Gram.Converges (Gram.scalarConvergence dataSet) sequence target →
      (∀ cutoff → LessEqual (sequence cutoff) bound) →
      LessEqual target bound)
    (envelope : Index tests → Scalar) →
    (∀ cutoff i → LessEqual
      (connectedCovarianceMagnitude extension
        (Gram.measureSequence dataSet cutoff) (left tests i) (right tests i))
      (envelope i)) →
    ∀ i → LessEqual
      (connectedCovarianceMagnitude extension
        (Gram.continuumMeasure dataSet) (left tests i) (right tests i))
      (envelope i)
selectedConnectedCovarianceMagnitudeUpper
    {dataSet = dataSet} extension tests LessEqual upperClosed envelope finiteUpper i =
  upperClosed
    (λ cutoff → connectedCovarianceMagnitude extension
      (Gram.measureSequence dataSet cutoff) (left tests i) (right tests i))
    (connectedCovarianceMagnitude extension
      (Gram.continuumMeasure dataSet) (left tests i) (right tests i))
    (envelope i)
    (selectedConnectedCovarianceMagnitudeConverges extension tests i)
    (λ cutoff → finiteUpper cutoff i)

record Round278Boundary : Set where
  constructor round278-boundary
  field
    separateCovarianceMeasureLimitRequired : Bool
    separateCovarianceMeasureLimitRequiredIsFalse :
      separateCovarianceMeasureLimitRequired ≡ false

    exactFiniteContinuumCovarianceEqualityRequired : Bool
    exactFiniteContinuumCovarianceEqualityRequiredIsFalse :
      exactFiniteContinuumCovarianceEqualityRequired ≡ false

    selectedLeftRightProductMeaningRequired : Bool
    selectedLeftRightProductMeaningRequiredIsTrue :
      selectedLeftRightProductMeaningRequired ≡ true

canonicalRound278Boundary : Round278Boundary
canonicalRound278Boundary =
  round278-boundary false refl false refl true refl

round278ConnectedCovarianceLimitCompilerLevel : ProofLevel
round278ConnectedCovarianceLimitCompilerLevel = machineChecked

round278ScalarRingAndMagnitudeContinuityLevel : ProofLevel
round278ScalarRingAndMagnitudeContinuityLevel = standardImported

round278SelectedCovarianceTestMeaningLevel : ProofLevel
round278SelectedCovarianceTestMeaningLevel = conditional
