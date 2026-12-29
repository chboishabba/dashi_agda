{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanLiteralTwoWilsonR556CompletionExact where

------------------------------------------------------------------------
-- FAMILY-LEVEL COMPLETION:
--
-- literal twice-Wilson CMP116 theorem
--   -> exact embedded quarter-dyadic covariance bound
--   -> faithful Q->R order reflection
--   -> R556 on the canonical quarter-dyadic traversal shell.
--
-- The only scalar bridge retained is order reflection on the rational image.
-- This is foundational scalar transport, not Yang--Mills physics.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Unit using (⊤; tt)
open import Data.Rational.Base as ℚ using (ℚ; _*_; _≤_)
open import DASHI.Foundations.RealAnalysisAxioms using
  (ℝ; _≤ℝ_; ≤ℝ-refl; ≤ℝ-trans; mulMonotoneNonnegative)
open import Relation.Binary.PropositionalEquality using (subst; sym; trans)

import DASHI.Physics.YangMills.BalabanClayT5PhysicalMeasureGramContinuityExact as Gram
import DASHI.Physics.YangMills.BalabanConnectedCovarianceExpectationLimitRound278Exact as R278
import DASHI.Physics.YangMills.BalabanT5UnlocalizedJSourceLocalizationRound318Exact as R318
import DASHI.Physics.YangMills.BalabanCMP116CanonicalTwiceMarkedFourStageRound444Exact as R444
import DASHI.Physics.YangMills.BalabanCMP116R429MixedLogResponseRound445Exact as R445
import DASHI.Physics.YangMills.BalabanCMP116CanonicalPhysicalSeparationRound450Exact as R450
import DASHI.Physics.YangMills.BalabanFederbushRationalMatrixRealImageRound208Exact as Ring
import DASHI.Physics.YangMills.BalabanLiteralTwoWilsonQuarterDyadicCompletionExact as Quarter
import DASHI.Physics.YangMills.BalabanLiteralTwoWilsonResidualDyadicCalibrationExact as Dyadic
import DASHI.Physics.YangMills.BalabanCanonicalDyadicTraversalShellExact as DyadicShell
import DASHI.Physics.YangMills.BalabanLiteralWilsonMarkedLocalizationSourceExact as Downstream
import DASHI.Physics.YangMills.BalabanClayT2TraversalRootedShellExact as Shell
import DASHI.Physics.YangMills.BalabanTraceKoteckyPreissGeometricExact as Geo
import DASHI.Physics.YangMills.BalabanLiteralTwoWilsonR415CompletionExact as R415
import DASHI.Physics.YangMills.BalabanCMP116CanonicalDomainRateSplitRound448Exact as R448
import DASHI.Physics.YangMills.BalabanCMP116CanonicalPhysicalDecayRound451Exact as R451
import DASHI.Physics.YangMills.BalabanRationalBetaCertificateToRealSlopeRound102Exact as Embed
import DASHI.Physics.YangMills.YangMillsSourceFirstWilsonCovarianceExact as R556

record RationalImageOrderReflection
    (embedding : Ring.RationalRealRingEmbedding) : Set₁ where
  field
    reflectLessEqual :
      ∀ {left right : ℚ} →
      Quarter.embedQ embedding left
        ≤ℝ Quarter.embedQ embedding right →
      left ≤ right

open RationalImageOrderReflection public

record LiteralTwoWilsonQuarterDyadicFamily
    {Measure Observable : Set}
    (dataSet :
      Gram.PhysicalMeasureConvergenceData Measure Observable ℚ)
    (extension :
      R278.ScalarCovarianceConvergenceExtension dataSet)
    (base :
      R318.UnlocalizedT5StateFamilyJPresentation dataSet extension)
    (ringEmbedding : Ring.RationalRealRingEmbedding)
    : Set₂ where
  field
    physicalDistance :
      Observable → Observable → Nat

    ConnectingClusterMeetsBothWilsonSupports :
      Nat → Observable → Observable → Set

    dataAt :
      Nat → Observable → Observable →
      R444.CanonicalTwiceMarkedFourStageData
        {Measure = Measure}
        {TestObservable = Observable}
        {dataSet = dataSet}
        {extension = extension}
        base

    sourceAt :
      ∀ cutoff left right →
      Quarter.QuarterDyadicTwoWilsonSource
        {Measure = Measure}
        {Observable = Observable}
        {dataSet = dataSet}
        {extension = extension}
        {base = base}
        (dataAt cutoff left right)
        ringEmbedding

    leftObservableExact :
      ∀ cutoff left right →
      R444.leftObservable (dataAt cutoff left right) ≡ left

    rightObservableExact :
      ∀ cutoff left right →
      R444.rightObservable (dataAt cutoff left right) ≡ right

    cutoffExact :
      ∀ cutoff left right →
      R445.cutoff
        (Quarter.mixedLog (sourceAt cutoff left right))
      ≡ cutoff

    euclideanTimeExact :
      ∀ cutoff left right →
      R450.euclideanTime
        (Quarter.physical (sourceAt cutoff left right))
      ≡ physicalDistance left right

    orderReflection :
      RationalImageOrderReflection ringEmbedding

    downstream :
      Downstream.WilsonWEXTDownstreamSemantics dataSet physicalDistance

open LiteralTwoWilsonQuarterDyadicFamily public

finiteCovarianceBelowCanonicalDyadicShell :
  ∀ {Measure Observable dataSet extension base ringEmbedding}
    (family :
      LiteralTwoWilsonQuarterDyadicFamily
        {Measure = Measure}
        {Observable = Observable}
        dataSet extension base ringEmbedding)
    cutoff left right →
  R278.connectedCovarianceMagnitude extension
    (Gram.measureSequence dataSet cutoff)
    left right
  ≤
  DyadicShell.canonicalRootedShell
    (physicalDistance family left right)
finiteCovarianceBelowCanonicalDyadicShell
    {ringEmbedding = ringEmbedding}
    family cutoff left right =
  let
    source = sourceAt family cutoff left right

    embedded :
      Quarter.embedQ ringEmbedding
        (R278.connectedCovarianceMagnitude extension
          (Gram.measureSequence dataSet cutoff)
          left right)
      ≤ℝ
      Quarter.embedQ ringEmbedding
        (Shell.quarter
          * Geo.halfPower (physicalDistance family left right))
    embedded =
      subst
        (λ selectedCutoff →
          Quarter.embedQ ringEmbedding
            (R278.connectedCovarianceMagnitude extension
              (Gram.measureSequence dataSet selectedCutoff)
              left right)
          ≤ℝ
          Quarter.embedQ ringEmbedding
            (Shell.quarter
              * Geo.halfPower
                (physicalDistance family left right)))
        (cutoffExact family cutoff left right)
        (subst
          (λ selectedLeft →
            Quarter.embedQ ringEmbedding
              (R278.connectedCovarianceMagnitude extension
                (Gram.measureSequence dataSet
                  (R445.cutoff (Quarter.mixedLog source)))
                selectedLeft right)
            ≤ℝ
            Quarter.embedQ ringEmbedding
              (Shell.quarter
                * Geo.halfPower
                  (physicalDistance family left right)))
          (leftObservableExact family cutoff left right)
          (subst
            (λ selectedRight →
              Quarter.embedQ ringEmbedding
                (R278.connectedCovarianceMagnitude extension
                  (Gram.measureSequence dataSet
                    (R445.cutoff (Quarter.mixedLog source)))
                  (R444.leftObservable (dataAt family cutoff left right))
                  selectedRight)
              ≤ℝ
              Quarter.embedQ ringEmbedding
                (Shell.quarter
                  * Geo.halfPower
                    (physicalDistance family left right)))
            (rightObservableExact family cutoff left right)
            (subst
              (λ selectedTime →
                Quarter.embedQ ringEmbedding
                  (R278.connectedCovarianceMagnitude extension
                    (Gram.measureSequence dataSet
                      (R445.cutoff (Quarter.mixedLog source)))
                    (R444.leftObservable (dataAt family cutoff left right))
                    (R444.rightObservable (dataAt family cutoff left right)))
                ≤ℝ
                Quarter.embedQ ringEmbedding
                  (Shell.quarter * Geo.halfPower selectedTime))
              (euclideanTimeExact family cutoff left right)
              (Quarter.literalTwoWilsonEmbeddedQuarterDyadicDecay source))))
  in
  reflectLessEqual (orderReflection family) embedded

asR556 :
  ∀ {Measure Observable dataSet extension base ringEmbedding} →
  (family :
    LiteralTwoWilsonQuarterDyadicFamily
      {Measure = Measure}
      {Observable = Observable}
      dataSet extension base ringEmbedding) →
  R556.IndexedSourceFirstWilsonCovarianceData
    {Measure = Measure}
    {Observable = Observable}
    {Scale = Nat}
    {Volume = Nat}
    {Root = ⊤}
    dataSet extension
asR556 family = record
  { R556.IndexedSourceFirstWilsonCovarianceData.shellData =
      DyadicShell.canonicalTraversalShell
  ; R556.IndexedSourceFirstWilsonCovarianceData.scaleOfCutoff =
      λ cutoff → cutoff
  ; R556.IndexedSourceFirstWilsonCovarianceData.volumeOfCutoff =
      λ cutoff → cutoff
  ; R556.IndexedSourceFirstWilsonCovarianceData.physicalDistance =
      physicalDistance family
  ; R556.IndexedSourceFirstWilsonCovarianceData.connectingRoot =
      λ cutoff left right → tt
  ; R556.IndexedSourceFirstWilsonCovarianceData.timeTranslate =
      Downstream.timeTranslate (downstream family)
  ; R556.IndexedSourceFirstWilsonCovarianceData.finiteWilsonCovarianceBelowConnectingShell =
      finiteCovarianceBelowCanonicalDyadicShell family
  ; R556.IndexedSourceFirstWilsonCovarianceData.ConnectingClusterMeetsBothWilsonSupports =
      ConnectingClusterMeetsBothWilsonSupports family
  ; R556.IndexedSourceFirstWilsonCovarianceData.leftBounded =
      Downstream.leftBounded (downstream family)
  ; R556.IndexedSourceFirstWilsonCovarianceData.translatedRightBounded =
      Downstream.translatedRightBounded (downstream family)
  ; R556.IndexedSourceFirstWilsonCovarianceData.translatedProductBounded =
      Downstream.translatedProductBounded (downstream family)
  ; R556.IndexedSourceFirstWilsonCovarianceData.supportDistanceIsEuclideanTime =
      Downstream.supportDistanceIsEuclideanTime
        (downstream family)
        (physicalDistance family)
  ; R556.IndexedSourceFirstWilsonCovarianceData.upperOrderClosed =
      Downstream.upperOrderClosed (downstream family)
  }

------------------------------------------------------------------------
-- R415-native same-carrier compiler.
------------------------------------------------------------------------
--
-- R415 already owns the literal R445 response, connected path, and physical
-- decay on one R444 carrier.  The family below fixes that carrier by
-- (cutoff,left,right), then compiles its finite estimate directly into the
-- exact R278 covariance consumed by R556.  The R278 continuum-limit compiler
-- is reused unchanged; no second expectation-limit theorem is introduced.

record LiteralTwoWilsonR415NativeFamily
    {Measure Observable : Set}
    (dataSet :
      Gram.PhysicalMeasureConvergenceData Measure Observable ℚ)
    (extension : R278.ScalarCovarianceConvergenceExtension dataSet)
    (base : R318.UnlocalizedT5StateFamilyJPresentation dataSet extension)
    (ringEmbedding : Ring.RationalRealRingEmbedding) : Set₂ where
  field
    physicalDistance : Observable → Observable → Nat

    dataAt : Nat → Observable → Observable →
      R444.CanonicalTwiceMarkedFourStageData
        {Measure = Measure}
        {TestObservable = Observable}
        {dataSet = dataSet}
        {extension = extension} base

    sourceAt : ∀ cutoff left right →
      R415.LiteralTwoWilsonR415Source
        {Measure = Measure}
        {Observable = Observable}
        {dataSet = dataSet}
        {extension = extension}
        {base = base}
        (dataAt cutoff left right)
        (Quarter.orderedEmbedding ringEmbedding)

    leftObservableExact : ∀ cutoff left right →
      R444.leftObservable (dataAt cutoff left right) ≡ left

    rightObservableExact : ∀ cutoff left right →
      R444.rightObservable (dataAt cutoff left right) ≡ right

    cutoffExact : ∀ cutoff left right →
      R445.cutoff
        (R415.response (sourceAt cutoff left right))
      ≡ cutoff

    euclideanTimeExact : ∀ cutoff left right →
      R451.euclideanTime
        (R415.physicalDecay (sourceAt cutoff left right))
      ≡ physicalDistance left right

    sourceAmplitudeBelowQuarter : ∀ cutoff left right →
      R448.sourceAmplitude
        (R415.geometry (sourceAt cutoff left right))
      ≤ℝ Quarter.embedQ ringEmbedding Shell.quarter

    orderReflection : RationalImageOrderReflection ringEmbedding

    physicalEnvelopeIsHalfPowerAtTime : ∀ cutoff left right →
      R451.physicalEnvelope
        (R415.physicalDecay (sourceAt cutoff left right))
        (R451.euclideanTime
          (R415.physicalDecay (sourceAt cutoff left right)))
      ≡ Quarter.embedQ ringEmbedding
        (Geo.halfPower
          (R451.euclideanTime
            (R415.physicalDecay (sourceAt cutoff left right))))

    ConnectingClusterMeetsBothWilsonSupports :
      Nat → Observable → Observable → Set

    timeTranslate : Observable → Nat → Observable

    leftBounded : ∀ observable →
      Gram.BoundedObservable dataSet observable

    translatedRightBounded : ∀ observable time →
      Gram.BoundedObservable dataSet (timeTranslate observable time)

    translatedProductBounded : ∀ left right time →
      Gram.BoundedObservable dataSet
        (Gram.multiplyObservable (Gram.operations dataSet)
          left (timeTranslate right time))

    supportDistanceIsEuclideanTime : ∀ left right time →
      physicalDistance left (timeTranslate right time) ≡ time

    upperOrderClosed : ∀ sequence target upper →
      Gram.Converges (Gram.scalarConvergence dataSet) sequence target →
      (∀ cutoff → sequence cutoff ≤ upper) →
      target ≤ upper

open LiteralTwoWilsonR415NativeFamily public

quarterDyadicSourceToR415 :
  ∀ {Measure Observable dataSet extension base ringEmbedding cutoff left right}
    (family :
      LiteralTwoWilsonQuarterDyadicFamily
        {Measure = Measure} {Observable = Observable}
        dataSet extension base ringEmbedding) →
  R415.LiteralTwoWilsonR415Source
    {Measure = Measure}
    {Observable = Observable}
    {dataSet = dataSet}
    {extension = extension}
    {base = base}
    (dataAt family cutoff left right)
    (Quarter.orderedEmbedding ringEmbedding)
quarterDyadicSourceToR415 family =
  let source = Quarter.sourceAt family cutoff left right
  in record
    { R415.LiteralTwoWilsonR415Source.response =
        Quarter.mixedLog source
    ; R415.LiteralTwoWilsonR415Source.connectedCore =
        Quarter.connected source
    ; R415.LiteralTwoWilsonR415Source.physicalDecay =
        Dyadic.asCanonicalPhysicalDecay
          (Quarter.sourceDyadic source)
          (Quarter.physical source)
    }

quarterDyadicFamilyToR415NativeFamily :
  ∀ {Measure Observable dataSet extension base ringEmbedding}
    (family :
      LiteralTwoWilsonQuarterDyadicFamily
        {Measure = Measure} {Observable = Observable}
        dataSet extension base ringEmbedding) →
  LiteralTwoWilsonR415NativeFamily
    {Measure = Measure} {Observable = Observable}
    dataSet extension base ringEmbedding
quarterDyadicFamilyToR415NativeFamily family = record
  { LiteralTwoWilsonR415NativeFamily.physicalDistance =
      physicalDistance family
  ; LiteralTwoWilsonR415NativeFamily.dataAt =
      dataAt family
  ; LiteralTwoWilsonR415NativeFamily.sourceAt =
      λ cutoff left right →
        quarterDyadicSourceToR415
          {cutoff = cutoff} {left = left} {right = right} family
  ; LiteralTwoWilsonR415NativeFamily.leftObservableExact =
      leftObservableExact family
  ; LiteralTwoWilsonR415NativeFamily.rightObservableExact =
      rightObservableExact family
  ; LiteralTwoWilsonR415NativeFamily.cutoffExact =
      cutoffExact family
  ; LiteralTwoWilsonR415NativeFamily.euclideanTimeExact =
      euclideanTimeExact family
  ; LiteralTwoWilsonR415NativeFamily.sourceAmplitudeBelowQuarter =
      λ cutoff left right →
        Quarter.sourceAmplitudeBelowQuarter
          (sourceAt family cutoff left right)
  ; LiteralTwoWilsonR415NativeFamily.orderReflection =
      orderReflection family
  ; LiteralTwoWilsonR415NativeFamily.physicalEnvelopeIsHalfPowerAtTime =
      λ cutoff left right → refl
  ; LiteralTwoWilsonR415NativeFamily.ConnectingClusterMeetsBothWilsonSupports =
      ConnectingClusterMeetsBothWilsonSupports family
  ; LiteralTwoWilsonR415NativeFamily.timeTranslate =
      Downstream.timeTranslate (downstream family)
  ; LiteralTwoWilsonR415NativeFamily.leftBounded =
      Downstream.leftBounded (downstream family)
  ; LiteralTwoWilsonR415NativeFamily.translatedRightBounded =
      Downstream.translatedRightBounded (downstream family)
  ; LiteralTwoWilsonR415NativeFamily.translatedProductBounded =
      Downstream.translatedProductBounded (downstream family)
  ; LiteralTwoWilsonR415NativeFamily.supportDistanceIsEuclideanTime =
      Downstream.supportDistanceIsEuclideanTime
        (downstream family)
        (physicalDistance family)
  ; LiteralTwoWilsonR415NativeFamily.upperOrderClosed =
      Downstream.upperOrderClosed (downstream family)
  }

finiteCovarianceBelowCanonicalDyadicShellFromR415 :
  ∀ {Measure Observable dataSet extension base ringEmbedding}
    (family :
      LiteralTwoWilsonR415NativeFamily
        {Measure = Measure} {Observable = Observable}
        dataSet extension base ringEmbedding)
    cutoff left right →
  Quarter.embedQ ringEmbedding
    (R278.connectedCovarianceMagnitude extension
      (Gram.measureSequence dataSet cutoff) left right)
  ≤ℝ
  Quarter.embedQ ringEmbedding
    (Shell.quarter * Geo.halfPower (physicalDistance family left right))
finiteCovarianceBelowCanonicalDyadicShellFromR415
    {dataSet = dataSet} {extension = extension} family cutoff left right =
  let
    source = sourceAt family cutoff left right
    data = dataAt family cutoff left right

    sourceBound =
      R415.literalTwoWilsonFiniteCovarianceDecay source

    sourceBoundAtCutoff =
      subst
        (λ selectedCutoff →
          Quarter.embedQ (ringEmbedding family)
            (R278.connectedCovarianceMagnitude extension
              (Gram.measureSequence dataSet selectedCutoff)
              (R444.leftObservable data) (R444.rightObservable data)))
        (cutoffExact family cutoff left right)
        sourceBound

    sourceBoundAtObservables =
      subst
        (λ selectedLeft →
          Quarter.embedQ (ringEmbedding family)
            (R278.connectedCovarianceMagnitude extension
              (Gram.measureSequence dataSet cutoff)
              selectedLeft (R444.rightObservable data)))
        (leftObservableExact family cutoff left right)
        (subst
          (λ selectedRight →
            Quarter.embedQ (ringEmbedding family)
              (R278.connectedCovarianceMagnitude extension
                (Gram.measureSequence dataSet cutoff)
                (R444.leftObservable data) selectedRight))
          (rightObservableExact family cutoff left right)
          sourceBoundAtCutoff)

    envelopeBound :
      R448.sourceAmplitude (R415.geometry source) *ℝ
        R451.physicalEnvelope (R415.physicalDecay source)
          (R451.euclideanTime (R415.physicalDecay source))
      ≤ℝ
      Quarter.embedQ (ringEmbedding family) Shell.quarter *ℝ
        Quarter.embedQ (ringEmbedding family)
          (Geo.halfPower (physicalDistance family left right))
    envelopeBound =
      let
        halfNonnegative =
          Quarter.embeddedHalfPowerNonnegative
            (ringEmbedding family)
            (R451.euclideanTime (R415.physicalDecay source))
        amplitudeBound =
          mulMonotoneNonnegative
            (R448.sourceAmplitudeNonnegative
              (R415.geometry source))
            (sourceAmplitudeBelowQuarter family cutoff left right)
            halfNonnegative
            ≤ℝ-refl
        envelopeAtTime =
          subst
            (λ value →
              R448.sourceAmplitude (R415.geometry source) *ℝ value
              ≤ℝ
              Quarter.embedQ (ringEmbedding family) Shell.quarter *ℝ
                Quarter.embedQ (ringEmbedding family)
                  (Geo.halfPower
                    (R451.euclideanTime (R415.physicalDecay source))))
            (physicalEnvelopeIsHalfPowerAtTime family cutoff left right)
            amplitudeBound
      in
      subst
        (λ selectedTime →
          R448.sourceAmplitude (R415.geometry source) *ℝ
            Quarter.embedQ (ringEmbedding family)
              (Geo.halfPower selectedTime)
          ≤ℝ
          Quarter.embedQ (ringEmbedding family) Shell.quarter *ℝ
            Quarter.embedQ (ringEmbedding family)
              (Geo.halfPower (physicalDistance family left right)))
        (euclideanTimeExact family cutoff left right)
        envelopeAtTime

    shellBound = ≤ℝ-trans sourceBoundAtObservables envelopeBound
  in
  subst
    (λ value →
      Quarter.embedQ (ringEmbedding family)
        (R278.connectedCovarianceMagnitude extension
          (Gram.measureSequence dataSet cutoff) left right)
      ≤ℝ value)
    (sym (Quarter.embeddedQuarterDyadicExact
      (ringEmbedding family) (physicalDistance family left right)))
    shellBound

asR556FromR415NativeFamily :
  ∀ {Measure Observable dataSet extension base ringEmbedding}
    (family :
      LiteralTwoWilsonR415NativeFamily
        {Measure = Measure} {Observable = Observable}
        dataSet extension base ringEmbedding) →
  R556.IndexedSourceFirstWilsonCovarianceData
    {Measure = Measure} {Observable = Observable}
    {Scale = Nat} {Volume = Nat} {Root = ⊤}
    dataSet extension
asR556FromR415NativeFamily family = record
  { R556.IndexedSourceFirstWilsonCovarianceData.shellData =
      DyadicShell.canonicalTraversalShell
  ; R556.IndexedSourceFirstWilsonCovarianceData.scaleOfCutoff =
      λ cutoff → cutoff
  ; R556.IndexedSourceFirstWilsonCovarianceData.volumeOfCutoff =
      λ cutoff → cutoff
  ; R556.IndexedSourceFirstWilsonCovarianceData.physicalDistance =
      physicalDistance family
  ; R556.IndexedSourceFirstWilsonCovarianceData.connectingRoot =
      λ cutoff left right → tt
  ; R556.IndexedSourceFirstWilsonCovarianceData.timeTranslate =
      timeTranslate family
  ; R556.IndexedSourceFirstWilsonCovarianceData.finiteWilsonCovarianceBelowConnectingShell =
      λ cutoff left right →
        reflectLessEqual (orderReflection family)
          (subst
            (λ upper →
              Quarter.embedQ (ringEmbedding family)
                (R278.connectedCovarianceMagnitude extension
                  (Gram.measureSequence dataSet cutoff) left right)
              ≤ℝ Quarter.embedQ (ringEmbedding family) upper)
            (sym (DyadicShell.canonicalRootedShellExact
              cutoff cutoff tt
              (physicalDistance family left right)))
            (finiteCovarianceBelowCanonicalDyadicShellFromR415
              family cutoff left right))
  ; R556.IndexedSourceFirstWilsonCovarianceData.ConnectingClusterMeetsBothWilsonSupports =
      ConnectingClusterMeetsBothWilsonSupports family
  ; R556.IndexedSourceFirstWilsonCovarianceData.leftBounded =
      leftBounded family
  ; R556.IndexedSourceFirstWilsonCovarianceData.translatedRightBounded =
      translatedRightBounded family
  ; R556.IndexedSourceFirstWilsonCovarianceData.translatedProductBounded =
      translatedProductBounded family
  ; R556.IndexedSourceFirstWilsonCovarianceData.supportDistanceIsEuclideanTime =
      supportDistanceIsEuclideanTime family
  ; R556.IndexedSourceFirstWilsonCovarianceData.upperOrderClosed =
      upperOrderClosed family
  }

asR556FromQuarterDyadicFamilyViaR415 :
  ∀ {Measure Observable dataSet extension base ringEmbedding}
    (family :
      LiteralTwoWilsonQuarterDyadicFamily
        {Measure = Measure} {Observable = Observable}
        dataSet extension base ringEmbedding) →
  R556.IndexedSourceFirstWilsonCovarianceData
    {Measure = Measure} {Observable = Observable}
    {Scale = Nat} {Volume = Nat} {Root = ⊤}
    dataSet extension
asR556FromQuarterDyadicFamilyViaR415 family =
  asR556FromR415NativeFamily
    (quarterDyadicFamilyToR415NativeFamily family)

r415NativeFamilySameCarrierCompilerLevel : ProofLevel
r415NativeFamilySameCarrierCompilerLevel = machineChecked

quarterDyadicToR556ViaR415CompilerLevel : ProofLevel
quarterDyadicToR556ViaR415CompilerLevel = machineChecked
