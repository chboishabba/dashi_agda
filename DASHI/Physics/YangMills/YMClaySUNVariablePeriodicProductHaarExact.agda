module DASHI.Physics.YangMills.YMClaySUNVariablePeriodicProductHaarExact where

------------------------------------------------------------------------
-- R443 -> R445: ALL FINITE PERIODIC 4D CUT-OFFS, ONE-LINK PRODUCT HAAR.
--
-- At each actual periodic side (suc n), use the ORIGINAL SU(N) periodic
-- positive-bond field and literal six-positive-plane Wilson action.
-- Replace the previous arbitrary per-n full-field integration functional
-- with the already-proved inductive finite product of ONE selected
-- one-link functional. Derive its normalization, positivity, finite
-- integration algebra and strict Gibbs partition positivity for every n.
--
-- The vector decoder is deliberately visible. Its construction, the
-- correct number/order of native bonds, actual compact Borel Haar on a
-- measurable test algebra and changing-cutoff estimates remain OPEN.
-- This finite statement implies neither UV/IR convergence nor a Clay gap.
--
-- Original mathematics: Wilson (1974); Bałaban (1985); compact-group
-- Haar/Fubini. Existing DASHI product-Haar and periodic-action theorem
-- owners are reused, not redefined.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; suc)
open import Data.Vec.Base using (Vec)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym; subst)
open import DASHI.Foundations.RealAnalysisAxioms using
  (ℝ; 0ℝ; 1ℝ; _+ℝ_; _*ℝ_; -ℝ_; _≤ℝ_; _<ℝ_; _/ℝ_; mulOneʳ; mulNonnegative; divℝ-nonnegative; strictToNonnegative;
   divℝ-le-one; divℝ-nonpositive; ≤ℝ-refl; ≤ℝ-antisym; mulZeroʳ; *-distribˡ-+; *-assoc; *-comm; mulMonotoneNonnegative; _-ℝ_)

import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.CompactLieGroupCore as Core
import DASHI.Physics.YangMills.CompactLieAnalyticPackage as Analytic
import DASHI.Physics.YangMills.YMClayNativePositiveBondEnumerationVectorExact as Codec
import DASHI.Physics.YangMills.CompactLieLatticeGauge as Gauge
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceGaugeExact as Trace
import DASHI.Physics.YangMills.YMClaySUNVariablePeriodicGibbsGaugeExact as Variable
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Product
import DASHI.Physics.YangMills.YMClayFiniteProductHaarOrderedAlgebraExact as Ordered
import DASHI.Physics.YangMills.YMClaySUNMatrixProductHaarC3Exact as Congruence
import DASHI.Physics.YangMills.YMClayStrictPositiveRealExponentialCoreExact as Exp
import DASHI.Physics.YangMills.YangMillsClayPinnedPhysicalCarriersExact as Physical
import DASHI.Physics.YangMills.YangMillsPhysicalFiniteMeasureCylinderAlgebraExact as Finite

module GroupProduct
    {Carrier : Set} {linkCount : Nat}
    (groupHere : Core.Group Carrier)
    (value : Carrier → ℝ)
    (classValue : Gauge.ClassFunction groupHere value)
    (exponential : Exp.StrictPositiveRealExponential)
    (n : Nat) (beta : ℝ)
    (oneLink : Product.OneLinkProductHaar Carrier)
    (decode :
      Vec Carrier linkCount →
      Variable.GroupPeriodicLinks groupHere n)
    (divide : ℝ → ℝ → ℝ)
  where

  -- The per-cutoff integral is no longer an arbitrary independent input.
  -- This is the original link carrier, reached through a visible decoder.
  periodicProductHaar :
    (Variable.GroupPeriodicLinks groupHere n → ℝ) → ℝ
  periodicProductHaar observable =
    Product.productIntegral oneLink (λ links → observable (decode links))

  periodicProductFiniteMeasure :
    Physical.PhysicalFiniteYMMeasure
      (Variable.GroupPeriodicLinks groupHere n) ℝ
  periodicProductFiniteMeasure =
    Variable.periodicGroupFiniteGibbsMeasure
      groupHere value classValue exponential n beta periodicProductHaar divide

  -- Product normalization follows from one-link normalization at any
  -- finite linkCount, not from another all-link Haar axiom.
  periodicProductHaarUnit :
    periodicProductHaar (λ _ → 1ℝ) ≡ 1ℝ
  periodicProductHaarUnit =
    Product.productIntegralUnit {n = linkCount} oneLink

  -- Strict pointwise positivity uses the same native variable-n action.
  periodicActualDensityStrictPositive :
    ∀ links →
    0ℝ <ℝ Variable.periodicGroupGibbsDensity
      groupHere value classValue exponential n beta links
  periodicActualDensityStrictPositive links =
    Exp.expPositive exponential
      (-ℝ Variable.periodicGroupWilsonAction
        groupHere value classValue n beta links)

  -- A positive one-link integral on the selected test class implies
  -- that the *same* finite Wilson-Gibbs partition is strictly positive.
  -- There is no independent partition-nonzero assumption here.
  periodicProductPartitionStrictPositive :
    Ordered.OneLinkStrictlyPositiveIntegration oneLink →
    0ℝ <ℝ Physical.partitionFunction periodicProductFiniteMeasure
  periodicProductPartitionStrictPositive strict =
    Ordered.productIntegralStrictlyPositive oneLink strict
      (λ links →
        Variable.periodicGroupGibbsDensity
          groupHere value classValue exponential n beta (decode links))
      (λ links → periodicActualDensityStrictPositive (decode links))

  -- Every finite cylinder integration law is inherited from the SAME
  -- one-link source by induction. The scalar strict-to-weak step is
  -- explicit because the current legacy RealAnalysisAxioms facade does
  -- not contain that order theorem.
  periodicProductIntegrationLaws :
    (ordered : Ordered.OneLinkOrderedHaarAlgebra oneLink)
    (strictToWeak : ∀ {value} → 0ℝ <ℝ value → 0ℝ ≤ℝ value) →
    Finite.PhysicalFiniteMeasureIntegrationLaws
      periodicProductFiniteMeasure
  periodicProductIntegrationLaws ordered strictToWeak = record
    { densityNonnegative =
        λ links → strictToWeak (periodicActualDensityStrictPositive links)
    ; haarIntegralCongruent =
        λ left right equality →
          Congruence.productIntegralCongruent oneLink
            (λ vector → left (decode vector))
            (λ vector → right (decode vector))
            (λ vector → equality (decode vector))
    ; haarIntegralZero =
        Ordered.productIntegralZero {n = linkCount} oneLink ordered
    ; haarIntegralAdd =
        λ left right →
          Ordered.productIntegralAdd oneLink ordered
            (λ vector → left (decode vector))
            (λ vector → right (decode vector))
    ; haarIntegralScale =
        λ scalar observable →
          Ordered.productIntegralScale oneLink ordered scalar
            (λ vector → observable (decode vector))
    ; haarIntegralPositive =
        λ observable pointwise →
          Ordered.productIntegralPositive oneLink ordered
            (λ vector → observable (decode vector))
            (λ vector → pointwise (decode vector))
    ; partitionFunctionIsDensityIntegral =
        refl
    }

  periodicProductDensitySameObject :
    ∀ links →
    Physical.density periodicProductFiniteMeasure links
    ≡ Variable.periodicGroupGibbsDensity
        groupHere value classValue exponential n beta links
  periodicProductDensitySameObject links = refl

  periodicProductPartitionSameObject :
    Physical.partitionFunction periodicProductFiniteMeasure
    ≡ periodicProductHaar
        (Variable.periodicGroupGibbsDensity
          groupHere value classValue exponential n beta)
  periodicProductPartitionSameObject = refl


-- Original API, now specialized to the same product-integral proof.
module _
    {Matrix Complex : Set} {N linkCount : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (exponential : Exp.StrictPositiveRealExponential)
    (n : Nat) (beta : ℝ)
    (oneLink : Product.OneLinkProductHaar (SUN.SUNMatrixElement theory))
    (decode :
      Vec (SUN.SUNMatrixElement theory) linkCount →
      Variable.SUNPeriodicLinks theory n)
    (divide : ℝ → ℝ → ℝ)
  where

  open GroupProduct (SUN.sunMatrixGroup theory)
    (Trace.matrixWilsonValue traceData) (Trace.sunTraceClass traceData)
    exponential n beta oneLink decode divide public


------------------------------------------------------------------------
-- Literal Wilson density on the original complete positive-bond decoder,
-- now with an admitted compact Haar integration domain. No total integral
-- or total sequence limit occurs in this physical finite source.
------------------------------------------------------------------------
module AdmittedGroupWilson
    {Carrier : Set}
    (groupHere : Core.Group Carrier)
    (value : Carrier → ℝ)
    (classValue : Gauge.ClassFunction groupHere value)
    (exponential : Exp.StrictPositiveRealExponential)
    (n : Nat) (beta : ℝ)
    (haar : Analytic.NormalizedHaarTheory groupHere)
  where

  private
    module H = Product.AdmittedHaarProduct haar

  linkCount : Nat
  linkCount = Codec.originalPositiveBondCount (suc n)

  weight : Vec Carrier linkCount → ℝ
  weight vector =
    Variable.periodicGroupGibbsDensity groupHere value classValue exponential n beta
      (Codec.decodeOriginalBonds (suc n) vector)

  weightPositive : ∀ vector → 0ℝ <ℝ weight vector
  weightPositive vector = Exp.expPositive exponential
    (-ℝ Variable.periodicGroupWilsonAction groupHere value classValue n beta
      (Codec.decodeOriginalBonds (suc n) vector))

  weightedMark :
    (Variable.GroupPeriodicLinks groupHere n → ℝ) →
    Vec Carrier linkCount → ℝ
  weightedMark mark vector = weight vector *ℝ mark (Codec.decodeOriginalBonds (suc n) vector)

  partition : H.ProductAdmitted linkCount weight → ℝ
  partition admitted = H.admittedIntegral linkCount weight admitted

  partitionPositive :
    H.OneStrictlyPositive →
    (admitted : H.ProductAdmitted linkCount weight) →
    0ℝ <ℝ partition admitted
  partitionPositive strict admitted =
    H.admittedStrictlyPositive strict linkCount weight admitted weightPositive

  numerator :
    (mark : Variable.GroupPeriodicLinks groupHere n → ℝ) →
    H.ProductAdmitted linkCount (weightedMark mark) → ℝ
  numerator mark admitted = H.admittedIntegral linkCount (weightedMark mark) admitted

  expectation :
    (denominator : H.ProductAdmitted linkCount weight) →
    (mark : Variable.GroupPeriodicLinks groupHere n → ℝ) →
    H.ProductAdmitted linkCount (weightedMark mark) → ℝ
  expectation denominator mark admitted =
    numerator mark admitted /ℝ partition denominator

  unitNumeratorIsPartition :
    H.OneExtensional →
    (denominator : H.ProductAdmitted linkCount weight) →
    (unit : H.ProductAdmitted linkCount (weightedMark (λ _ → 1ℝ))) →
    numerator (λ _ → 1ℝ) unit ≡ partition denominator
  unitNumeratorIsPartition ext denominator unit =
    H.admittedCongruent ext linkCount _ _ unit denominator
      (λ vector → mulOneʳ (weight vector))

  expectationPositive :
    H.OneNonnegative → H.OneStrictlyPositive →
    (denominator : H.ProductAdmitted linkCount weight) →
    (mark : Variable.GroupPeriodicLinks groupHere n → ℝ) →
    (admitted : H.ProductAdmitted linkCount (weightedMark mark)) →
    (∀ links → 0ℝ ≤ℝ mark links) →
    0ℝ ≤ℝ expectation denominator mark admitted
  expectationPositive positive strict denominator mark admitted nn =
    divℝ-nonnegative
      (H.admittedNonnegative positive linkCount _ admitted
        (λ vector → mulNonnegative (strictToNonnegative (weightPositive vector))
          (nn (Codec.decodeOriginalBonds (suc n) vector))))
      (partitionPositive strict denominator)


  numeratorCongruent :
    H.OneExtensional → ∀ left right
      (pl : H.ProductAdmitted linkCount (weightedMark left))
      (pr : H.ProductAdmitted linkCount (weightedMark right)) →
    (∀ links → left links ≡ right links) →
    numerator left pl ≡ numerator right pr
  numeratorCongruent ext left right pl pr same =
    H.admittedCongruent ext linkCount _ _ pl pr
      (λ v → cong (weight v *ℝ_) (same (Codec.decodeOriginalBonds (suc n) v)))

  numeratorAdd :
    H.OneAdd → ∀ left right
      (pl : H.ProductAdmitted linkCount (weightedMark left))
      (pr : H.ProductAdmitted linkCount (weightedMark right))
      (ps : H.ProductAdmitted linkCount (weightedMark (λ links → left links +ℝ right links))) →
    numerator (λ links → left links +ℝ right links) ps ≡
      numerator left pl +ℝ numerator right pr
  numeratorAdd add left right pl pr ps =
    H.admittedAdd add linkCount _ _ _ pl pr ps
      (λ v → *-distribˡ-+ (weight v)
        (left (Codec.decodeOriginalBonds (suc n) v))
        (right (Codec.decodeOriginalBonds (suc n) v)))

  numeratorScale :
    H.OneScale → ∀ a mark
      (pm : H.ProductAdmitted linkCount (weightedMark mark))
      (ps : H.ProductAdmitted linkCount (weightedMark (λ links → a *ℝ mark links))) →
    numerator (λ links → a *ℝ mark links) ps ≡ a *ℝ numerator mark pm
  numeratorScale scale a mark pm ps =
    H.admittedScale scale linkCount a _ _ pm ps
      (λ v → trans (sym (*-assoc (weight v) a (mark (Codec.decodeOriginalBonds (suc n) v))))
        (trans (cong (λ u → u *ℝ mark (Codec.decodeOriginalBonds (suc n) v))
          (*-comm (weight v) a))
          (*-assoc a (weight v) (mark (Codec.decodeOriginalBonds (suc n) v)))))

  -- Uniform bounded moment on the actual admitted source. The difference
  -- is required to be admitted; for continuous marks it is continuous.
  expectationUnitUpper :
    H.OneAdd → H.OneNonnegative → H.OneStrictlyPositive →
    (denominator : H.ProductAdmitted linkCount weight) →
    (mark : Variable.GroupPeriodicLinks groupHere n → ℝ) →
    (pm : H.ProductAdmitted linkCount (weightedMark mark)) →
    H.ProductAdmitted linkCount (λ v → weight v -ℝ weightedMark mark v) →
    (∀ links → 0ℝ ≤ℝ mark links) →
    (∀ links → mark links ≤ℝ 1ℝ) →
    expectation denominator mark pm ≤ℝ 1ℝ
  expectationUnitUpper add positive strict denominator mark pm pd nn upper =
    divℝ-le-one
      (H.admittedMonotone add positive linkCount _ _ pm denominator pd
        (λ v → subst (λ bound → weightedMark mark v ≤ℝ bound)
          (mulOneʳ (weight v))
          (mulMonotoneNonnegative
            (strictToNonnegative (weightPositive v)) ≤ℝ-refl
            (nn (Codec.decodeOriginalBonds (suc n) v))
            (upper (Codec.decodeOriginalBonds (suc n) v)))))
      (partitionPositive strict denominator)
