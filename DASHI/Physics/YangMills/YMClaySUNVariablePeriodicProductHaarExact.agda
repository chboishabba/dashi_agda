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
open import Data.Vec.Base using (Vec; []; _∷_)
import Data.Product.Base as Pair
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym; subst)
open import DASHI.Foundations.RealAnalysisAxioms using
  (ℝ; 0ℝ; 1ℝ; _+ℝ_; _*ℝ_; -ℝ_; _≤ℝ_; _<ℝ_; _/ℝ_; mulOneʳ; mulNonnegative; divℝ-nonnegative; strictToNonnegative;
   divℝ-le-one; divℝ-one-le; divℝ-nonpositive; ≤ℝ-refl; ≤ℝ-antisym; mulZeroʳ; mulZeroˡ; *-distribˡ-+; *-assoc; *-comm; mulMonotoneNonnegative; _-ℝ_)

import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.CompactLieGroupCore as Core
import DASHI.Physics.YangMills.CompactLieAnalyticPackage as Analytic
import DASHI.Physics.YangMills.YMClayE1VariableCutoffCylinderLimitExact as E1
import DASHI.Physics.YangMills.YMClayNativePositiveBondEnumerationVectorExact as Codec
import DASHI.Physics.YangMills.YMClayNativeFiniteGaugeVectorNaturalitySafeExact as Safe
import DASHI.Physics.YangMills.BalabanPeriodicTorus4Carrier as Torus
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicBondPathBianchiExact as Bond
import DASHI.Physics.YangMills.YMClaySUNVariablePeriodicBondPointwiseExact as Pointwise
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





  -- Bundle I: vector-valued test coordinates use the SAME original
  -- admitted Wilson weight and positive unit partition. No legacy
  -- total-function Haar authority, arbitrary divide, or new measure.
  vectorWeightedMark : (Vec Carrier linkCount → ℝ) → Vec Carrier linkCount → ℝ
  vectorWeightedMark F v = weight v *ℝ F v

  vectorExpectation :
    (denominator : H.ProductAdmitted linkCount weight) →
    (F : Vec Carrier linkCount → ℝ) →
    H.ProductAdmitted linkCount (vectorWeightedMark F) → ℝ
  vectorExpectation denominator F admitted =
    H.admittedIntegral linkCount (vectorWeightedMark F) admitted /ℝ
      partition denominator

  vectorExpectationIsDecoded :
    H.OneExtensional →
    (denominator : H.ProductAdmitted linkCount weight) →
    (F : Variable.GroupPeriodicLinks groupHere n → ℝ) →
    (pv : H.ProductAdmitted linkCount
      (vectorWeightedMark (λ v → F (Codec.decodeOriginalBonds (suc n) v)))) →
    (pf : H.ProductAdmitted linkCount (weightedMark F)) →
    vectorExpectation denominator (λ v → F (Codec.decodeOriginalBonds (suc n) v)) pv
    ≡ expectation denominator F pf
  vectorExpectationIsDecoded ext denominator F pv pf =
    cong (λ mass → mass /ℝ partition denominator)
      (H.admittedCongruent ext linkCount _ _ pv pf (λ v → refl))

  -- The actual original weighted permutation, with each intermediate
  -- integrand admitted. The reindexing and density law must concern this
  -- literal source (e.g. original native spatial C3), not product Haar
  -- alone. Pullback proof is evaluated on the actual positive-link vector.
  admittedVectorExpectationReindex :
    H.OneExtensional → H.OneSwap →
    (denominator : H.ProductAdmitted linkCount weight) →
    (p : Product.LinkPermutation linkCount) →
    (rotate : Vec Carrier linkCount → Vec Carrier linkCount) →
    (∀ v → Product.permuteLinks p v ≡ rotate v) →
    (∀ v → weight (rotate v) ≡ weight v) →
    (F : Vec Carrier linkCount → ℝ) →
    (pf : H.ProductAdmitted linkCount (vectorWeightedMark F)) →
    (pr : H.ProductAdmitted linkCount (vectorWeightedMark (λ v → F (rotate v)))) →
    (pp : H.ProductAdmitted linkCount
      (λ v → vectorWeightedMark F (Product.permuteLinks p v))) →
    H.PermutationAdmission p (vectorWeightedMark F) pf
      (λ v → vectorWeightedMark F (Product.permuteLinks p v)) pp →
    vectorExpectation denominator (λ v → F (rotate v)) pr
    ≡ vectorExpectation denominator F pf
  admittedVectorExpectationReindex ext swap denominator p rotate matches density F pf pr pp perm =
    cong (λ mass → mass /ℝ partition denominator)
      (trans
        (H.admittedCongruent ext linkCount _ _ pr pp
          (λ v → trans
            (cong (λ w → w *ℝ F (rotate v)) (sym (density v)))
            (cong (vectorWeightedMark F) (sym (matches v)))))
        (H.admittedPermutationInvariant ext swap perm))

  -- A complex-valued cylinder is represented by its real and imaginary
  -- components. This is not a real-valued basis plus complex coefficients.
  -- Admission of both components is explicit; the denominator is shared.
  -- The actual complex field algebra and RP square inequality remain
  -- separate semantics, not inferred from this pair representation.
  complexVectorExpectation :
    (denominator : H.ProductAdmitted linkCount weight) →
    (F : Vec Carrier linkCount → Pair._×_ ℝ ℝ) →
    H.ProductAdmitted linkCount (vectorWeightedMark (λ v → Pair.proj₁ (F v))) →
    H.ProductAdmitted linkCount (vectorWeightedMark (λ v → Pair.proj₂ (F v))) →
    Pair._×_ ℝ ℝ
  complexVectorExpectation denominator F pre pim =
    Pair._,_
      (vectorExpectation denominator (λ v → Pair.proj₁ (F v)) pre)
      (vectorExpectation denominator (λ v → Pair.proj₂ (F v)) pim)

  -- The admitted gauge law uses precisely the safe original bond-vector
  -- codec. The group association convention is the only transport.
  originalTarget : Torus.PositiveBond (suc n) → Torus.periodicTorus4Definition (suc n)
  originalTarget (Torus.pair site axis) = Bond.positiveStep site axis

  admittedVectorMatchesSafe :
    ∀ {k} (l r v : Vec Carrier k) →
    H.translateVector l r v ≡ Safe.vectorGauge (suc n) groupHere originalTarget l r v
  admittedVectorMatchesSafe [] [] [] = refl
  admittedVectorMatchesSafe (l ∷ ls) (r ∷ rs) (x ∷ xs) =
    cong₂ _∷_ (Core.multiplyAssociative groupHere l x r)
      (admittedVectorMatchesSafe ls rs xs)

  admittedGaugeDecodeAt :
    ∀ gamma v bond →
    Variable.periodicGroupGaugeTransform groupHere n
      (Codec.decodeOriginalBonds (suc n) v) gamma bond
    ≡ Codec.decodeOriginalBonds (suc n)
        (H.translateVector (Safe.leftVector (suc n) groupHere originalTarget gamma) (Safe.rightVector (suc n) groupHere originalTarget gamma) v) bond
  admittedGaugeDecodeAt gamma v bond =
    trans (Safe.originalGaugeDecodedAt (suc n) groupHere originalTarget gamma v bond)
      (cong (λ vec → Codec.decodeOriginalBonds (suc n) vec bond)
        (sym (admittedVectorMatchesSafe (Safe.leftVector (suc n) groupHere originalTarget gamma) (Safe.rightVector (suc n) groupHere originalTarget gamma) v)))

  admittedNormalizedGaugeInvariant :
    H.OneBilateral →
    (denominator : H.ProductAdmitted linkCount weight) →
    (mark : Variable.GroupPeriodicLinks groupHere n → ℝ) →
    (∀ left right →
      Pointwise.groupVariableBondPointwise groupHere n left right → mark left ≡ mark right) →
    (gamma : Variable.GroupPeriodicGauge groupHere n) →
    (pm : H.ProductAdmitted linkCount (weightedMark mark)) →
    (pt : H.ProductAdmitted linkCount (weightedMark (λ links →
      mark (Variable.periodicGroupGaugeTransform groupHere n links gamma)))) →
    expectation denominator (λ links →
      mark (Variable.periodicGroupGaugeTransform groupHere n links gamma)) pt
    ≡ expectation denominator mark pm
  admittedNormalizedGaugeInvariant bilateral denominator mark ext gamma pm pt =
    cong (λ mass → mass /ℝ partition denominator)
      (H.admittedGaugeVectorInvariant bilateral linkCount
        (Safe.leftVector (suc n) groupHere originalTarget gamma) (Safe.rightVector (suc n) groupHere originalTarget gamma) _ _ pm pt
        (λ v →
          let links = Codec.decodeOriginalBonds (suc n) v
              transformed = Variable.periodicGroupGaugeTransform groupHere n links gamma
              reindexed = Codec.decodeOriginalBonds (suc n)
                (H.translateVector (Safe.leftVector (suc n) groupHere originalTarget gamma) (Safe.rightVector (suc n) groupHere originalTarget gamma) v)
              same = admittedGaugeDecodeAt gamma v
              weightSame = trans
                (sym (Variable.periodicGroupGibbsDensityGaugeInvariant
                  groupHere value classValue exponential n beta links gamma))
                (Pointwise.groupVariableGibbsDensityPointwise
                  groupHere value classValue exponential n beta transformed reindexed same)
          in cong₂ _*ℝ_ weightSame (ext transformed reindexed same)))

------------------------------------------------------------------------
-- Same original finite source, now in the EXISTING selected E1 consumer.
-- Cutoff is an explicit trajectory (e.g. even tori); beta is indexed by
-- that trajectory. No all-function Haar or all-sequence limit authority.
-- Ordinary positive-denominator linear division laws are the real-field
-- input, not a false positivity law for arbitrary nonzero denominators.
------------------------------------------------------------------------
module AdmittedWilsonE1
    {Carrier : Set}
    (groupHere : Core.Group Carrier)
    (value : Carrier → ℝ)
    (classValue : Gauge.ClassFunction groupHere value)
    (exponential : Exp.StrictPositiveRealExponential)
    (cutoff : Nat → Nat)
    (beta : Nat → ℝ)
    (haar : Analytic.NormalizedHaarTheory groupHere)
  where

  private
    module H = Product.AdmittedHaarProduct haar
    module W (stage : Nat) = AdmittedGroupWilson groupHere value classValue
      exponential (cutoff stage) (beta stage) haar

  Configuration : Nat → Set
  Configuration stage = Variable.GroupPeriodicLinks groupHere (cutoff stage)

  Measure : Nat → Set
  Measure stage = H.ProductAdmitted (W.linkCount stage) (W.weight stage)

  record SelectedTests : Set₁ where
    field
      Observable : Set
      realization : E1.CylinderRealization Configuration Observable ℝ
      weightAdmitted : ∀ stage → Measure stage
      testAdmitted : ∀ stage observable →
        H.ProductAdmitted (W.linkCount stage)
          (W.weightedMark stage (E1.realization realization stage observable))
      zeroMeaning : ∀ stage links →
        E1.realization realization stage (E1.zeroObservable realization) links ≡ 0ℝ
      oneMeaning : ∀ stage links →
        E1.realization realization stage (E1.oneObservable realization) links ≡ 1ℝ
      addMeaning : ∀ stage f g links →
        E1.realization realization stage (E1.addObservable realization f g) links ≡
          E1.realization realization stage f links +ℝ E1.realization realization stage g links
      scaleMeaning : ∀ stage a f links →
        E1.realization realization stage (E1.scalarObservable realization a f) links ≡
          a *ℝ E1.realization realization stage f links
      Positive : Observable → Set
      positiveMeaning : ∀ stage observable → Positive observable →
        ∀ links → 0ℝ ≤ℝ E1.realization realization stage observable links

  open SelectedTests public

  finiteMoment : (s : SelectedTests) → Nat → Observable s → ℝ
  finiteMoment s stage observable = W.expectation stage (weightAdmitted s stage)
    (E1.realization (realization s) stage observable) (testAdmitted s stage observable)

  module FiniteLaws
      (ext : H.OneExtensional)
      (add : H.OneAdd)
      (scale : H.OneScale)
      (positive : H.OneNonnegative)
      (strict : H.OneStrictlyPositive)
      (divideAdd : ∀ a b z → 0ℝ <ℝ z →
        (a +ℝ b) /ℝ z ≡ a /ℝ z +ℝ b /ℝ z)
      (divideScale : ∀ a b z → 0ℝ <ℝ z →
        (a *ℝ b) /ℝ z ≡ a *ℝ (b /ℝ z))
    where

    finiteZero : ∀ s stage → finiteMoment s stage (E1.zeroObservable (realization s)) ≡ 0ℝ
    finiteZero s stage =
      let z = W.partition stage (weightAdmitted s stage)
          pos = W.partitionPositive stage strict (weightAdmitted s stage)
          massZero = trans
            (H.admittedScale scale (W.linkCount stage) 0ℝ
              (W.weight stage) _ (weightAdmitted s stage)
              (testAdmitted s stage (E1.zeroObservable (realization s)))
              (λ v → trans
                (cong (W.weight stage v *ℝ_)
                  (zeroMeaning s stage (Codec.decodeOriginalBonds (suc (cutoff stage)) v)))
                (trans (mulZeroʳ (W.weight stage v)) (sym (mulZeroˡ (W.weight stage v))))))
            (mulZeroˡ z)
      in trans (cong (λ mass → mass /ℝ z) massZero)
        (≤ℝ-antisym (divℝ-nonpositive ≤ℝ-refl pos) (divℝ-nonnegative ≤ℝ-refl pos))

    finiteOne : ∀ s stage → finiteMoment s stage (E1.oneObservable (realization s)) ≡ 1ℝ
    finiteOne s stage =
      let z = W.partition stage (weightAdmitted s stage)
          pos = W.partitionPositive stage strict (weightAdmitted s stage)
          massOne = H.admittedCongruent ext (W.linkCount stage) _ _
            (testAdmitted s stage (E1.oneObservable (realization s))) (weightAdmitted s stage)
            (λ v → trans
              (cong (W.weight stage v *ℝ_)
                (oneMeaning s stage (Codec.decodeOriginalBonds (suc (cutoff stage)) v)))
              (mulOneʳ (W.weight stage v)))
      in trans (cong (λ mass → mass /ℝ z) massOne)
        (≤ℝ-antisym (divℝ-le-one ≤ℝ-refl pos) (divℝ-one-le ≤ℝ-refl pos))

    finiteAdd : ∀ s stage f g →
      finiteMoment s stage (E1.addObservable (realization s) f g) ≡
        finiteMoment s stage f +ℝ finiteMoment s stage g
    finiteAdd s stage f g =
      let z = W.partition stage (weightAdmitted s stage)
          pos = W.partitionPositive stage strict (weightAdmitted s stage)
          mf = W.numerator stage (E1.realization (realization s) stage f) (testAdmitted s stage f)
          mg = W.numerator stage (E1.realization (realization s) stage g) (testAdmitted s stage g)
          massAdd = H.admittedAdd add (W.linkCount stage) _ _ _
            (testAdmitted s stage f) (testAdmitted s stage g)
            (testAdmitted s stage (E1.addObservable (realization s) f g))
            (λ v → trans
              (cong (W.weight stage v *ℝ_)
                (addMeaning s stage f g (Codec.decodeOriginalBonds (suc (cutoff stage)) v)))
              (*-distribˡ-+ (W.weight stage v) _ _))
      in trans (cong (λ mass → mass /ℝ z) massAdd) (divideAdd mf mg z pos)

    finiteScale : ∀ s stage a f →
      finiteMoment s stage (E1.scalarObservable (realization s) a f) ≡
        a *ℝ finiteMoment s stage f
    finiteScale s stage a f =
      let z = W.partition stage (weightAdmitted s stage)
          pos = W.partitionPositive stage strict (weightAdmitted s stage)
          mf = W.numerator stage (E1.realization (realization s) stage f) (testAdmitted s stage f)
          massScale = H.admittedScale scale (W.linkCount stage) a _ _
            (testAdmitted s stage f) (testAdmitted s stage (E1.scalarObservable (realization s) a f))
            (λ v → let x = E1.realization (realization s) stage f
                             (Codec.decodeOriginalBonds (suc (cutoff stage)) v)
                       w = W.weight stage v
                   in trans (cong (w *ℝ_)
                        (scaleMeaning s stage a f (Codec.decodeOriginalBonds (suc (cutoff stage)) v)))
                      (trans (sym (*-assoc w a x))
                        (trans (cong (λ q → q *ℝ x) (*-comm w a)) (*-assoc a w x))))
      in trans (cong (λ mass → mass /ℝ z) massScale) (divideScale a mf z pos)

    finitePositive : ∀ s stage f → Positive s f → 0ℝ ≤ℝ finiteMoment s stage f
    finitePositive s stage f nn =
      W.expectationPositive stage positive strict (weightAdmitted s stage)
        (E1.realization (realization s) stage f) (testAdmitted s stage f)
        (positiveMeaning s stage f nn)

    -- Only actual selected convergence is supplied. The entire finite
    -- normalization and order algebra above is derived on the same source.
    asSelectedE1 :
      (s : SelectedTests)
      (laws : E1.SelectedScalarConvergence ℝ) →
      0ℝ ≡ E1.zero laws → 1ℝ ≡ E1.one laws →
      (∀ x y → x +ℝ y ≡ E1.add laws x y) →
      (∀ x y → x *ℝ y ≡ E1.multiply laws x y) →
      (∀ x → 0ℝ ≤ℝ x → E1.Nonnegative laws x) →
      (limit : Observable s → ℝ) →
      (∀ f → E1.Converges laws (λ stage → finiteMoment s stage f) (limit f)) →
      E1.ActualVariableCutoffCylinderFamily Configuration Measure
        (Observable s) ℝ (realization s) laws
    asSelectedE1 s laws zeroEq oneEq addEq scaleEq nonnegative limit converges = record
      { finitePhysicalMeasure = weightAdmitted s
      ; Admitted = λ stage measure mark →
          H.ProductAdmitted (W.linkCount stage) (W.weightedMark stage mark)
      ; originalNormalizedExpectation = W.expectation
      ; selectedAdmission = testAdmitted s
      ; finiteExpectation = finiteMoment s
      ; finiteExpectationIsOriginalWilson = λ _ _ → refl
      ; finiteZero = λ stage → trans (finiteZero s stage) zeroEq
      ; finiteOne = λ stage → trans (finiteOne s stage) oneEq
      ; finiteAdd = λ stage f g → trans (finiteAdd s stage f g)
          (addEq (finiteMoment s stage f) (finiteMoment s stage g))
      ; finiteScale = λ stage a f → trans (finiteScale s stage a f)
          (scaleEq a (finiteMoment s stage f))
      ; PositiveCylinder = Positive s
      ; finitePositive = λ stage f nn → nonnegative _ (finitePositive s stage f nn)
      ; continuumExpectation = limit
      ; originalWilsonConverges = converges
      }
