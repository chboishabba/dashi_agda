module DASHI.Physics.YangMills.YangMillsPhysicalFiniteMeasureCylinderAlgebraExact where

------------------------------------------------------------------------
-- LITERAL FINITE YM MEASURE -> CYLINDER NUMERATOR ALGEBRA
--
-- On the physical carrier, cylinder observables are literal functions on the
-- finite configuration space.  Haar-integral linearity plus positivity of the
-- density derives the unnormalized numerator algebra used by the normalized
-- cylinder-limit theorem.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (cong; subst; sym; trans)

open import DASHI.Foundations.RealAnalysisAxioms using
  (ℝ; 0ℝ; 1ℝ; _+ℝ_; _*ℝ_; _≤ℝ_;
   ≤ℝ-refl; mulMonotoneNonnegative;
   mulZeroˡ; mulZeroʳ; mulOneʳ;
   *-assoc; *-comm; *-distribˡ-+;
   _-ℝ_; _/ℝ_; _<ℝ_; absℝ; absMul; absNonnegative;
   subNonnegative; subAddCancel; +-comm; +-identityʳ; +-mono-≤;
   divℝ-nonnegative; divℝ-le-one)
open import DASHI.Physics.YangMills.CompactLieProofLevel
import DASHI.Physics.YangMills.YangMillsClayPinnedPhysicalCarriersExact as Physical

zeroObservable :
  ∀ {Configuration : Set} → Configuration → ℝ
zeroObservable _ = 0ℝ

oneObservable :
  ∀ {Configuration : Set} → Configuration → ℝ
oneObservable _ = 1ℝ

addObservable :
  ∀ {Configuration : Set} →
  (Configuration → ℝ) →
  (Configuration → ℝ) →
  Configuration → ℝ
addObservable left right configuration =
  left configuration +ℝ right configuration

scaleObservable :
  ∀ {Configuration : Set} →
  ℝ →
  (Configuration → ℝ) →
  Configuration → ℝ
scaleObservable scalar observable configuration =
  scalar *ℝ observable configuration

PointwiseNonnegative :
  ∀ {Configuration : Set} →
  (Configuration → ℝ) → Set
PointwiseNonnegative observable =
  ∀ configuration → 0ℝ ≤ℝ observable configuration

record PhysicalFiniteMeasureIntegrationLaws
    {Configuration : Set}
    (measure :
      Physical.PhysicalFiniteYMMeasure Configuration ℝ) : Set₁ where
  field
    densityNonnegative :
      ∀ configuration →
      0ℝ ≤ℝ Physical.density measure configuration

    haarIntegralCongruent :
      ∀ left right →
      (∀ configuration → left configuration ≡ right configuration) →
      Physical.haarIntegral measure left
      ≡ Physical.haarIntegral measure right

    haarIntegralZero :
      Physical.haarIntegral measure zeroObservable ≡ 0ℝ

    haarIntegralAdd :
      ∀ left right →
      Physical.haarIntegral measure (addObservable left right)
      ≡
      Physical.haarIntegral measure left
        +ℝ Physical.haarIntegral measure right

    haarIntegralScale :
      ∀ scalar observable →
      Physical.haarIntegral measure
        (scaleObservable scalar observable)
      ≡
      scalar *ℝ Physical.haarIntegral measure observable

    haarIntegralPositive :
      ∀ observable →
      PointwiseNonnegative observable →
      0ℝ ≤ℝ Physical.haarIntegral measure observable

    partitionFunctionIsDensityIntegral :
      Physical.partitionFunction measure
      ≡
      Physical.haarIntegral measure
        (Physical.density measure)

open PhysicalFiniteMeasureIntegrationLaws public

unnormalizedNumerator :
  ∀ {Configuration : Set} →
  Physical.PhysicalFiniteYMMeasure Configuration ℝ →
  (Configuration → ℝ) → ℝ
unnormalizedNumerator measure observable =
  Physical.haarIntegral measure
    (λ configuration →
      Physical.density measure configuration
      *ℝ observable configuration)

densityTimesZero :
  ∀ {Configuration}
    (measure : Physical.PhysicalFiniteYMMeasure Configuration ℝ)
    configuration →
  Physical.density measure configuration
    *ℝ zeroObservable configuration
  ≡ 0ℝ
densityTimesZero measure configuration =
  mulZeroʳ (Physical.density measure configuration)

densityTimesOne :
  ∀ {Configuration}
    (measure : Physical.PhysicalFiniteYMMeasure Configuration ℝ)
    configuration →
  Physical.density measure configuration
    *ℝ oneObservable configuration
  ≡ Physical.density measure configuration
densityTimesOne measure configuration =
  mulOneʳ (Physical.density measure configuration)

densityTimesAdd :
  ∀ {Configuration}
    (measure : Physical.PhysicalFiniteYMMeasure Configuration ℝ)
    left right configuration →
  Physical.density measure configuration
    *ℝ addObservable left right configuration
  ≡
  addObservable
    (λ x → Physical.density measure x *ℝ left x)
    (λ x → Physical.density measure x *ℝ right x)
    configuration
densityTimesAdd measure left right configuration =
  *-distribˡ-+
    (Physical.density measure configuration)
    (left configuration)
    (right configuration)

densityTimesScale :
  ∀ {Configuration}
    (measure : Physical.PhysicalFiniteYMMeasure Configuration ℝ)
    scalar observable configuration →
  Physical.density measure configuration
    *ℝ scaleObservable scalar observable configuration
  ≡
  scaleObservable scalar
    (λ x → Physical.density measure x *ℝ observable x)
    configuration
densityTimesScale measure scalar observable configuration =
  trans
    (sym
      (*-assoc
        (Physical.density measure configuration)
        scalar
        (observable configuration)))
    (trans
      (cong
        (λ coefficient →
          coefficient *ℝ observable configuration)
        (*-comm
          (Physical.density measure configuration)
          scalar))
      (*-assoc
        scalar
        (Physical.density measure configuration)
        (observable configuration)))

densityTimesNonnegativeObservable :
  ∀ {Configuration}
    {measure : Physical.PhysicalFiniteYMMeasure Configuration ℝ} →
  PhysicalFiniteMeasureIntegrationLaws measure →
  (observable : Configuration → ℝ) →
  PointwiseNonnegative observable →
  PointwiseNonnegative
    (λ configuration →
      Physical.density measure configuration
      *ℝ observable configuration)
densityTimesNonnegativeObservable {measure = measure} laws observable observableNN configuration =
  subst
    (λ lower →
      lower
      ≤ℝ
      Physical.density measure configuration
        *ℝ observable configuration)
    (mulZeroˡ 0ℝ)
    (mulMonotoneNonnegative
      {a = 0ℝ}
      {b = Physical.density measure configuration}
      {c = 0ℝ}
      {d = observable configuration}
      ≤ℝ-refl
      (densityNonnegative laws configuration)
      ≤ℝ-refl
      (observableNN configuration))

numeratorZero :
  ∀ {Configuration}
    {measure : Physical.PhysicalFiniteYMMeasure Configuration ℝ}
    (laws : PhysicalFiniteMeasureIntegrationLaws measure) →
  unnormalizedNumerator measure zeroObservable ≡ 0ℝ
numeratorZero {measure = measure} laws =
  trans
    (haarIntegralCongruent laws
      (λ configuration →
        Physical.density measure configuration
          *ℝ zeroObservable configuration)
      zeroObservable
      (densityTimesZero measure))
    (haarIntegralZero laws)

numeratorOneIsPartitionFunction :
  ∀ {Configuration}
    {measure : Physical.PhysicalFiniteYMMeasure Configuration ℝ}
    (laws : PhysicalFiniteMeasureIntegrationLaws measure) →
  unnormalizedNumerator measure oneObservable
  ≡ Physical.partitionFunction measure
numeratorOneIsPartitionFunction {measure = measure} laws =
  trans
    (haarIntegralCongruent laws
      (λ configuration →
        Physical.density measure configuration
          *ℝ oneObservable configuration)
      (Physical.density measure)
      (densityTimesOne measure))
    (sym (partitionFunctionIsDensityIntegral laws))

numeratorAdd :
  ∀ {Configuration}
    {measure : Physical.PhysicalFiniteYMMeasure Configuration ℝ}
    (laws : PhysicalFiniteMeasureIntegrationLaws measure)
    left right →
  unnormalizedNumerator measure (addObservable left right)
  ≡
  unnormalizedNumerator measure left
    +ℝ unnormalizedNumerator measure right
numeratorAdd {measure = measure} laws left right =
  trans
    (haarIntegralCongruent laws
      (λ configuration →
        Physical.density measure configuration
          *ℝ addObservable left right configuration)
      (addObservable
        (λ x → Physical.density measure x *ℝ left x)
        (λ x → Physical.density measure x *ℝ right x))
      (densityTimesAdd measure left right))
    (haarIntegralAdd laws
      (λ x → Physical.density measure x *ℝ left x)
      (λ x → Physical.density measure x *ℝ right x))

numeratorScale :
  ∀ {Configuration}
    {measure : Physical.PhysicalFiniteYMMeasure Configuration ℝ}
    (laws : PhysicalFiniteMeasureIntegrationLaws measure)
    scalar observable →
  unnormalizedNumerator measure (scaleObservable scalar observable)
  ≡
  scalar *ℝ unnormalizedNumerator measure observable
numeratorScale {measure = measure} laws scalar observable =
  trans
    (haarIntegralCongruent laws
      (λ configuration →
        Physical.density measure configuration
          *ℝ scaleObservable scalar observable configuration)
      (scaleObservable scalar
        (λ x →
          Physical.density measure x *ℝ observable x))
      (densityTimesScale measure scalar observable))
    (haarIntegralScale laws scalar
      (λ x → Physical.density measure x *ℝ observable x))

numeratorPositive :
  ∀ {Configuration}
    {measure : Physical.PhysicalFiniteYMMeasure Configuration ℝ}
    (laws : PhysicalFiniteMeasureIntegrationLaws measure)
    observable →
  PointwiseNonnegative observable →
  0ℝ ≤ℝ unnormalizedNumerator measure observable
numeratorPositive laws observable observableNN =
  haarIntegralPositive laws _
    (densityTimesNonnegativeObservable laws observable observableNN)

physicalFiniteMeasureCylinderAlgebraCompilerLevel : ProofLevel
physicalFiniteMeasureCylinderAlgebraCompilerLevel = machineChecked

-- Actual finite-measure inputs: positivity and Haar integration laws.
literalFiniteHaarIntegrationLawsLevel : ProofLevel
literalFiniteHaarIntegrationLawsLevel = conditional

------------------------------------------------------------------------
-- Quantitative finite moment bound on the actual normalized source.
-- No total limit or positivity of division by arbitrary nonzero reals.
-- Haar laws remain conditional on the admitted integrable test domain.
------------------------------------------------------------------------

numeratorCongruent :
  ∀ {Configuration}
    {measure : Physical.PhysicalFiniteYMMeasure Configuration ℝ}
    (laws : PhysicalFiniteMeasureIntegrationLaws measure)
    (left right : Configuration → ℝ) →
    (∀ x → left x ≡ right x) →
    unnormalizedNumerator measure left ≡ unnormalizedNumerator measure right
numeratorCongruent {measure = measure} laws left right same =
  haarIntegralCongruent laws _ _
    (λ x → cong (λ value → Physical.density measure x *ℝ value) (same x))

numeratorMonotone :
  ∀ {Configuration}
    {measure : Physical.PhysicalFiniteYMMeasure Configuration ℝ}
    (laws : PhysicalFiniteMeasureIntegrationLaws measure)
    (left right : Configuration → ℝ) →
    (∀ x → left x ≤ℝ right x) →
    unnormalizedNumerator measure left ≤ℝ unnormalizedNumerator measure right
numeratorMonotone {measure = measure} laws left right ordered =
  let
    difference = λ x → right x -ℝ left x
    leftMass = unnormalizedNumerator measure left
    diffMass = unnormalizedNumerator measure difference
    rightMass = unnormalizedNumerator measure right
    diffNN : 0ℝ ≤ℝ diffMass
    diffNN = numeratorPositive laws difference
      (λ x → subNonnegative (ordered x))
    sumEq : leftMass +ℝ diffMass ≡ rightMass
    sumEq = trans (sym (numeratorAdd laws left difference))
      (numeratorCongruent laws (addObservable left difference) right
        (λ x → trans (+-comm (left x) (difference x))
          (subAddCancel (right x) (left x))))
  in
  subst (λ upper → leftMass ≤ℝ upper) sumEq
    (subst (λ lower → lower ≤ℝ leftMass +ℝ diffMass)
      (+-identityʳ leftMass) (+-mono-≤ ≤ℝ-refl diffNN))

normalizedUnitMomentBounds :
  ∀ {Configuration}
    {measure : Physical.PhysicalFiniteYMMeasure Configuration ℝ}
    (laws : PhysicalFiniteMeasureIntegrationLaws measure) →
    0ℝ <ℝ Physical.partitionFunction measure →
    (observable : Configuration → ℝ) →
    PointwiseNonnegative observable →
    (∀ x → observable x ≤ℝ 1ℝ) →
    (0ℝ ≤ℝ (unnormalizedNumerator measure observable /ℝ Physical.partitionFunction measure))
    × ((unnormalizedNumerator measure observable /ℝ Physical.partitionFunction measure) ≤ℝ 1ℝ)
normalizedUnitMomentBounds {measure = measure} laws positive observable nonnegative upper =
  divℝ-nonnegative (numeratorPositive laws observable nonnegative) positive ,
  divℝ-le-one
    (subst (λ bound → unnormalizedNumerator measure observable ≤ℝ bound)
      (numeratorOneIsPartitionFunction laws)
      (numeratorMonotone laws observable oneObservable upper))
    positive

unitAbsoluteProductBound :
  ∀ left right →
  absℝ left ≤ℝ 1ℝ →
  absℝ right ≤ℝ 1ℝ →
  absℝ (left *ℝ right) ≤ℝ 1ℝ
unitAbsoluteProductBound left right leftBound rightBound =
  subst (λ upper → absℝ (left *ℝ right) ≤ℝ upper)
    (mulOneʳ 1ℝ)
    (subst (λ lower → lower ≤ℝ 1ℝ *ℝ 1ℝ)
      (sym (absMul left right))
      (mulMonotoneNonnegative (absNonnegative left) leftBound
        (absNonnegative right) rightBound))

normalizedUnitAbsolutePairMoment :
  ∀ {Configuration}
    {measure : Physical.PhysicalFiniteYMMeasure Configuration ℝ}
    (laws : PhysicalFiniteMeasureIntegrationLaws measure) →
    0ℝ <ℝ Physical.partitionFunction measure →
    (left right : Configuration → ℝ) →
    (∀ x → absℝ (left x) ≤ℝ 1ℝ) →
    (∀ x → absℝ (right x) ≤ℝ 1ℝ) →
    (unnormalizedNumerator measure (λ x → absℝ (left x *ℝ right x))
      /ℝ Physical.partitionFunction measure) ≤ℝ 1ℝ
normalizedUnitAbsolutePairMoment laws positive left right leftBound rightBound
  with normalizedUnitMomentBounds laws positive
    (λ x → absℝ (left x *ℝ right x)) (λ x → absNonnegative (left x *ℝ right x))
    (λ x → unitAbsoluteProductBound (left x) (right x) (leftBound x) (rightBound x))
... | _ , upper = upper
