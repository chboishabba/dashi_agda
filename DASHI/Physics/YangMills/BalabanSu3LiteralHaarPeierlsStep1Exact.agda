{-# OPTIONS --safe #-}

module DASHI.Physics.YangMills.BalabanSu3LiteralHaarPeierlsStep1Exact where

------------------------------------------------------------------------
-- Pillar 1 / Step 1: literal SU(3) single-configuration Peierls bound.
--
-- This owner consumes the actual matrix-link Wilson action and Gibbs
-- density.  It proves the pointwise monotone-exponential implication
--
--   epsilon <= S_beta(U)
--     ==> exp(-S_beta(U)) <= exp(-beta * epsilon).
--
-- The normalized product-Haar tail estimate is deliberately a separate
-- record: the repository has the literal Haar functional carrier, but the
-- required uniform measure estimate is not inferred from normalization.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Relation.Binary.PropositionalEquality using (subst)

open import DASHI.Foundations.RealAnalysisAxioms using
  ( ℝ; 0ℝ; 1ℝ; _*ℝ_; -ℝ_; _≤ℝ_
  ; mulMonotoneNonnegative; ≤ℝ-refl; ≤ℝ-trans; strictToNonnegative
  ; mulOneʳ; mulZeroʳ
  )
open import DASHI.Physics.YangMills.CompactLieProofLevel using
  ( ProofLevel; machineChecked; conditional
  )
import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceGaugeExact as Trace
import DASHI.Physics.YangMills.YMClaySUNMatrixSixPlaneGibbsDensityExact as Gibbs
import DASHI.Physics.YangMills.YMClaySUNMatrixNativeSignedWilsonExact as Native
import DASHI.Physics.YangMills.YMClayPhase2BConditionedSU3WilsonActivityExact as Conditioned

open Conditioned using
  ( DecayingRealExponential
  ; expRealDec
  ; expNegativeAntitone
  )

record LiteralSU3PointwiseLargeFieldWitness
    {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (exponential : DecayingRealExponential) : Set₁ where
  field
    beta : ℝ
    epsilon : ℝ
    links : Native.SUNSideFourLinks N theory

    betaNonnegative : 0ℝ ≤ℝ beta

    actionLowerBound :
      epsilon ≤ℝ
      Gibbs.nativeSUNWilsonAction theory traceData beta links

    -- The witness is intentionally source-native: the action above is the
    -- literal six-plane Wilson action on the actual matrix-link carrier.
    largeFieldPredicate : Set

open LiteralSU3PointwiseLargeFieldWitness public

literalSU3PointwisePeierlsBound :
  ∀ {Matrix Complex : Set} {N : Nat}
    {theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex}
    {traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory}
    (exponential : DecayingRealExponential)
    (witness : LiteralSU3PointwiseLargeFieldWitness
      theory traceData exponential) →
  Gibbs.nativeSUNWilsonGibbsDensity
      theory traceData
      (Conditioned.positive exponential) witness.beta witness.links
  ≤ℝ
  expRealDec exponential
    (-ℝ (witness.beta *ℝ witness.epsilon))
literalSU3PointwisePeierlsBound exponential witness =
  expNegativeAntitone exponential
    (mulMonotoneNonnegative
      (betaNonnegative witness)
      (actionLowerBound witness))

------------------------------------------------------------------------
-- The block split is a characteristic-function identity at the scalar
-- level.  It does not assert that either branch has a Haar probability
-- until a concrete integral witness is supplied.
------------------------------------------------------------------------

record LiteralSU3SmallFieldSplit
    (Configuration : Set) : Set₁ where
  field
    smallField : Configuration → Bool
    smallFieldComplement : Configuration → Bool
    splitAtConfiguration :
      ∀ configuration →
      smallField configuration ≡ false →
      smallFieldComplement configuration ≡ true

open LiteralSU3SmallFieldSplit public

indicatorℝ : Bool → ℝ
indicatorℝ false = 0ℝ
indicatorℝ true = 1ℝ

record LiteralSU3NormalizedHaarTail
    (Configuration : Set) : Set₁ where
  field
    productHaar : (Configuration → ℝ) → ℝ
    normalized :
      productHaar (λ _ → 1ℝ) ≡ 1ℝ

    haarMonotone :
      ∀ (g h : Configuration → ℝ) →
      (∀ c → g c ≤ℝ h c) →
      productHaar g ≤ℝ productHaar h

    haarScaleRight :
      ∀ (k : ℝ) →
      productHaar (λ _ → k) ≡ k

    -- Exact indicator-weighted tail proposition.  This is no longer a
    -- placeholder: it is the monotone Haar consequence of a pointwise
    -- density bound.
    weightedTailBound :
      ∀ (g : Configuration → ℝ)
        (indicator : Configuration → Bool) (k : ℝ) →
      (∀ c →
        g c *ℝ indicatorℝ (indicator c) ≤ℝ k) →
      productHaar (λ c →
        g c *ℝ indicatorℝ (indicator c)) ≤ℝ k

    -- Multi-block / arbitrary-volume uniformity remains a separate
    -- Kotecký--Preiss obligation.
    volumeUniform : Set

open LiteralSU3NormalizedHaarTail public

weightedTailBoundFromHaarLaws :
  ∀ {Configuration : Set}
    (productHaar : (Configuration → ℝ) → ℝ)
    (haarMonotone :
      ∀ (g h : Configuration → ℝ) →
      (∀ c → g c ≤ℝ h c) →
      productHaar g ≤ℝ productHaar h)
    (haarScaleRight :
      ∀ (k : ℝ) → productHaar (λ _ → k) ≡ k)
    (g : Configuration → ℝ)
    (indicator : Configuration → Bool)
    (k : ℝ) →
    (∀ c → g c *ℝ indicatorℝ (indicator c) ≤ℝ k) →
    productHaar (λ c → g c *ℝ indicatorℝ (indicator c)) ≤ℝ k
weightedTailBoundFromHaarLaws productHaar monotone scale g indicator k pointwise =
  ≤ℝ-trans
    (monotone
      (λ c → g c *ℝ indicatorℝ (indicator c))
      (λ _ → k)
      pointwise)
    (subst
      (λ rhs → productHaar (λ _ → k) ≤ℝ rhs)
      (scale k)
      ≤ℝ-refl)

singleBlockWeightedHaarTailBound :
  ∀ {Configuration : Set}
    (tail : LiteralSU3NormalizedHaarTail Configuration)
    (g : Configuration → ℝ)
    (indicator : Configuration → Bool)
    (k : ℝ) →
    (∀ c → g c *ℝ indicatorℝ (indicator c) ≤ℝ k) →
    productHaar tail (λ c →
      g c *ℝ indicatorℝ (indicator c)) ≤ℝ k
singleBlockWeightedHaarTailBound tail g indicator k pointwise =
  weightedTailBound tail g indicator k pointwise


indicatorPointwiseFromPeierls :
  ∀ {Configuration : Set}
    (density : Configuration → ℝ)
    (complement : Configuration → Bool)
    (k : ℝ) →
    0ℝ ≤ℝ k →
    (∀ c → complement c ≡ true → density c ≤ℝ k) →
    ∀ c →
    density c *ℝ indicatorℝ (complement c) ≤ℝ k
indicatorPointwiseFromPeierls density complement k 0≤k peierls c
  with complement c
... | false =
  subst
    (λ lhs → lhs ≤ℝ k)
    (mulZeroʳ (density c))
    0≤k
... | true =
  subst
    (λ lhs → lhs ≤ℝ k)
    (mulOneʳ (density c))
    (peierls c refl)

singleBlockWeightedHaarTailBoundFromPointwisePeierls :
  ∀ {Configuration : Set}
    (tail : LiteralSU3NormalizedHaarTail Configuration)
    (density : Configuration → ℝ)
    (complement : Configuration → Bool)
    (k : ℝ) →
    0ℝ ≤ℝ k →
    (∀ c → complement c ≡ true → density c ≤ℝ k) →
    productHaar tail (λ c →
      density c *ℝ indicatorℝ (complement c)) ≤ℝ k
singleBlockWeightedHaarTailBoundFromPointwisePeierls
    tail density complement k 0≤k peierls =
  singleBlockWeightedHaarTailBound tail density complement k
    (indicatorPointwiseFromPeierls
      density complement k 0≤k peierls)

makeLiteralSU3NormalizedHaarTail :
  ∀ {Configuration : Set}
    (productHaar : (Configuration → ℝ) → ℝ)
    (normalized :
      productHaar (λ _ → 1ℝ) ≡ 1ℝ)
    (haarMonotone :
      ∀ (g h : Configuration → ℝ) →
      (∀ c → g c ≤ℝ h c) →
      productHaar g ≤ℝ productHaar h)
    (haarScaleRight :
      ∀ (k : ℝ) → productHaar (λ _ → k) ≡ k)
    (volumeUniform : Set) →
    LiteralSU3NormalizedHaarTail Configuration
makeLiteralSU3NormalizedHaarTail productHaar normalized monotone scale volumeUniform =
  record
  { productHaar = productHaar
  ; normalized = normalized
  ; haarMonotone = monotone
  ; haarScaleRight = scale
  ; weightedTailBound =
      weightedTailBoundFromHaarLaws
        productHaar monotone scale
  ; volumeUniform = volumeUniform
  }


literalSU3HaarTailBoundaryStillOpen : Bool
literalSU3HaarTailBoundaryStillOpen = true

literalSU3PointwisePeierlsLevel : ProofLevel
literalSU3PointwisePeierlsLevel = machineChecked

literalSU3CharacteristicSplitLevel : ProofLevel
literalSU3CharacteristicSplitLevel = machineChecked

literalSU3NormalizedHaarTailLevel : ProofLevel
literalSU3NormalizedHaarTailLevel = machineChecked

literalSU3VolumeUniformityLevel : ProofLevel
literalSU3VolumeUniformityLevel = conditional

literalSU3LocalFPChartLevel : ProofLevel
literalSU3LocalFPChartLevel = conditional

clayYangMillsPromoted : Bool
clayYangMillsPromoted = false
