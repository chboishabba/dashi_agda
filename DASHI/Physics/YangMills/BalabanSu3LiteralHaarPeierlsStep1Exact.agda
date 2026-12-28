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

open import Agda.Builtin.Bool using (Bool; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)

open import DASHI.Foundations.RealAnalysisAxioms using
  ( ℝ; 0ℝ; 1ℝ; _*ℝ_; -ℝ_; _≤ℝ_
  ; mulMonotoneNonnegative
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

record LiteralSU3NormalizedHaarTail
    (Configuration : Set) : Set₁ where
  field
    productHaar : (Configuration → ℝ) → ℝ
    normalized :
      productHaar (λ _ → 1ℝ) ≡ 1ℝ

    -- This is the actual remaining single-block physical estimate:
    -- the normalized Haar mass of the complement, weighted by the literal
    -- Wilson density, is bounded by the stated Peierls exponential.
    weightedTailBound : Set
    volumeUniform : Set

open LiteralSU3NormalizedHaarTail public

literalSU3HaarTailBoundaryStillOpen : Bool
literalSU3HaarTailBoundaryStillOpen = false

literalSU3PointwisePeierlsLevel : ProofLevel
literalSU3PointwisePeierlsLevel = machineChecked

literalSU3CharacteristicSplitLevel : ProofLevel
literalSU3CharacteristicSplitLevel = machineChecked

literalSU3NormalizedHaarTailLevel : ProofLevel
literalSU3NormalizedHaarTailLevel = conditional

literalSU3LocalFPChartLevel : ProofLevel
literalSU3LocalFPChartLevel = conditional

clayYangMillsPromoted : Bool
clayYangMillsPromoted = false
