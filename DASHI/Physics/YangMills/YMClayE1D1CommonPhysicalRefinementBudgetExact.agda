module DASHI.Physics.YangMills.YMClayE1D1CommonPhysicalRefinementBudgetExact where

------------------------------------------------------------------------
-- E1/D1 independent physical refinement-budget boundaries.
--
-- This module does not prove the actual Wilson source estimate and does
-- NOT claim that the E1 and D1/RG budgets arise from one shared physical
-- source.  It exposes the two existing consumers independently:
--
--   * E1: ActualNormalizedRefinementSource / PhysicalRealCauchy for the
--         actual selected normalized Wilson expectations.
--   * D1: SelectedPhysicalRGInfluenceBudget / uniform strict influence
--         margin for the selected physical RG drift.
--
-- History: an earlier revision bundled both budgets in a
-- `CommonPhysicalRefinementBudget` record whose `samePhysicalRefinementSource`
-- field was merely `Set` (a type placeholder, not a proof) and was never
-- consumed.  That record has been bypassed rather than wrapped again.  A
-- genuine same-source weld must be a proof-bearing dependent relationship
-- and is left as open terminal work.
--
-- The refinement index is kept explicit.  The E1 native cutoff family is
-- indexed by n with lattice side n+1.  The corrected `dyadicTrajectory`
-- reuses the accepted `DRef.dyadicCutoff` iterated blocking tower (root 1),
-- not the non-iterated map n ↦ 2n+1.
--
-- The ℝ-valued E1 increment and ℚ-valued RG drift live in different
-- carriers.  No scalar weld is invented here.
--
-- No continuum limit, completeness, clustering, spectral gap, OS
-- positivity, noncollapse, or Clay promotion is claimed.
------------------------------------------------------------------------

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)
import Data.Nat.Base as NatBase
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _+_; _≤_; _<_)
import Data.Rational.Properties as ℚP
open import Relation.Binary.PropositionalEquality using (subst; sym)
open import DASHI.Foundations.RealAnalysisAxioms
  using (ℝ; 0ℝ; _≤ℝ_; _<ℝ_; absℝ)

import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceGaugeExact as Trace
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Haar
import DASHI.Physics.YangMills.YMClaySUNProductHaarGaugeFromOneLinkExact as Bilateral
import DASHI.Physics.Foundations.CMP119AntigravityRealGibbsDensityPositiveExact as Exp
import DASHI.Physics.YangMills.BalabanRealSequenceLimitByVanishingErrorExact as Seq
import DASHI.Physics.YangMills.BalabanCanonicalRealLimitAlgebraExact as RealLimit
import DASHI.Physics.YangMills.BalabanNormalizedExpectationConvergenceExact as Quotient
import DASHI.Physics.YangMills.BalabanNormalizedCylinderExpectationLimitExact as Division
import DASHI.Physics.YangMills.YMClayE1OriginalSUNFiniteCylinderLawsExact as E1
import DASHI.Physics.YangMills.YMClayE1OriginalNormalizedRefinementCauchyExact as Cauchy
import DASHI.Physics.YangMills.YMClayE1OriginalDyadicRefinementSourceExact as DRef
import DASHI.Physics.YangMills.YMClayPhysicalRGDriftToUniformInfluenceExact as RG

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

  SelectedNativeCylinderAlgebraHere : Set₁
  SelectedNativeCylinderAlgebraHere =
    E1.SelectedNativeCylinderAlgebra
      theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division

  PhysicalRealCauchyHere : (Nat → ℝ) → Set
  PhysicalRealCauchyHere =
    E1.PhysicalRealCauchy
      theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division

  actualSelectedSequenceHere :
    (selection : SelectedNativeCylinderAlgebraHere) →
    E1.Observable selection → Nat → ℝ
  actualSelectedSequenceHere =
    Cauchy.actualSelectedSequence
      theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division

  ActualNormalizedRefinementSourceHere :
    (selection : SelectedNativeCylinderAlgebraHere) →
    E1.Observable selection → Set
  ActualNormalizedRefinementSourceHere =
    Cauchy.ActualNormalizedRefinementSource
      theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division

  actualSelectedCauchyFromSourceHere :
    (selection : SelectedNativeCylinderAlgebraHere) →
    (observable : E1.Observable selection) →
    ActualNormalizedRefinementSourceHere selection observable →
    PhysicalRealCauchyHere (actualSelectedSequenceHere selection observable)
  actualSelectedCauchyFromSourceHere =
    Cauchy.actualSelectedCauchyFromSource
      theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division

  -- Explicit refinement trajectory.  Use this to state dyadic/cofinal
  -- refinement results without silently identifying them with the native
  -- adjacent n ↦ suc n cutoff sequence.
  record RefinementTrajectory : Set where
    field
      cutoff : Nat → Nat
      cofinal : ∀ n → NatBase._≤_ n (cutoff n)

  open RefinementTrajectory public

  nativeAdjacentTrajectory : RefinementTrajectory
  nativeAdjacentTrajectory = record
    { cutoff = λ n → n
    ; cofinal = λ _ → ℕP.≤-refl
    }
    where
      import Data.Nat.Properties as ℕP

  -- Iterated dyadic blocking tower on the literal native FineTail, reusing
  -- the accepted `DRef.dyadicCutoff` / `DRef.stageBelowDyadicCutoff`
  -- (root 1).  This is the actual repeated dyadic refinement map, unlike
  -- the earlier non-iterated n ↦ 2n+1 placeholder.
  dyadicTrajectory : RefinementTrajectory
  dyadicTrajectory = record
    { cutoff = DRef.dyadicCutoff 1
    ; cofinal = DRef.stageBelowDyadicCutoff 1
    }

  -- A common source budget stated at the E1 real carrier.  It is the
  -- direct physical input needed by light99/CauchyM.
  record ActualSelectedRealRefinementBudget
      (selection : SelectedNativeCylinderAlgebraHere)
      (observable : E1.Observable selection) : Set where
    field
      source : ActualNormalizedRefinementSourceHere selection observable

  open ActualSelectedRealRefinementBudget public

  actualSelectedCauchyFromRealBudget :
    (selection : SelectedNativeCylinderAlgebraHere) →
    (observable : E1.Observable selection) →
    ActualSelectedRealRefinementBudget selection observable →
    PhysicalRealCauchyHere
      (actualSelectedSequenceHere selection observable)
  actualSelectedCauchyFromRealBudget selection observable budget =
    actualSelectedCauchyFromSourceHere selection observable (source budget)

  -- A common source budget stated at the RG rational carrier.  It is the
  -- direct physical input needed by the existing RG drift compiler.
  record ActualSelectedRGInfluenceBudget : Set₁ where
    field
      rg : RG.SelectedPhysicalRGInfluenceBudget

  open ActualSelectedRGInfluenceBudget public

  actualSelectedRGUniformUpper :
    (budget : ActualSelectedRGInfluenceBudget) →
    ∀ n →
    RG.selectedPhysicalInfluence (rg budget) n
    ≤ RG.referenceInfluence (rg budget)
      + RG.uniformTotalRGErrorBudget (rg budget)
  actualSelectedRGUniformUpper budget =
    RG.selectedRGInfluenceUniformPhysicalUpper (rg budget)

  actualSelectedRGStrictMargin :
    (budget : ActualSelectedRGInfluenceBudget) →
    RG.referenceInfluence (rg budget)
      + RG.uniformTotalRGErrorBudget (rg budget) < 1ℚ
  actualSelectedRGStrictMargin budget =
    RG.selectedRGInfluenceUniformStrictMargin (rg budget)

  -- BYPASS.  There is intentionally no `CommonPhysicalRefinementBudget`
  -- record here.  The two boundaries above are the existing consumers and
  -- are applied directly:
  --
  --   actualSelectedCauchyFromRealBudget   -- needs an E1 real source
  --   actualSelectedRGUniformUpper         -- needs an RG rational budget
  --   actualSelectedRGStrictMargin         -- needs an RG rational budget
  --
  -- A future same-source weld must relate the E1 `ActualNormalizedRefinementSource`
  -- (real adjacent increment/tail) to the RG `SelectedPhysicalRGInfluenceBudget`
  -- (rational drift) through a proof-bearing transport, e.g. via
  -- `DRef.iteratedNativeCauchyFromRelativeCrossTail` on `dyadicTrajectory`.
  -- That relationship is NOT proved here and must not be faked by a
  -- `Set`-valued placeholder.
