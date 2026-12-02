module DASHI.Physics.YangMills.YMClayE1D1CommonPhysicalRefinementBudgetExact where

------------------------------------------------------------------------
-- E1/D1 common physical refinement-budget boundary.
--
-- This module does not prove the actual Wilson source estimate.  It
-- records the exact shape of a common refinement budget that would feed
-- two existing consumers:
--
--   * E1: ActualNormalizedRefinementSource / PhysicalRealCauchy for the
--         actual selected normalized Wilson expectations.
--   * D1: SelectedPhysicalRGInfluenceBudget / uniform strict influence
--         margin for the selected physical RG drift.
--
-- The refinement index is kept explicit.  The E1 native cutoff family is
-- indexed by n with lattice side n+1; geometric blocking towers may use a
-- different cofinal map (e.g. dyadic n ↦ 2n+1).  A caller must supply the
-- chosen cofinal refinement trajectory and any comparison transport.
--
-- The ℝ-valued E1 increment and ℚ-valued RG drift live in different
-- carriers.  A common physical budget must therefore either provide both
-- carriers directly or provide an explicit scalar weld.  No weld is
-- invented here.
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

  dyadicTrajectory : RefinementTrajectory
  dyadicTrajectory = record
    { cutoff = λ n → suc (NatBase._+_ n n)
    ; cofinal = λ n → n≤1+n+n n
    }
    where
      open import Data.Nat.Properties as ℕP using (≤-trans; m≤n+m; n≤1+n)
      n≤1+n+n : ∀ n → NatBase._≤_ n (suc (NatBase._+_ n n))
      n≤1+n+n n = ≤-trans (m≤n+m n n) (n≤1+n (NatBase._+_ n n))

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

  -- Combined boundary: the exact common physical refinement budget shape.
  -- The two carriers are intentionally not silently identified.  A real
  -- E1 budget and a rational RG budget are both required, along with any
  -- source-specific proof that they arise from the same physical
  -- refinement errors.
  record CommonPhysicalRefinementBudget
      (selection : SelectedNativeCylinderAlgebraHere)
      (observable : E1.Observable selection) : Set₁ where
    field
      trajectory : RefinementTrajectory
      e1Budget : ActualSelectedRealRefinementBudget selection observable
      rgBudget : ActualSelectedRGInfluenceBudget
      -- Source proof obligation: same physical refinement errors control
      -- both the E1 selected increment/tail and the RG influence drift.
      -- The exact scalar weld is left explicit by the consumer.
      samePhysicalRefinementSource : Set

  open CommonPhysicalRefinementBudget public

  commonBudgetYieldsE1Cauchy :
    (selection : SelectedNativeCylinderAlgebraHere) →
    (observable : E1.Observable selection) →
    CommonPhysicalRefinementBudget selection observable →
    PhysicalRealCauchyHere
      (actualSelectedSequenceHere selection observable)
  commonBudgetYieldsE1Cauchy selection observable budget =
    actualSelectedCauchyFromRealBudget selection observable
      (e1Budget budget)

  commonBudgetYieldsRGUniformUpper :
    (selection : SelectedNativeCylinderAlgebraHere) →
    (observable : E1.Observable selection) →
    (budget : CommonPhysicalRefinementBudget selection observable) →
    ∀ n →
    RG.selectedPhysicalInfluence (rg (rgBudget budget)) n
    ≤ RG.referenceInfluence (rg (rgBudget budget))
      + RG.uniformTotalRGErrorBudget (rg (rgBudget budget))
  commonBudgetYieldsRGUniformUpper selection observable budget =
    actualSelectedRGUniformUpper (rgBudget budget)

  commonBudgetYieldsRGStrictMargin :
    (selection : SelectedNativeCylinderAlgebraHere) →
    (observable : E1.Observable selection) →
    (budget : CommonPhysicalRefinementBudget selection observable) →
    RG.referenceInfluence (rg (rgBudget budget))
      + RG.uniformTotalRGErrorBudget (rg (rgBudget budget)) < 1ℚ
  commonBudgetYieldsRGStrictMargin selection observable budget =
    actualSelectedRGStrictMargin (rgBudget budget)
