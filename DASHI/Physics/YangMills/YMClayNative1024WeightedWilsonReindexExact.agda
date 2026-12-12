module DASHI.Physics.YangMills.YMClayNative1024WeightedWilsonReindexExact where

------------------------------------------------------------------------
-- YM M.01 -> M.02: ORIGINAL 1024-bond interacting Wilson density under
-- the ACTUAL 64 ordered-pair + 896 spectator adjacent-swap reindex.
--
-- Crucially this transforms the entire fine interacting Wilson weight.
-- It never replaces the blocked effective measure with bare Wilson
-- action, ignores spectators, or assumes that Gibbs bonds factorize.
-- The chosen compact one-link integral and Fubini are explicit inputs.
--
-- Agda exact-head / transitive trust acceptance still required.
------------------------------------------------------------------------

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
import Data.Vec.Base as Vec
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
open import DASHI.Foundations.RealAnalysisAxioms using (ℝ; 1ℝ; _*ℝ_; _/ℝ_)

import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.CompactLieGroupCore as Core
import DASHI.Physics.YangMills.CompactLieAnalyticPackage as Analytic
import DASHI.Physics.YangMills.YMClaySUNWeightedDisjointPairFibreReparamExact as Fibre
import DASHI.Physics.YangMills.CompactLieLatticeGauge as Gauge
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceCoreExact as Trace
import DASHI.Physics.YangMills.YMClaySUNPeriodicWilsonDensityCoreExact as Wilson
import DASHI.Physics.YangMills.YMClaySUNVariablePeriodicGibbsGaugeExact as Variable
import DASHI.Physics.YangMills.YMClayStrictPositiveRealExponentialCoreExact as Exp
import DASHI.Physics.YangMills.YMClayNativePositiveBondEnumerationVectorExact as Codec
import DASHI.Physics.YangMills.YMClayNativeC3SingleVectorPermutationCertificateExact as Native
import DASHI.Physics.YangMills.YMClayNative1024ClosedReindexHaarConsequencesExact as Reindex
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Haar

-- Every adjacent-swap programme has a computable inverse.
inverseProgram : ∀ {n} → Haar.LinkPermutation n → Haar.LinkPermutation n
inverseProgram Haar.identity = Haar.identity
inverseProgram (Haar.compose first second) =
  Haar.compose (inverseProgram second) (inverseProgram first)
inverseProgram (Haar.fixHead inner) = Haar.fixHead (inverseProgram inner)
inverseProgram Haar.swapHead = Haar.swapHead

-- This proof is structural in the ORIGINAL permutation syntax, not a
-- source equality token or a separately chosen inverse map.
inverseAfterForward :
  ∀ {Value : Set} {n}
    (program : Haar.LinkPermutation n)
    (values : Vec.Vec Value n) →
  Haar.permuteLinks (inverseProgram program)
    (Haar.permuteLinks program values) ≡ values
inverseAfterForward Haar.identity values = refl
inverseAfterForward (Haar.compose first second) values =
  trans
    (cong (Haar.permuteLinks (inverseProgram second))
      (inverseAfterForward first (Haar.permuteLinks second values)))
    (inverseAfterForward second values)
inverseAfterForward (Haar.fixHead inner) (head Vec.∷ tail) =
  cong (Vec._∷_ head) (inverseAfterForward inner tail)
inverseAfterForward Haar.swapHead
    (first Vec.∷ second Vec.∷ tail) = refl

productIntegralCongruent :
  ∀ {Value : Set} {n}
    (source : Haar.OneLinkProductHaar Value)
    (left right : Vec.Vec Value n → ℝ) →
    (∀ values → left values ≡ right values) →
    Haar.productIntegral source left ≡ Haar.productIntegral source right
productIntegralCongruent {n = zero} source left right same = same Vec.[]
productIntegralCongruent {n = suc n} source left right same =
  Haar.integrateCongruent source _ _
    (λ head → productIntegralCongruent source
      (λ tail → left (head Vec.∷ tail))
      (λ tail → right (head Vec.∷ tail))
      (λ tail → same (head Vec.∷ tail)))

-- This is a general, same-source WEIGHTED finite integral reindex:
-- even the full interacting density is inside the moved integrand.
actualWeightedReindex :
  ∀ {Value : Set} {n}
    (source : Haar.OneLinkProductHaar Value)
    (program : Haar.LinkPermutation n)
    (originalWeight : Vec.Vec Value n → ℝ) →
  let sortedWeight = λ sorted →
        originalWeight
          (Haar.permuteLinks (inverseProgram program) sorted)
  in
  Haar.productIntegral source originalWeight
    ≡ Haar.productIntegral source sortedWeight
actualWeightedReindex source program originalWeight =
  let
    sortedWeight = λ sorted →
      originalWeight
        (Haar.permuteLinks (inverseProgram program) sorted)
  in
  trans
    (productIntegralCongruent source
      originalWeight
      (λ original → sortedWeight (Haar.permuteLinks program original))
      (λ original →
        sym (cong originalWeight (inverseAfterForward program original))))
    (Haar.productHaarPermutationInvariant source program sortedWeight)

module GroupWeight
    {Carrier : Set}
    (groupHere : Core.Group Carrier)
    (value : Carrier → ℝ)
    (classValue : Gauge.ClassFunction groupHere value)
    (exponential : Exp.StrictPositiveRealExponential)
    (beta : ℝ)
  where

  Link : Set
  Link = Carrier

  originalWilsonVectorWeight : Vec.Vec Link Native.Count → ℝ
  originalWilsonVectorWeight original =
    Variable.periodicGroupGibbsDensity groupHere value classValue exponential 3 beta
      (Codec.decodeOriginalBonds 4 original)

  actualPairProgram : Haar.LinkPermutation Native.Count
  actualPairProgram = Reindex.GroupReindex.actualPairProgram groupHere

  physicallySortedWilsonWeight : Vec.Vec Link Native.Count → ℝ
  physicallySortedWilsonWeight sorted =
    originalWilsonVectorWeight
      (Haar.permuteLinks (inverseProgram actualPairProgram) sorted)

  -- The original physical Wilson action, not an independent effective
  -- source chosen after blocking, is reconstructed pointwise.
  sortedWilsonWeightRecoversOriginal :
    ∀ original →
    physicallySortedWilsonWeight
      (Haar.permuteLinks actualPairProgram original)
      ≡ originalWilsonVectorWeight original
  sortedWilsonWeightRecoversOriginal original =
    cong originalWilsonVectorWeight
      (inverseAfterForward actualPairProgram original)

  -- Its FULL partition is unchanged, with all spectator interactions
  -- retained in physicallySortedWilsonWeight.
  originalWilsonPartitionIsSortedPhysicalPartition :
    (source : Haar.OneLinkProductHaar Link) →
    Haar.productIntegral source originalWilsonVectorWeight
      ≡ Haar.productIntegral source physicallySortedWilsonWeight
  originalWilsonPartitionIsSortedPhysicalPartition source =
    actualWeightedReindex source actualPairProgram originalWilsonVectorWeight


-- Original specialized finite proof retained pending exact-head definitional audit.
module _
    {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (exponential : Exp.StrictPositiveRealExponential)
    (beta : ℝ)
  where

  Link : Set
  Link = SUN.SUNMatrixElement theory

  originalWilsonVectorWeight : Vec.Vec Link Native.Count → ℝ
  originalWilsonVectorWeight original =
    Wilson.periodicSUNGibbsDensity theory traceData exponential 3 beta
      (Codec.decodeOriginalBonds 4 original)

  actualPairProgram : Haar.LinkPermutation Native.Count
  actualPairProgram = Reindex.actualPairProgram theory

  physicallySortedWilsonWeight : Vec.Vec Link Native.Count → ℝ
  physicallySortedWilsonWeight sorted =
    originalWilsonVectorWeight
      (Haar.permuteLinks (inverseProgram actualPairProgram) sorted)

  -- The original physical Wilson action, not an independent effective
  -- source chosen after blocking, is reconstructed pointwise.
  sortedWilsonWeightRecoversOriginal :
    ∀ original →
    physicallySortedWilsonWeight
      (Haar.permuteLinks actualPairProgram original)
      ≡ originalWilsonVectorWeight original
  sortedWilsonWeightRecoversOriginal original =
    cong originalWilsonVectorWeight
      (inverseAfterForward actualPairProgram original)

  -- Its FULL partition is unchanged, with all spectator interactions
  -- retained in physicallySortedWilsonWeight.
  originalWilsonPartitionIsSortedPhysicalPartition :
    (source : Haar.OneLinkProductHaar Link) →
    Haar.productIntegral source originalWilsonVectorWeight
      ≡ Haar.productIntegral source physicallySortedWilsonWeight
  originalWilsonPartitionIsSortedPhysicalPartition source =
    actualWeightedReindex source actualPairProgram originalWilsonVectorWeight


------------------------------------------------------------------------
-- Admitted original F19 source: actual 1024-bond sort and all 64 pair
-- changes, with exactly the original full Wilson weight and marks.
-- The same theorem applies to Z, F, G, FG, or a source polynomial.
------------------------------------------------------------------------
module AdmittedOriginalF19
    {Carrier : Set}
    (groupHere : Core.Group Carrier)
    (value : Carrier → ℝ)
    (classValue : Gauge.ClassFunction groupHere value)
    (exponential : Exp.StrictPositiveRealExponential)
    (beta : ℝ)
    (haar : Analytic.NormalizedHaarTheory groupHere)
  where

  private
    module H = Haar.AdmittedHaarProduct haar
    module A = Fibre.AdmittedFibre groupHere haar
    module W = GroupWeight groupHere value classValue exponential beta

  originalMarkedWeight : (Vec.Vec Carrier Native.Count → ℝ) →
    Vec.Vec Carrier Native.Count → ℝ
  originalMarkedWeight mark v = W.originalWilsonVectorWeight v *ℝ mark v

  sortedMarkedWeight : (Vec.Vec Carrier Native.Count → ℝ) →
    Vec.Vec Carrier Native.Count → ℝ
  sortedMarkedWeight mark v =
    originalMarkedWeight mark (Haar.permuteLinks (inverseProgram W.actualPairProgram) v)

  reopenedMarkedWeight : (Vec.Vec Carrier Native.Count → ℝ) →
    Vec.Vec Carrier Native.Count → ℝ
  reopenedMarkedWeight mark v = sortedMarkedWeight mark (A.reopenAllPairs 64 896 v)

  record MarkAdmission (mark : Vec.Vec Carrier Native.Count → ℝ) : Set where
    field
      original : H.ProductAdmitted Native.Count (originalMarkedWeight mark)
      sorted : H.ProductAdmitted Native.Count (sortedMarkedWeight mark)
      reopened : H.ProductAdmitted Native.Count (reopenedMarkedWeight mark)
      originalSort : H.PermutationAdmission (inverseProgram W.actualPairProgram)
        (originalMarkedWeight mark) original (sortedMarkedWeight mark) sorted
      allFibres : A.PairAdmission 896 64
        (sortedMarkedWeight mark) sorted (reopenedMarkedWeight mark) reopened

  open MarkAdmission public

  literalF19MarkedNumerator :
    H.OneExtensional → H.OneSwap → H.OneBilateral →
    ∀ mark (admitted : MarkAdmission mark) →
    H.admittedIntegral Native.Count (reopenedMarkedWeight mark) (reopened admitted)
    ≡ H.admittedIntegral Native.Count (originalMarkedWeight mark) (original admitted)
  literalF19MarkedNumerator ext swap bilateral mark admitted =
    trans (A.admitted64Pair896SpectatorChange ext swap bilateral (allFibres admitted))
      (H.admittedPermutationInvariant ext swap (originalSort admitted))

  literalF19NormalizedMark :
    H.OneExtensional → H.OneSwap → H.OneBilateral →
    ∀ mark unit (admitted : MarkAdmission mark) (denominator : MarkAdmission unit) →
    H.admittedIntegral Native.Count (reopenedMarkedWeight mark) (reopened admitted)
      /ℝ H.admittedIntegral Native.Count (reopenedMarkedWeight unit) (reopened denominator)
    ≡ H.admittedIntegral Native.Count (originalMarkedWeight mark) (original admitted)
      /ℝ H.admittedIntegral Native.Count (originalMarkedWeight unit) (original denominator)
  literalF19NormalizedMark ext swap bilateral mark unit admitted denominator =
    cong₂ _/ℝ_
      (literalF19MarkedNumerator ext swap bilateral mark admitted)
      (literalF19MarkedNumerator ext swap bilateral unit denominator)


  -- This is the actual coarse-first pushforward of the same marked
  -- 1024-link density. The 960 tail variables are 64 fibre + 896
  -- spectators; conditional integration is the existing prefix marginal.
  coarseFirstMarkedWeight : (Vec.Vec Carrier Native.Count → ℝ) →
    Vec.Vec Carrier Native.Count → ℝ
  coarseFirstMarkedWeight mark coarseFirst =
    reopenedMarkedWeight mark
      (Haar.permuteLinks (inverseProgram A.coarseFirst64) coarseFirst)

  record CoarseAdmission (mark : Vec.Vec Carrier Native.Count → ℝ)
      (admitted : MarkAdmission mark) : Set where
    field
      coarseFirst : H.ProductAdmitted Native.Count (coarseFirstMarkedWeight mark)
      coarsePermutation :
        H.PermutationAdmission (inverseProgram A.coarseFirst64)
          (reopenedMarkedWeight mark) (reopened admitted)
          (coarseFirstMarkedWeight mark) coarseFirst
      marginalAdmitted :
        H.ProductAdmitted 64
          (A.prefixMarginal 64 960 (coarseFirstMarkedWeight mark) coarseFirst)

  open CoarseAdmission public

  literalF19Density :
    ∀ mark {admitted : MarkAdmission mark} →
    CoarseAdmission mark admitted → Vec.Vec Carrier 64 → ℝ
  literalF19Density mark coarse =
    A.prefixMarginal 64 960 (coarseFirstMarkedWeight mark) (coarseFirst coarse)

  literalF19DensityIntegral :
    H.OneExtensional → H.OneSwap → H.OneBilateral →
    ∀ mark (admitted : MarkAdmission mark) (coarse : CoarseAdmission mark admitted) →
    H.admittedIntegral 64 (literalF19Density mark coarse) (marginalAdmitted coarse)
    ≡ H.admittedIntegral Native.Count (originalMarkedWeight mark) (original admitted)
  literalF19DensityIntegral ext swap bilateral mark admitted coarse =
    trans
      (A.admittedPrefixMarginalIntegral ext 64 960
        (coarseFirstMarkedWeight mark) (coarseFirst coarse)
        (literalF19Density mark coarse) (marginalAdmitted coarse) (λ _ → refl))
      (trans (H.admittedPermutationInvariant ext swap (coarsePermutation coarse))
        (literalF19MarkedNumerator ext swap bilateral mark admitted))

  -- Fix the denominator to the unit mark, rather than a second arbitrary
  -- marked partition. F, G and FG all use this single common integral.
  literalF19NormalizedDensityMoment :
    H.OneExtensional → H.OneSwap → H.OneBilateral →
    ∀ mark (admitted : MarkAdmission mark) (coarse : CoarseAdmission mark admitted)
      (unit : MarkAdmission (λ _ → 1ℝ)) (unitCoarse : CoarseAdmission (λ _ → 1ℝ) unit) →
    H.admittedIntegral 64 (literalF19Density mark coarse) (marginalAdmitted coarse)
      /ℝ H.admittedIntegral 64 (literalF19Density (λ _ → 1ℝ) unitCoarse)
        (marginalAdmitted unitCoarse)
    ≡ H.admittedIntegral Native.Count (originalMarkedWeight mark) (original admitted)
      /ℝ H.admittedIntegral Native.Count (originalMarkedWeight (λ _ → 1ℝ)) (original unit)
  literalF19NormalizedDensityMoment ext swap bilateral mark admitted coarse unit unitCoarse =
    cong₂ _/ℝ_
      (literalF19DensityIntegral ext swap bilateral mark admitted coarse)
      (literalF19DensityIntegral ext swap bilateral (λ _ → 1ℝ) unit unitCoarse)
