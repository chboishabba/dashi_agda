module DASHI.Physics.YangMills.YMClayW1SuccessiveEffectiveBlockingExact where

------------------------------------------------------------------------
-- SOURCE CALIBRATION / DASHI EXTENSION
--
-- Tadeusz Balaban, "Averaging Operations for Lattice Gauge Theories",
-- Communications in Mathematical Physics 98 (1985), 17--51,
-- DOI: 10.1007/BF01211042.  Tadeusz Balaban, "Renormalization Group
-- Approach to Lattice Gauge Field Theories. I", Communications in
-- Mathematical Physics 109 (1987), 249--301, DOI: 10.1007/BF01215223.
-- The accepted DASHI actual variable Wilson source supplies the finite
-- physical weight; the nested effective tower is a DASHI extension.  This
-- module does not prove literal CMP98 Q, does not identify an effective
-- density with a fresh bare Wilson action, and makes no Clay promotion claim.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Nat.Properties using (*-comm)
import DASHI.Physics.YangMills.YMClayR445VariableDyadicBondSlotExact as Geo
import DASHI.Physics.YangMills.YMClayNative1024WeightedWilsonReindexExact as Reindex
import DASHI.Physics.YangMills.YangMillsClayPinnedPhysicalCarriersExact as Physical
import DASHI.Physics.YangMills.YMClaySUNVariablePhysicalCutoffFamilyExact as Phys
open import Relation.Binary.PropositionalEquality using (cong; trans; sym; subst)

open import DASHI.Foundations.RealAnalysisAxioms using (ℝ; _*ℝ_; _-ℝ_)

import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceGaugeExact as Trace
import DASHI.Physics.YangMills.YMClayStrictPositiveRealExponentialCoreExact as Exp
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Product
import DASHI.Physics.YangMills.YMClaySUNProductHaarGaugeFromOneLinkExact as Bilateral
import DASHI.Physics.YangMills.YMClaySUNWeightedDisjointPairFibreReparamExact as Fibre
import DASHI.Physics.YangMills.YMClayNativePositiveBondEnumerationVectorExact as Codec
import DASHI.Physics.YangMills.YMClayOriginalWilsonF19ConcreteWeightExact as Original
import DASHI.Physics.YangMills.YMClayW1ActualVariableWilsonSourceExact as Actual
import DASHI.Physics.YangMills.YMClayW1SuccessiveEffectiveBlockingCoreExact as Core
import DASHI.Physics.YangMills.BalabanPeriodicTorus4Carrier as Torus
import DASHI.Physics.YangMills.YMClayW1VariableScaleSourceFamilyExact as Var
import DASHI.Physics.YangMills.YMClayW1F19IntegratedCovarianceMomentWeldExact as Weld

actualPairCountAtBlockingIndex :
  ∀ m → Actual.pairCount (Core.blockingIndex m) ≡ Actual.fineCount m
actualPairCountAtBlockingIndex m = refl

actualSpectatorCountAtBlockingIndex :
  ∀ m →
  Actual.spectatorCount (Core.blockingIndex m) ≡ 14 * Actual.fineCount m
actualSpectatorCountAtBlockingIndex m =
  cong (λ count → 14 * count) (actualPairCountAtBlockingIndex m)

actualFineCountAtBlockingIndex :
  ∀ m → Actual.fineCount (Core.blockingIndex m) ≡ 16 * Actual.fineCount m
actualFineCountAtBlockingIndex m =
  trans
    (Actual.fineCountIsSixteenPairCount (Core.blockingIndex m))
    (cong (λ count → 16 * count) (actualPairCountAtBlockingIndex m))

actualCodecLengthAtBlockingIndex :
  ∀ m →
  Original.twice (Actual.pairCount (Core.blockingIndex m))
    + Actual.spectatorCount (Core.blockingIndex m)
    ≡ Actual.fineCount (Core.blockingIndex m)
actualCodecLengthAtBlockingIndex m = Actual.codecLength (Core.blockingIndex m)

actualFineSideAtBlockingIndexIsDouble :
  ∀ m → Core.fineSide (Core.blockingIndex m) ≡ 2 * Core.fineSide m
actualFineSideAtBlockingIndexIsDouble m =
  Actual.fineSideDouble (Core.blockingIndex m)

actualArities : Core.BlockingArities
actualArities = record
  { pairCount = Actual.pairCount
  ; spectatorCount = Actual.spectatorCount
  ; fineCount = Actual.fineCount
  ; pairCountAtBlockingIndex = actualPairCountAtBlockingIndex
  ; spectatorCountAtBlockingIndex = actualSpectatorCountAtBlockingIndex
  ; fineCountAtBlockingIndex = actualFineCountAtBlockingIndex
  ; codecLength = Actual.codecLength
  }

-- Existing dyadic source uses M*2; existing tower uses suc(m+suc m).
-- Preserve the exact dependent arity transport, not definitional guessing.
geometrySideExact : ∀ m → (suc m * 2) ≡ Core.fineSide m
geometrySideExact m = trans (*-comm (suc m) 2) (sym (Actual.fineSideDouble m))

geometryCountExact : ∀ m →
  Codec.originalPositiveBondCount (suc m * 2) ≡ Actual.fineCount m
geometryCountExact m = cong Codec.originalPositiveBondCount (geometrySideExact m)

module _ {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (exponential : Exp.StrictPositiveRealExponential)
    (beta : Nat → ℝ)
    (oneLink : Product.OneLinkProductHaar (SUN.SUNMatrixElement theory))
    (bilateral : Bilateral.OneLinkSUNBilateralHaar theory oneLink)
    (divide : ℝ → ℝ → ℝ)
    where

  Link : Set
  Link = SUN.SUNMatrixElement theory

  Pair : Set
  Pair = Fibre.Pair theory oneLink bilateral

  physicalUnsort : (m : Nat) → Vec Link (Actual.fineCount m) →
    Vec Link (Actual.fineCount m)
  physicalUnsort m v =
    subst (Vec Link) (geometryCountExact m)
      (Geo.PhysicalPermutation.unsortedVector (suc m)
        (subst (Vec Link) (sym (geometryCountExact m)) v))

  join :
    (m : Nat) →
    Vec Pair (Actual.pairCount m) →
    Vec Link (Actual.spectatorCount m) →
    Vec Link (Actual.pairCount (Core.blockingIndex m))
  join m pairs spectators =
    physicalUnsort m
      (Actual.joinFineBonds
        theory traceData exponential beta oneLink bilateral divide
        m pairs spectators)

  -- Reconstruct the actual original Wilson field AFTER the geometric
  -- pair/spectator inverse. The previous canonical concatenation was
  -- only an algebraic chart; do not reuse its old physical top weight.
  physicalTopWeight : (m : Nat) →
    Vec Pair (Actual.pairCount m) → Vec Link (Actual.spectatorCount m) → ℝ
  physicalTopWeight m pairs spectators =
    Physical.density
      (Phys.physicalFiniteCutoffMeasure
        theory traceData exponential beta oneLink bilateral divide
        (m + suc m))
      (Codec.decodeOriginalBonds (Core.fineSide m) (join m pairs spectators))

  Test : Nat → Set
  Test m =
    Core.Test theory oneLink bilateral actualArities join m

  effectiveDensity :
    (m : Nat) → Test m → Vec Link (Actual.pairCount m) → ℝ
  effectiveDensity =
    Core.effectiveDensity theory oneLink bilateral actualArities join

  liftEffective :
    (m : Nat) →
    (Vec Link (Actual.pairCount (Core.blockingIndex m)) → ℝ) →
    Test m
  liftEffective =
    Core.liftEffective theory oneLink bilateral actualArities join

  actualTwoStepTower :
    (q : Nat) →
    Core.SuccessiveEffectiveTower theory oneLink bilateral actualArities join q
  actualTwoStepTower q = record
    { topWeight = top
    ; middleWeight = middle
    ; bottomWeight = bottom
    ; middleIsEffective = refl
    ; bottomIsEffective = refl
    }
    where
      top : Test (Core.blockingIndex (Core.blockingIndex q))
      top = physicalTopWeight (Core.blockingIndex (Core.blockingIndex q))

      middle : Test (Core.blockingIndex q)
      middle =
        liftEffective (Core.blockingIndex q)
          (effectiveDensity (Core.blockingIndex (Core.blockingIndex q)) top)

      bottom : Test q
      bottom = liftEffective q (effectiveDensity (Core.blockingIndex q) middle)

  iterateBlocking : Nat → Nat → Nat
  iterateBlocking = Core.iterateBlocking

  descendWeight : (n q : Nat) → Test (iterateBlocking n q) → Test q
  descendWeight = Core.descendWeight theory oneLink bilateral actualArities join

  EffectiveTrajectory : (n q : Nat) → Test (iterateBlocking n q) → Test q → Set
  EffectiveTrajectory = Core.EffectiveTrajectory theory oneLink bilateral actualArities join

  module V = Var.Variable theory oneLink bilateral Actual.pairCount Actual.spectatorCount

  -- This is the missing measure seam, not just a vector bijection.
  -- Both integrals use exactly the same ordered one-link Haar owner.
  flattenIntegral : ∀ {n k}
    (f : Vec Link (Original.twice n + k) → ℝ) →
    Fibre.finePairsIntegral theory oneLink bilateral
      (λ pairs → Product.productIntegral oneLink
        (λ spectators → f (Original.appendVec (Original.flattenPairs pairs) spectators)))
    ≡ Product.productIntegral oneLink f
  flattenIntegral {zero} f = refl
  flattenIntegral {suc n} {k} f =
    Product.integrateCongruent oneLink _ _
      (λ u → Product.integrateCongruent oneLink _ _
        (λ v → flattenIntegral {n} {k} (λ rest → f (u ∷ v ∷ rest))))

  castIntegral : ∀ {n k} (eq : n ≡ k) (f : Vec Link k → ℝ) →
    Product.productIntegral oneLink (λ xs → f (subst (Vec Link) eq xs))
    ≡ Product.productIntegral oneLink f
  castIntegral refl f = refl

  -- Physical unsorting leaves the entire ordered product-Haar integral
  -- unchanged. This is applied at EVERY recursive chart, not merely top.
  physicalUnsortIntegral : (m : Nat) (density : Vec Link (Actual.fineCount m) → ℝ) →
    Product.productIntegral oneLink (λ v → density (physicalUnsort m v))
      ≡ Product.productIntegral oneLink density
  physicalUnsortIntegral m density =
    let
      eq = geometryCountExact m
      geometricDensity = λ v → density (subst (Vec Link) eq v)
      sortedDensity = λ v → density (physicalUnsort m v)
    in
    trans (sym (castIntegral eq sortedDensity))
      (trans
        (Reindex.productIntegralCongruent oneLink _ _
          (λ v → cong
            (λ x → geometricDensity (Geo.PhysicalPermutation.unsortedVector (suc m) x))
            (Actual.unsubstThenSubst eq v)))
        (trans
          (sym (Geo.PhysicalPermutation.physicalWeightedHaarReindex
            (suc m) oneLink geometricDensity))
          (castIntegral eq density)))

  liftedMassEqualsDensityMass : (q : Nat) →
    (density : Vec Link (Actual.pairCount (Core.blockingIndex q)) → ℝ) →
    V.fineCoefficient q (liftEffective q density)
      ≡ Product.productIntegral oneLink density
  liftedMassEqualsDensityMass q density =
    trans
      (flattenIntegral {Actual.pairCount q} {Actual.spectatorCount q}
        (λ xs → density (physicalUnsort q (subst (Vec Link) (Actual.codecLength q) xs))))
      (trans
        (castIntegral (Actual.codecLength q) (λ v → density (physicalUnsort q v)))
        (physicalUnsortIntegral q density))

  -- The effective density is the same arbitrary marked source weight;
  -- coefficientEqual is the already accepted W1 Haar change of variables.
  stepMassPreserved : (q : Nat) (weight : Test (Core.blockingIndex q)) →
    V.fineCoefficient (Core.blockingIndex q) weight
      ≡ V.fineCoefficient q
          (liftEffective q (effectiveDensity (Core.blockingIndex q) weight))
  stepMassPreserved q weight =
    trans (V.coefficientEqual (Core.blockingIndex q) weight)
      (sym (liftedMassEqualsDensityMass q
        (effectiveDensity (Core.blockingIndex q) weight)))

  arbitraryDepthMassPreserved : (n q : Nat)
    (weight : Test (iterateBlocking n q)) →
    V.fineCoefficient (iterateBlocking n q) weight
      ≡ V.fineCoefficient q (descendWeight n q weight)
  arbitraryDepthMassPreserved zero q weight = refl
  arbitraryDepthMassPreserved (suc n) q weight =
    trans (arbitraryDepthMassPreserved n (Core.blockingIndex q) weight)
      (stepMassPreserved q (descendWeight n (Core.blockingIndex q) weight))

  actualTopWeight : (n q : Nat) → Test (iterateBlocking n q)
  actualTopWeight n q =
    physicalTopWeight (iterateBlocking n q)

  actualTrajectory : (n q : Nat) →
    EffectiveTrajectory n q (actualTopWeight n q)
      (descendWeight n q (actualTopWeight n q))
  actualTrajectory n q = Core.constructTrajectory theory oneLink bilateral actualArities join n q (actualTopWeight n q)

  -- Four separate marked densities, including the original FG product.
  -- They descend by the very same linear integration operation.  Never
  -- replace the mixed moment by the product of transported means.
  module _ (n q : Nat) where

    topZ : Test (iterateBlocking n q)
    topZ = actualTopWeight n q

    topF : Test (iterateBlocking n q) → Test (iterateBlocking n q)
    topF f pairs spectators = topZ pairs spectators *ℝ f pairs spectators

    topFG : Test (iterateBlocking n q) → Test (iterateBlocking n q) →
      Test (iterateBlocking n q)
    topFG f g pairs spectators = topF f pairs spectators *ℝ g pairs spectators

    fineMoment : Test (iterateBlocking n q) → ℝ
    fineMoment = V.fineCoefficient (iterateBlocking n q)

    bottomMoment : Test (iterateBlocking n q) → ℝ
    bottomMoment w = V.fineCoefficient q (descendWeight n q w)

    normalizedMomentPreserved : (normalization : Weld.NormalizedExpectation)
      (w : Test (iterateBlocking n q)) →
      Weld.quotient normalization (fineMoment w) (fineMoment topZ)
      ≡ Weld.quotient normalization (bottomMoment w) (bottomMoment topZ)
    normalizedMomentPreserved normalization w =
      trans
        (Weld.quotientNumeratorCongruent normalization
          (fineMoment w) (bottomMoment w) (fineMoment topZ)
          (arbitraryDepthMassPreserved n q w))
        (Weld.quotientDenominatorCongruent normalization
          (bottomMoment w) (fineMoment topZ) (bottomMoment topZ)
          (arbitraryDepthMassPreserved n q topZ))

    markedCovariancePreserved : (normalization : Weld.NormalizedExpectation)
      (f g : Test (iterateBlocking n q)) →
      (Weld.quotient normalization (fineMoment (topFG f g)) (fineMoment topZ)
        -ℝ (Weld.quotient normalization (fineMoment (topF f)) (fineMoment topZ)
          *ℝ Weld.quotient normalization (fineMoment (topF g)) (fineMoment topZ)))
      ≡ (Weld.quotient normalization (bottomMoment (topFG f g)) (bottomMoment topZ)
        -ℝ (Weld.quotient normalization (bottomMoment (topF f)) (bottomMoment topZ)
          *ℝ Weld.quotient normalization (bottomMoment (topF g)) (bottomMoment topZ)))
    markedCovariancePreserved normalization f g =
      trans
        (cong (λ x → x -ℝ
          (Weld.quotient normalization (fineMoment (topF f)) (fineMoment topZ)
            *ℝ Weld.quotient normalization (fineMoment (topF g)) (fineMoment topZ)))
          (normalizedMomentPreserved normalization (topFG f g)))
        (trans
          (cong (λ x → Weld.quotient normalization (bottomMoment (topFG f g))
            (bottomMoment topZ) -ℝ
            (x *ℝ Weld.quotient normalization (fineMoment (topF g)) (fineMoment topZ)))
            (normalizedMomentPreserved normalization (topF f)))
          (cong (λ x → Weld.quotient normalization (bottomMoment (topFG f g))
            (bottomMoment topZ) -ℝ
            (Weld.quotient normalization (bottomMoment (topF f)) (bottomMoment topZ) *ℝ x))
            (normalizedMomentPreserved normalization (topF g))))
