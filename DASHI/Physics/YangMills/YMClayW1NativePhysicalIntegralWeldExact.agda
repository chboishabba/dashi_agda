module DASHI.Physics.YangMills.YMClayW1NativePhysicalIntegralWeldExact where

-- Connect the actual arbitrary-size ORIGINAL native Wilson measure
-- used by E1 to W1's pair/spectator conditional integrals. This is
-- literal weighted reindexing, not a new physical measure or a claim
-- that the effective density is the next bare Wilson density.
-- All spectator links and marks are retained. No printed Q input.

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Vec.Base using (Vec)
import Data.Vec.Base as V
open import Relation.Binary.PropositionalEquality using
  (cong; cong₂; sym; trans; subst)
open import DASHI.Foundations.RealAnalysisAxioms using (ℝ; _*ℝ_; _-ℝ_)

import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceGaugeExact as Trace
import DASHI.Physics.YangMills.YMClayStrictPositiveRealExponentialCoreExact as Exp
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Haar
import DASHI.Physics.YangMills.YMClaySUNProductHaarGaugeFromOneLinkExact as Bilateral
import DASHI.Physics.YangMills.YMClaySUNPeriodicWilsonDensityCoreExact as Density
import DASHI.Physics.YangMills.YMClaySUNVariablePhysicalCutoffFamilyExact as Phys
import DASHI.Physics.YangMills.YangMillsClayPinnedPhysicalCarriersExact as Physical
import DASHI.Physics.YangMills.YangMillsPhysicalFiniteMeasureCylinderAlgebraExact as Finite
import DASHI.Physics.YangMills.YMClayNativePositiveBondEnumerationVectorExact as Codec
import DASHI.Physics.YangMills.YMClayNative1024WeightedWilsonReindexExact as Cong
import DASHI.Physics.YangMills.YMClayOriginalWilsonF19ConcreteWeightExact as Original
import DASHI.Physics.YangMills.YMClayOriginalWilsonPairSpectatorDecoderExact as Split
import DASHI.Physics.YangMills.YMClaySUNWeightedDisjointPairFibreReparamExact as Fibre
import DASHI.Physics.YangMills.YMClayW1VariableScaleSourceFamilyExact as Var
import DASHI.Physics.YangMills.YMClayW1ActualVariableWilsonSourceExact as Actual
import DASHI.Physics.YangMills.YMClayR445VariableDyadicBondSlotExact as Geo
import DASHI.Physics.YangMills.YMClaySUNNativeBlockedPositiveHolonomyExact as Block
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicBondPathBianchiExact as Bond
import DASHI.Physics.YangMills.BalabanPeriodicTorus4Carrier as Torus

module _
    {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (exponential : Exp.StrictPositiveRealExponential)
    (beta : Nat → ℝ)
    (oneLink : Haar.OneLinkProductHaar (SUN.SUNMatrixElement theory))
    (bilateral : Bilateral.OneLinkSUNBilateralHaar theory oneLink)
    (divide : ℝ → ℝ → ℝ)
  where

  Link : Set
  Link = SUN.SUNMatrixElement theory

  Pair : Set
  Pair = Torus.Product Link Link

  module Source = Var.Variable theory oneLink bilateral
    Actual.pairCount Actual.spectatorCount

  join = Actual.joinFineBonds theory traceData exponential beta
    oneLink bilateral divide

  physicalWeight = Actual.physicalWeight theory traceData exponential beta
    oneLink bilateral divide

  castIntegral :
    ∀ {n m} (eq : n ≡ m) (weight : Vec Link m → ℝ) →
    Haar.productIntegral oneLink
      (λ v → weight (subst (Vec Link) eq v))
    ≡ Haar.productIntegral oneLink weight
  castIntegral refl weight = refl

  -- Transport the already proved native physical permutation through
  -- the finite arity equality. No second Haar permutation assumption.
  physicalUnsortIntegral :
    ∀ m (weight : Vec Link (Actual.fineCount m) → ℝ) →
    Haar.productIntegral oneLink weight
    ≡ Haar.productIntegral oneLink
      (λ sorted → weight (Actual.physicalUnsort m sorted))
  physicalUnsortIntegral m weight =
    let eq = Actual.geometryCountExact m
        castWeight = λ v → weight (subst (Vec Link) eq v)
        sortedWeight = λ v → weight (Actual.physicalUnsort m v)
    in trans (sym (castIntegral eq weight))
      (trans
        (Geo.PhysicalPermutation.physicalWeightedHaarReindex
          (suc m) oneLink castWeight)
        (trans
          (Cong.productIntegralCongruent oneLink
            (λ v → castWeight (Geo.PhysicalPermutation.unsortedVector (suc m) v))
            (λ v → sortedWeight (subst (Vec Link) eq v))
            (λ v → sym (cong
              (λ z → castWeight
                (Geo.PhysicalPermutation.unsortedVector (suc m) z))
              (Actual.unsubstThenSubst eq v))))
          (castIntegral eq sortedWeight)))

  splitHead :
    ∀ {n s} (first second : Link)
      (tail : Vec Link (Original.twice n + s)) →
    Split.splitOriginalPairsSpectators {n = suc n} {m = s}
      (first V.∷ second V.∷ tail)
    ≡ Torus.pair
      (Torus.pair first second V.∷
        Torus.first (Split.splitOriginalPairsSpectators {n = n} {m = s} tail))
      (Torus.second (Split.splitOriginalPairsSpectators {n = n} {m = s} tail))
  splitHead {n} {s} first second tail
    with Split.splitOriginalPairsSpectators {n = n} {m = s} tail
  ... | Torus.pair pairs spectators = refl

  -- The all-pair integral is exactly the ordinary Haar integral over
  -- the flattened vector. Prove by induction on the actual pair count.
  splitIntegral :
    ∀ {n s} (weight : Vec Pair n → Vec Link s → ℝ) →
    Haar.productIntegral oneLink
      (λ raw → weight
        (Torus.first (Split.splitOriginalPairsSpectators {n = n} {m = s} raw))
        (Torus.second (Split.splitOriginalPairsSpectators {n = n} {m = s} raw)))
    ≡ Fibre.finePairsIntegral theory oneLink bilateral
      (λ pairs → Haar.productIntegral oneLink (weight pairs))
  splitIntegral {n = zero} weight = refl
  splitIntegral {n = suc n} {s} weight =
    Haar.integrateCongruent oneLink _ _
      (λ first → Haar.integrateCongruent oneLink _ _
        (λ second →
          trans
            (Cong.productIntegralCongruent oneLink _ _
              (λ tail → cong
                (λ ps → weight (Torus.first ps) (Torus.second ps))
                (splitHead {n = n} {s = s} first second tail)))
            (splitIntegral {n = n} {s = s}
              (λ pairs spectators → weight
                (Torus.pair first second V.∷ pairs) spectators))))

  -- Full physical canonical integral equals W1's actual pair/spectator
  -- coefficient for EVERY original weight (including arbitrary marks).
  canonicalIntegralIsFineCoefficient :
    ∀ m (weight : Vec Link (Actual.fineCount m) → ℝ) →
    Haar.productIntegral oneLink weight
    ≡ Source.fineCoefficient m
      (λ pairs spectators → weight (join m pairs spectators))
  canonicalIntegralIsFineCoefficient m weight =
    let eq = Actual.codecLength m
        sortedWeight = λ v → weight (Actual.physicalUnsort m v)
    in trans (physicalUnsortIntegral m weight)
      (trans (sym (castIntegral eq sortedWeight))
        (trans
          (Cong.productIntegralCongruent oneLink _ _
            (λ raw → cong
              (λ vector → sortedWeight (subst (Vec Link) eq vector))
              (sym (Split.joinedSplitOriginalExactly
                {n = Actual.pairCount m} {m = Actual.spectatorCount m} raw))))
          (splitIntegral
            {n = Actual.pairCount m} {s = Actual.spectatorCount m}
            (λ pairs spectators → weight (join m pairs spectators)))))

  canonicalIntegralIsCoarseCoefficient :
    ∀ m (weight : Vec Link (Actual.fineCount m) → ℝ) →
    Haar.productIntegral oneLink weight
    ≡ Source.coarseCoefficient m
      (λ pairs spectators → weight (join m pairs spectators))
  canonicalIntegralIsCoarseCoefficient m weight =
    trans (canonicalIntegralIsFineCoefficient m weight)
      (Source.coefficientEqual m
        (λ pairs spectators → weight (join m pairs spectators)))

  -- This is the physical finite cutoff family used by the native
  -- E1 source through the existing strict-positive exp adapter.
  measure : ∀ n → Physical.PhysicalFiniteYMMeasure
    (Phys.linksAt theory traceData exponential beta oneLink bilateral divide n) ℝ
  measure = Phys.physicalFiniteCutoffMeasure theory traceData exponential beta
    oneLink bilateral divide

  fineTest : Nat → Set
  fineTest m = Phys.linksAt theory traceData exponential beta
    oneLink bilateral divide (m + suc m) → ℝ

  markedWeight :
    ∀ m → fineTest m → Vec Pair (Actual.pairCount m) →
    Vec Link (Actual.spectatorCount m) → ℝ
  markedWeight m f pairs spectators =
    physicalWeight m pairs spectators *ℝ
      f (Codec.decodeOriginalBonds (suc (m + suc m))
        (join m pairs spectators))

  actualNativePartitionIsW1Coarse :
    ∀ m →
    Physical.partitionFunction (measure (m + suc m))
    ≡ Source.coarseCoefficient m (physicalWeight m)
  actualNativePartitionIsW1Coarse m =
    canonicalIntegralIsCoarseCoefficient m
      (λ vector → Physical.density (measure (m + suc m))
        (Codec.decodeOriginalBonds (suc (m + suc m)) vector))

  actualNativeNumeratorIsW1Coarse :
    ∀ m (f : fineTest m) →
    Finite.unnormalizedNumerator (measure (m + suc m)) f
    ≡ Source.coarseCoefficient m (markedWeight m f)
  actualNativeNumeratorIsW1Coarse m f =
    canonicalIntegralIsCoarseCoefficient m
      (λ vector →
        Physical.density (measure (m + suc m))
          (Codec.decodeOriginalBonds (suc (m + suc m)) vector)
        *ℝ f (Codec.decodeOriginalBonds (suc (m + suc m)) vector))

  actualNativeExpectationIsW1Coarse :
    ∀ m (f : fineTest m) →
    Physical.normalizedExpectation (measure (m + suc m)) f
    ≡ divide (Source.coarseCoefficient m (markedWeight m f))
        (Source.coarseCoefficient m (physicalWeight m))
  actualNativeExpectationIsW1Coarse m f =
    cong₂ divide (actualNativeNumeratorIsW1Coarse m f)
      (actualNativePartitionIsW1Coarse m)

  actualNativeCovarianceIsW1Coarse :
    ∀ m (f g : fineTest m) →
    (Physical.normalizedExpectation (measure (m + suc m))
      (λ links → f links *ℝ g links)
      -ℝ (Physical.normalizedExpectation (measure (m + suc m)) f
        *ℝ Physical.normalizedExpectation (measure (m + suc m)) g))
    ≡ (divide
        (Source.coarseCoefficient m
          (markedWeight m (λ links → f links *ℝ g links)))
        (Source.coarseCoefficient m (physicalWeight m))
      -ℝ (divide (Source.coarseCoefficient m (markedWeight m f))
          (Source.coarseCoefficient m (physicalWeight m))
        *ℝ divide (Source.coarseCoefficient m (markedWeight m g))
          (Source.coarseCoefficient m (physicalWeight m))))
  actualNativeCovarianceIsW1Coarse m f g =
    cong₂ _-ℝ_ (actualNativeExpectationIsW1Coarse m (λ links → f links *ℝ g links))
      (cong₂ _*ℝ_ (actualNativeExpectationIsW1Coarse m f)
        (actualNativeExpectationIsW1Coarse m g))

  -- Link W1's actual selected pair vector to E1's native blocked field.
  -- The path equality itself is an existing Geo.DyadicPath theorem.
  pairVectorProduct :
    ∀ {B : Set} (xs : List B) (left right : B → Link) →
    Fibre.actualPairBlockVector theory oneLink bilateral
      (Codec.listValues xs (λ b → Torus.pair (left b) (right b)))
    ≡ Codec.listValues xs
      (λ b → SUN.sunMultiply theory (left b) (right b))
  pairVectorProduct [] left right = refl
  pairVectorProduct (b ∷ bs) left right =
    cong (V._∷_ (SUN.sunMultiply theory (left b) (right b)))
      (pairVectorProduct bs left right)

  nativeBlockedVectorIsW1PairVector :
    ∀ m (fine : Geo.Geometry.FineBond (suc m) → Link) →
    Fibre.actualPairBlockVector theory oneLink bilateral
      (Actual.Positional.selectedPairs m fine)
    ≡ Codec.encodeOriginalBonds (suc m)
      (Block.nativeSUNBlockLinks {m = m} {l = 1} theory fine)
  nativeBlockedVectorIsW1PairVector m fine =
    let group = Density.periodicSUNLinkGroup theory in
    trans
      (pairVectorProduct (Geo.Geometry.coarseLabels (suc m))
        (λ b → fine (Geo.Geometry.firstFineBond (suc m) b))
        (λ b → fine (Geo.Geometry.secondFineBond (suc m) b)))
      (Codec.listValuesCong (Geo.Geometry.coarseLabels (suc m))
        (Geo.DyadicPath.selectedPairProduct {m = m} group fine)
        (Block.nativeSUNBlockLinks {m = m} {l = 1} theory fine)
        (Geo.DyadicPath.selectedPairIsNativePath {m = m} group fine))
