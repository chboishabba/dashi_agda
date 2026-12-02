module DASHI.Physics.YangMills.YMClayW1ActualVariableWilsonSourceExact where

------------------------------------------------------------------------
-- SOURCE CALIBRATION / DASHI EXTENSION
--
-- Tadeusz Bałaban, "Averaging Operations for Lattice Gauge Theories",
-- Communications in Mathematical Physics 98 (1985), 17--51,
-- DOI: 10.1007/BF01211042; and "Renormalization Group Approach to Lattice
-- Gauge Field Theories. I", Communications in Mathematical Physics 109
-- (1987), 249--301, DOI: 10.1007/BF01215223.  These sources supply the
-- finite averaging/Haar setting.  The variable-pair codec, physical finite
-- cutoff Wilson density, and W1 covariance equality here are DASHI
-- reconstructions and extensions, not source-authored theorems.  This module
-- does not prove literal CMP98 Q, successive-blocking compatibility, or
-- sourceStepIsEquation171Mass, and makes no Clay promotion claim.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Data.Nat.Properties using (*-assoc; *-comm; *-distribˡ-+; +-suc; +-identityʳ)
open import Data.Vec.Base using (Vec)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; subst; trans)

open import DASHI.Foundations.RealAnalysisAxioms using (ℝ)

import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceGaugeExact as Trace
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Haar
import DASHI.Physics.YangMills.YMClaySUNProductHaarGaugeFromOneLinkExact as Bilateral
import DASHI.Physics.YangMills.BalabanPeriodicTorus4Carrier as Torus
import DASHI.Physics.YangMills.YMClayNativePositiveBondEnumerationVectorExact as Codec
import DASHI.Physics.YangMills.YMClayOriginalWilsonF19ConcreteWeightExact as Original
import DASHI.Physics.YangMills.YMClayOriginalWilsonPairSpectatorDecoderExact as Split
import DASHI.Physics.YangMills.YMClayStrictPositiveRealExponentialCoreExact as Exp
import DASHI.Physics.YangMills.YangMillsClayPinnedPhysicalCarriersExact as Physical
import DASHI.Physics.YangMills.YMClaySUNVariablePhysicalCutoffFamilyExact as Phys
import DASHI.Physics.YangMills.YMClayW1F19IntegratedCovarianceMomentWeldExact as Weld
import DASHI.Physics.YangMills.YMClayW1SourceFamilyNormalizedCovarianceWeldExact as Fam
import DASHI.Physics.YangMills.YMClayW1VariableScaleSourceFamilyExact as Var

open import DASHI.Physics.YangMills.YMClayW1VariableDyadicArityExact public
import DASHI.Physics.YangMills.YMClayR445VariableDyadicBondSlotExact as Geo

geometrySideExact : ∀ m → (suc m * 2) ≡ suc (m + suc m)
geometrySideExact m = trans (*-comm (suc m) 2) (sym (fineSideDouble m))

geometryCountExact : ∀ m →
  Codec.originalPositiveBondCount (suc m * 2) ≡ fineCount m
geometryCountExact m = cong Codec.originalPositiveBondCount (geometrySideExact m)

physicalUnsort : ∀ {A : Set} (m : Nat) → Vec A (fineCount m) → Vec A (fineCount m)
physicalUnsort {A} m v =
  subst (Vec A) (geometryCountExact m)
    (Geo.PhysicalPermutation.unsortedVector (suc m)
      (subst (Vec A) (sym (geometryCountExact m)) v))

physicalSort : ∀ {A : Set} (m : Nat) → Vec A (fineCount m) → Vec A (fineCount m)
physicalSort {A} m v =
  subst (Vec A) (geometryCountExact m)
    (Geo.PhysicalPermutation.sortedVector (suc m)
      (subst (Vec A) (sym (geometryCountExact m)) v))

physicalUnsortSort : ∀ {A : Set} m (v : Vec A (fineCount m)) →
  physicalUnsort m (physicalSort m v) ≡ v
physicalUnsortSort {A} m v =
  let eq = geometryCountExact m
      x = subst (Vec A) (sym eq) v
  in trans
      (cong (λ z → subst (Vec A) eq (Geo.PhysicalPermutation.unsortedVector (suc m) z))
        (unsubstThenSubst eq (Geo.PhysicalPermutation.sortedVector (suc m) x)))
      (trans
        (cong (subst (Vec A) eq) (Geo.PhysicalPermutation.sortedRoundTrip (suc m) x))
        (substThenUnsubst eq v))

physicalSortUnsort : ∀ {A : Set} m (v : Vec A (fineCount m)) →
  physicalSort m (physicalUnsort m v) ≡ v
physicalSortUnsort {A} m v =
  let eq = geometryCountExact m
      x = subst (Vec A) (sym eq) v
  in trans
      (cong (λ z → subst (Vec A) eq (Geo.PhysicalPermutation.sortedVector (suc m) z))
        (unsubstThenSubst eq (Geo.PhysicalPermutation.unsortedVector (suc m) x)))
      (trans
        (cong (subst (Vec A) eq) (Geo.PhysicalPermutation.unsortedRoundTrip (suc m) x))
        (substThenUnsubst eq v))

module _ {Matrix Complex : Set} {N : Nat}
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
  Pair = Var.Pair theory oneLink bilateral

  joinChartBonds :
    (m : Nat) →
    Vec Pair (pairCount m) →
    Vec Link (spectatorCount m) →
    Vec Link (Codec.originalPositiveBondCount (suc (m + suc m)))
  joinChartBonds m pairs spectators =
    subst (Vec Link) (codecLength m)
      (Original.appendVec (Original.flattenPairs pairs) spectators)

  splitChartBonds :
    (m : Nat) →
    Vec Link (Codec.originalPositiveBondCount (suc (m + suc m))) →
    Torus.Product
      (Vec Pair (pairCount m))
      (Vec Link (spectatorCount m))
  splitChartBonds m links =
    Split.splitOriginalPairsSpectators {A = Link}
      {n = pairCount m} {m = spectatorCount m}
      (subst (Vec Link) (sym (codecLength m)) links)

  splitJoinChartBonds :
    (m : Nat) →
    ∀ pairs spectators →
      splitChartBonds m (joinChartBonds m pairs spectators)
        ≡ Torus.pair pairs spectators
  splitJoinChartBonds m pairs spectators =
    trans
      (cong
        (Split.splitOriginalPairsSpectators {A = Link}
          {n = pairCount m} {m = spectatorCount m})
        (unsubstThenSubst (codecLength m)
          (Original.appendVec (Original.flattenPairs pairs) spectators)))
      (Split.splitJoinedOriginalExactly pairs spectators)

  joinSplitChartBonds :
    (m : Nat) →
    ∀ links →
      joinChartBonds
        m (Torus.first (splitChartBonds m links))
        (Torus.second (splitChartBonds m links))
      ≡ links
  joinSplitChartBonds m links =
    trans
      (cong
        (λ xs → subst (Vec Link) (codecLength m) xs)
        (Split.joinedSplitOriginalExactly {A = Link}
          {n = pairCount m} {m = spectatorCount m}
          (subst (Vec Link) (sym (codecLength m)) links)))
      (substThenUnsubst (codecLength m) links)

  -- Canonical concatenation is chart order, not native field order.
  joinFineBonds :
    (m : Nat) → Vec Pair (pairCount m) → Vec Link (spectatorCount m) →
    Vec Link (fineCount m)
  joinFineBonds m pairs spectators =
    physicalUnsort m (joinChartBonds m pairs spectators)

  splitFineBonds :
    (m : Nat) → Vec Link (fineCount m) →
    Torus.Product (Vec Pair (pairCount m)) (Vec Link (spectatorCount m))
  splitFineBonds m links = splitChartBonds m (physicalSort m links)

  splitJoinFineBonds : (m : Nat) → ∀ pairs spectators →
    splitFineBonds m (joinFineBonds m pairs spectators) ≡ Torus.pair pairs spectators
  splitJoinFineBonds m pairs spectators =
    trans
      (cong (splitChartBonds m) (physicalSortUnsort m (joinChartBonds m pairs spectators)))
      (splitJoinChartBonds m pairs spectators)

  joinSplitFineBonds : (m : Nat) → ∀ links →
    joinFineBonds m (Torus.first (splitFineBonds m links))
      (Torus.second (splitFineBonds m links)) ≡ links
  joinSplitFineBonds m links =
    trans
      (cong (physicalUnsort m) (joinSplitChartBonds m (physicalSort m links)))
      (physicalUnsortSort m links)

  physicalWeight :
    (m : Nat) →
    Vec Pair (pairCount m) →
    Vec Link (spectatorCount m) →
    ℝ
  physicalWeight m pairs spectators =
    Physical.density
      (Phys.physicalFiniteCutoffMeasure
        theory traceData exponential beta oneLink bilateral divide
        (m + suc m))
      (Codec.decodeOriginalBonds (suc (m + suc m))
        (joinFineBonds m pairs spectators))

  module Source =
    Var.Variable theory oneLink bilateral pairCount spectatorCount

  actualVariableWilsonIndexedSourceFamily :
    Fam.W1IndexedSourceFamily Nat Source.Test
  actualVariableWilsonIndexedSourceFamily =
    Source.variableWeightIndexedSourceFamily physicalWeight

  actualVariableWilsonCovarianceAt :
    (normalization : Weld.NormalizedExpectation) →
    (m : Nat) →
    ∀ left right →
      Fam.fineCovariance
        (Fam.W1IndexedSourceFamily.familyAt
          actualVariableWilsonIndexedSourceFamily m)
        normalization left right
        ≡ Fam.coarseCovariance
            (Fam.W1IndexedSourceFamily.familyAt
              actualVariableWilsonIndexedSourceFamily m)
            normalization left right
  actualVariableWilsonCovarianceAt =
    Source.covarianceAt physicalWeight
