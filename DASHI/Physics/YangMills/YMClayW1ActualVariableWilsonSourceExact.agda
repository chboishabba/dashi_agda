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
import Data.Vec.Base as V
open import Agda.Builtin.List using (List; []; _∷_)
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


------------------------------------------------------------------------
-- Positional comparison with the ORIGINAL bond-label enumeration.
-- Erase dependent lengths only during equality proof; injectivity brings
-- the equality back to the exact source vector. This avoids comparing
-- different arithmetic equality proofs or introducing function extensionality.
------------------------------------------------------------------------

vectorList : ∀ {A : Set} {n : Nat} → Vec A n → List A
vectorList V.[] = []
vectorList (x V.∷ xs) = x ∷ vectorList xs

listHeadEqual : ∀ {A : Set} {a b : A} {as bs : List A} →
  (a ∷ as) ≡ (b ∷ bs) → a ≡ b
listHeadEqual refl = refl

listTailEqual : ∀ {A : Set} {a b : A} {as bs : List A} →
  (a ∷ as) ≡ (b ∷ bs) → as ≡ bs
listTailEqual refl = refl

vectorListInjective : ∀ {A : Set} {n : Nat} {xs ys : Vec A n} →
  vectorList xs ≡ vectorList ys → xs ≡ ys
vectorListInjective {xs = V.[]} {ys = V.[]} refl = refl
vectorListInjective {xs = x V.∷ xs} {ys = y V.∷ ys} eq =
  cong₂ V._∷_ (listHeadEqual eq) (vectorListInjective (listTailEqual eq))

vectorListCast : ∀ {A : Set} {n k : Nat} (eq : n ≡ k) (xs : Vec A n) →
  vectorList (subst (Vec A) eq xs) ≡ vectorList xs
vectorListCast refl xs = refl

vectorListValues : ∀ {A B : Set} (xs : List A) (f : A → B) →
  vectorList (Codec.listValues xs f) ≡ Torus.map f xs
vectorListValues [] f = refl
vectorListValues (x ∷ xs) f = cong (λ ys → f x ∷ ys) (vectorListValues xs f)

vectorListAppend : ∀ {A : Set} {n k : Nat} (xs : Vec A n) (ys : Vec A k) →
  vectorList (Original.appendVec xs ys) ≡ Torus._++_ (vectorList xs) (vectorList ys)
vectorListAppend V.[] ys = refl
vectorListAppend (x V.∷ xs) ys = cong (λ rest → x ∷ rest) (vectorListAppend xs ys)

listMapAppend : ∀ {A B : Set} (f : A → B) (xs ys : List A) →
  Torus.map f (Torus._++_ xs ys) ≡ Torus._++_ (Torus.map f xs) (Torus.map f ys)
listMapAppend f [] ys = refl
listMapAppend f (x ∷ xs) ys = cong (λ rest → f x ∷ rest) (listMapAppend f xs ys)

listMapCompose : ∀ {A B C : Set} (f : B → C) (g : A → B) (xs : List A) →
  Torus.map f (Torus.map g xs) ≡ Torus.map (λ x → f (g x)) xs
listMapCompose f g [] = refl
listMapCompose f g (x ∷ xs) = cong (λ rest → f (g x) ∷ rest) (listMapCompose f g xs)

-- Pair flattening in the exact same coarse-major, phase-minor order as
-- the cartesian labels: each first link, then second link.
selectedPairList : ∀ {A S B : Set} (xs : List A) (s t : S)
    (read : Torus.Product A S → B) →
  vectorList (Original.flattenPairs
    (Codec.listValues xs (λ x → Torus.pair (read (Torus.pair x s)) (read (Torus.pair x t)))))
  ≡ Torus.map read (Torus.cartesian xs (s ∷ t ∷ []))
selectedPairList [] s t read = refl
selectedPairList (x ∷ xs) s t read =
  cong (λ rest → read (Torus.pair x s) ∷ read (Torus.pair x t) ∷ rest)
    (selectedPairList xs s t read)

module Positional (m : Nat) {A : Set} where
  module G = Geo.Geometry (suc m)
  module P = Geo.PhysicalPermutation (suc m)

  selectedPairs : (G.FineBond → A) → Vec (Torus.Product A A) (pairCount m)
  selectedPairs f = Codec.listValues G.coarseLabels
    (λ b → Torus.pair (f (G.firstFineBond b)) (f (G.secondFineBond b)))

  spectatorArity : Codec.listLength G.spectatorLabels ≡ spectatorCount m
  spectatorArity = trans G.spectatorLabelCount (*-comm (pairCount m) 14)

  spectators : (G.FineBond → A) → Vec A (spectatorCount m)
  spectators f = subst (Vec A) spectatorArity
    (Codec.listValues G.spectatorLabels (λ label → f (G.encode label)))

  -- The source vectors contain exactly the declared original fine links,
  -- in the same order as targetLabels, including all spectator offsets.
  flatIsTarget : (f : G.FineBond → A) →
    vectorList (Original.appendVec (Original.flattenPairs (selectedPairs f)) (spectators f))
    ≡ Torus.map f G.targetLabels
  flatIsTarget f =
    trans (vectorListAppend (Original.flattenPairs (selectedPairs f)) (spectators f))
      (trans
        (cong₂ Torus._++_
          (selectedPairList G.coarseLabels Torus.zeroᵢ (Torus.sucᵢ Torus.zeroᵢ)
            (λ label → f (G.encode label)))
          (trans (vectorListCast spectatorArity
            (Codec.listValues G.spectatorLabels (λ label → f (G.encode label))))
            (vectorListValues G.spectatorLabels (λ label → f (G.encode label)))))
        (trans
          (sym (listMapAppend (λ label → f (G.encode label)) G.pairLabels G.spectatorLabels))
          (sym (listMapCompose f G.encode (Torus._++_ G.pairLabels G.spectatorLabels)))))

  canonicalVector : (G.FineBond → A) → Vec A (fineCount m)
  canonicalVector f = subst (Vec A) (geometryCountExact m)
    (Codec.encodeOriginalBonds (suc m * 2) f)

  sortedIsTarget : (f : G.FineBond → A) →
    vectorList (physicalSort m (canonicalVector f)) ≡ Torus.map f G.targetLabels
  sortedIsTarget f =
    trans
      (cong (λ v → vectorList (subst (Vec A) (geometryCountExact m) (P.sortedVector v)))
        (unsubstThenSubst (geometryCountExact m) (Codec.encodeOriginalBonds (suc m * 2) f)))
      (trans
        (vectorListCast (geometryCountExact m)
          (P.sortedVector (Codec.encodeOriginalBonds (suc m * 2) f)))
        (trans
          (vectorListCast G.targetCount (G.toPairSpectator (Codec.encodeOriginalBonds (suc m * 2) f)))
          (trans
            (cong vectorList (Codec.encodeFieldPointwise G.targetFinite
              (Codec.decodeOriginalBonds (suc m * 2) (Codec.encodeOriginalBonds (suc m * 2) f))
              f (Codec.originalBondsDecodeEncodeAt (suc m * 2) f)))
            (vectorListValues G.targetLabels f))))

  -- Literal positional equality at every dyadic side. No extra premises.
  sortedEqualsChart : (f : G.FineBond → A) →
    physicalSort m (canonicalVector f) ≡
      subst (Vec A) (codecLength m)
        (Original.appendVec (Original.flattenPairs (selectedPairs f)) (spectators f))
  sortedEqualsChart f = vectorListInjective
    (trans (sortedIsTarget f)
      (sym (trans
        (vectorListCast (codecLength m)
          (Original.appendVec (Original.flattenPairs (selectedPairs f)) (spectators f)))
        (flatIsTarget f))))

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

  -- Both directions attach the positional proof to the actual source,
  -- not merely to a separate list model.
  splitOriginalFieldAtPhysicalPositions :
    (m : Nat) (f : Geo.Geometry.FineBond (suc m) → Link) →
    splitFineBonds m (Positional.canonicalVector m f) ≡
      Torus.pair (Positional.selectedPairs m f) (Positional.spectators m f)
  splitOriginalFieldAtPhysicalPositions m f =
    trans (cong (splitChartBonds m) (Positional.sortedEqualsChart m f))
      (splitJoinChartBonds m (Positional.selectedPairs m f) (Positional.spectators m f))

  joinOriginalFieldAtPhysicalPositions :
    (m : Nat) (f : Geo.Geometry.FineBond (suc m) → Link) →
    joinFineBonds m (Positional.selectedPairs m f) (Positional.spectators m f) ≡
      Positional.canonicalVector m f
  joinOriginalFieldAtPhysicalPositions m f =
    trans (cong (physicalUnsort m) (sym (Positional.sortedEqualsChart m f)))
      (physicalUnsortSort m (Positional.canonicalVector m f))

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
