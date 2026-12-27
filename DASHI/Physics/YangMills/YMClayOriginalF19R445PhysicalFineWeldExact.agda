module DASHI.Physics.YangMills.YMClayOriginalF19R445PhysicalFineWeldExact where

------------------------------------------------------------------------
-- P0/F19-R445 same-object weld.
--
-- Source calibration: the commuting-square declarations in
-- YMClayOriginalF19R445ActualSortedVectorBIDIExact.agda and the finite
-- codec round trips in YMClayR445CanonicalBondPermutationCodecExact.agda.
-- This module is a DASHI transport theorem, not a claim made by those
-- source-calibration modules and not a physical large-field estimate.
------------------------------------------------------------------------

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans)
import Data.Vec.Base as Vec
open import Data.Product as Pair using (_×_; _,_)

import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Haar
import DASHI.Physics.YangMills.YMClayNative1024WeightedWilsonReindexExact as Original
import DASHI.Physics.YangMills.YMClayNative1024ClosedReindexHaarConsequencesExact as Sorted
import DASHI.Physics.YangMills.YMClayNativePositiveBondEnumerationVectorExact as Codec
import DASHI.Physics.YangMills.YMClayR445CanonicalBondPermutationCodecExact as R445
import DASHI.Physics.YangMills.YMClayOriginalF19R445ActualSortedVectorBIDIExact as BIDI
import DASHI.Physics.YangMills.BalabanPeriodicTorus4Carrier as Torus
import DASHI.Physics.YangMills.YMClayOriginalWilsonF19ConcreteWeightExact as F19Physical
import DASHI.Physics.YangMills.YMClayR445FlatPairedHaarIntegrationExact as Flat

module _
  {Matrix Complex : Set} {N : Nat}
  (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
  where

  Link : Set
  Link = SUN.SUNMatrixElement theory

  -- The R445 residual-to-canonical decoder is exactly the inverse of the
  -- actual F19 sort. This is the generic pointwise transport used by the
  -- physical R445/F19 density weld; the finite residual/canonical count
  -- is already definitionally the 1024-link source count at this endpoint.
  originalR445CanonicalPhysicalFineEqualsInverseF19Sort :
    ∀ (canonical : Vec.Vec Link (Codec.originalPositiveBondCount 4)) →
    Haar.permuteLinks (Original.inverseProgram (Sorted.actualPairProgram theory))
      (R445.originalR445CanonicalToPairResidual canonical)
    ≡ Codec.decodeOriginalBonds 4 canonical
  originalR445CanonicalPhysicalFineEqualsInverseF19Sort canonical =
    trans
      (sym (cong (Haar.permuteLinks (Original.inverseProgram
        (Sorted.actualPairProgram theory)))
        (BIDI.originalPhysicalF19ActualSortIsOriginalR445Codec
          theory (Codec.decodeOriginalBonds 4 canonical))))
      (Original.inverseAfterForward
        (Sorted.actualPairProgram theory)
        (Codec.decodeOriginalBonds 4 canonical))

  -- The native pair reconstitution uses Agda's ordinary product, whereas
  -- the source F19 surface uses the torus carrier's named product.  This is
  -- an explicit structural conversion; no cast or proof-irrelevant coercion
  -- is used to identify the two carriers.
  toF19Pair : Link × Link → Torus.Product Link Link
  toF19Pair (left , right) = Torus.pair left right

  toF19Pairs : ∀ {n} → Vec.Vec (Link × Link) n →
    Vec.Vec (Torus.Product Link Link) n
  toF19Pairs [] = []
  toF19Pairs (pair ∷ pairs) =
    toF19Pair pair ∷ toF19Pairs pairs

  nativePairReconstitute :
    ∀ {n} → Vec.Vec Link n → Vec.Vec Link n → Vec.Vec (Link × Link) n
  nativePairReconstitute [] [] = []
  nativePairReconstitute (W ∷ coarse) (U ∷ relative) =
    (U , SUN.sunMultiply theory (SUN.sunInverse theory U) W)
      ∷ nativePairReconstitute coarse relative

  -- The two flatteners now agree on the converted carrier.  Keeping this
  -- equality explicit is the source-specific bridge needed by the physical
  -- F19 Wilson surface.
  f19PairsAndSpectatorsEqualsNativeFlat :
    ∀ (coarse relative : Vec.Vec Link 64) (interior : Vec.Vec Link 896) →
    F19Physical.originalPairsAndSpectators
      (toF19Pairs (nativePairReconstitute coarse relative)) interior
    ≡
    subst (Vec.Vec Link)
      (sym Codec.originalSideFourCountIs1024)
      (Flat.appendVec
        (Flat.flattenPairs (nativePairReconstitute coarse relative))
        interior)
  f19PairsAndSpectatorsEqualsNativeFlat coarse relative interior = refl

  -- Exact same-object transport to the R445 decoder.  The premise is
  -- intentionally the missing source identification: the current
  -- commuting-square theorem identifies the actual sorted vector with
  -- R445, but does not identify an arbitrary locally reconstructed
  -- (coarse, relative, interior) flat vector with that decoder.  Once
  -- that source-owned equality is available, the physical F19 surface
  -- follows without a cast, postulate, or surrogate observable.
  originalNativeF19SurfaceEqualsR445CanonicalDecoder :
    ∀ (coarse relative : Vec.Vec Link 64)
      (interior : Vec.Vec Link 896)
      (canonical : Vec.Vec Link (Codec.originalPositiveBondCount 4)) →
    subst (Vec.Vec Link)
      (sym Codec.originalSideFourCountIs1024)
      (Flat.appendVec
        (Flat.flattenPairs (nativePairReconstitute coarse relative))
        interior)
    ≡ R445.originalR445CanonicalToPairResidual canonical →
    F19Physical.originalPairsAndSpectators
      (toF19Pairs (nativePairReconstitute coarse relative)) interior
    ≡ R445.originalR445CanonicalToPairResidual canonical
  originalNativeF19SurfaceEqualsR445CanonicalDecoder
    coarse relative interior canonical flatIsR445 =
    trans
      (f19PairsAndSpectatorsEqualsNativeFlat coarse relative interior)
      flatIsR445

