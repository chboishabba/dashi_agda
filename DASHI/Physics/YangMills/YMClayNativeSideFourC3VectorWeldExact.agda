module DASHI.Physics.YangMills.YMClayNativeSideFourC3VectorWeldExact where

------------------------------------------------------------------------
-- R443-C3: selected ORIGINAL side-four native SU(N)/SU(2) C3 in Vec form.
--
-- This is NOT an independently supplied "permutation invariant" action.
-- The spatial rotation is the exact existing CMP119 selected field C3:
-- (x0,x1,x2,x3) -> (x0,x3,x1,x2), with the matching 0,1,2,3
-- -> 0,2,3,1 axis permutation, and the original native side-four
-- forward-bond pullback of YMClayNativeRationalSU2Side4C3CarrierWeldExact.
--
-- The finite physical vector is the original 1024 positive-bond codec.
-- Proves exact vector C3 action, both inverses and third iterate = identity.
-- No new test field, action or full-function extensionality is supplied.
--
-- Unlike the generic --safe finite codec, this module imports existing
-- CMP119 C3 owners whose real analytic source chain is not audited safe.
-- Finite Haar/Fubini invariance still requires a concrete syntactic
-- LinkPermutation of adjacent swaps, or an independent finite general
-- bijection Fubini lemma. It is NOT inferred from mere bijectivity here.
--
-- Wilson/Balaban/previous DASHI native C3 theorem owners retain credit.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_; refl)
import Data.Vec.Base as Vec
open import Relation.Binary.PropositionalEquality using (cong₂; sym; trans; subst)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)

import DASHI.Physics.YangMills.BalabanPeriodicTorus4Carrier as Torus
import DASHI.Physics.YangMills.YMClaySide4C3CoreExact as Side4
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicBondPathBianchiExact as Path
import DASHI.Physics.YangMills.BalabanP33PeriodicFourDimensionalHodgeIdentityExact as Hodge
import DASHI.Physics.Foundations.CMP119FlatSide4SpatialC3FieldCovarianceExact as C3
import DASHI.Physics.YangMills.YMClayNativeRationalSU2Side4C3CarrierWeldExact as Weld
import DASHI.Physics.YangMills.YMClayNativePositiveBondEnumerationVectorExact as Codec
import DASHI.Physics.YangMills.YMClayFiniteNativeBondReindexingSafeExact as Reindex

Bond : Set
Bond = Torus.PositiveBond Torus.four

forwardBond : Bond → Bond
forwardBond (Torus.pair site axis) =
  Torus.pair (Side4.spatialC3Site site) (Side4.spatialC3Axis axis)

backwardBond : Bond → Bond
backwardBond (Torus.pair site axis) =
  Torus.pair (Side4.inverseSpatialC3Site site) (Side4.inverseSpatialC3Axis axis)

axisForwardAfterBackward :
  ∀ axis → Side4.spatialC3Axis (Side4.inverseSpatialC3Axis axis) ≡ axis
axisForwardAfterBackward Torus.zeroᵢ = refl
axisForwardAfterBackward (Torus.sucᵢ Torus.zeroᵢ) = refl
axisForwardAfterBackward (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ)) = refl
axisForwardAfterBackward
  (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ))) = refl

forwardAfterBackward : ∀ bond → forwardBond (backwardBond bond) ≡ bond
forwardAfterBackward (Torus.pair site axis) =
  cong₂ Torus.pair
    (Side4.spatialC3SiteAfterInverse site)
    (axisForwardAfterBackward axis)

backwardAfterForward : ∀ bond → backwardBond (forwardBond bond) ≡ bond
backwardAfterForward (Torus.pair site axis) =
  cong₂ Torus.pair
    (Side4.inverseSpatialC3SiteAfter site)
    (Side4.inverseSpatialC3AxisAfter axis)

siteOrderThree :
  ∀ site →
    Side4.spatialC3Site (Side4.spatialC3Site (Side4.spatialC3Site site))
    ≡ site
siteOrderThree (Torus.pair (Torus.pair x0 x1) (Torus.pair x2 x3)) = refl

axisOrderThree :
  ∀ axis →
    Side4.spatialC3Axis (Side4.spatialC3Axis (Side4.spatialC3Axis axis))
    ≡ axis
axisOrderThree Torus.zeroᵢ = refl
axisOrderThree (Torus.sucᵢ Torus.zeroᵢ) = refl
axisOrderThree (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ)) = refl
axisOrderThree
  (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ))) = refl

bondOrderThree :
  ∀ bond → forwardBond (forwardBond (forwardBond bond)) ≡ bond
bondOrderThree (Torus.pair site axis) =
  cong₂ Torus.pair
    (siteOrderThree site)
    (axisOrderThree axis)

module _ {Value : Set} where

  Vector : Set
  Vector = Vec.Vec Value (Codec.originalPositiveBondCount Torus.four)

  forwardVector : Vector → Vector
  forwardVector = Reindex.reindexBonds Torus.four forwardBond

  backwardVector : Vector → Vector
  backwardVector = Reindex.reindexBonds Torus.four backwardBond

  -- ACTUAL old native bond C3 (not a newly selected reindexing).
  nativeForwardIsVectorAt :
    ∀ vector bond →
    Codec.decodeOriginalBonds Torus.four (forwardVector vector) bond
    ≡
    Side4.nativeForwardC3Bonds
      (Codec.decodeOriginalBonds Torus.four vector) bond
  nativeForwardIsVectorAt vector (Torus.pair site axis) =
    Reindex.reindexAt Torus.four forwardBond vector
      (Torus.pair site axis)

  nativeForwardEncodesExactly :
    ∀ vector →
    Codec.encodeOriginalBonds Torus.four
      (Side4.nativeForwardC3Bonds
        (Codec.decodeOriginalBonds Torus.four vector))
    ≡ forwardVector vector
  nativeForwardEncodesExactly vector =
    Codec.originalBondsEncodePointwise Torus.four
      (Side4.nativeForwardC3Bonds
        (Codec.decodeOriginalBonds Torus.four vector))
      (λ bond →
        Codec.decodeOriginalBonds Torus.four vector (forwardBond bond))
      (λ where (Torus.pair site axis) → refl)

  forwardBackwardVector :
    ∀ vector → forwardVector (backwardVector vector) ≡ vector
  forwardBackwardVector vector =
    Reindex.reindexInverseLeft Torus.four
      forwardBond backwardBond vector backwardAfterForward

  backwardForwardVector :
    ∀ vector → backwardVector (forwardVector vector) ≡ vector
  backwardForwardVector vector =
    Reindex.reindexInverseRight Torus.four
      forwardBond backwardBond vector forwardAfterBackward

  forwardVectorOrderThree :
    ∀ vector →
      forwardVector (forwardVector (forwardVector vector)) ≡ vector
  forwardVectorOrderThree vector =
    Reindex.reindexOrderThree Torus.four
      forwardBond vector bondOrderThree

------------------------------------------------------------------------
-- Bundle I: proof-bearing positive-half support on ORIGINAL labels.
-- Endpoint membership is not Set-valued test metadata. The selected
-- positive half is a predicate on the actual cyclic time coordinate;
-- a particular reflection must choose the corresponding predicate.
------------------------------------------------------------------------

siteTime : Hodge.Site4 → Torus.CyclicIndex Torus.four
siteTime (Torus.pair (Torus.pair t x) (Torus.pair y z)) = t

startTime : Bond → Torus.CyclicIndex Torus.four
startTime (Torus.pair site axis) = siteTime site

endTime : Bond → Torus.CyclicIndex Torus.four
endTime (Torus.pair site axis) = siteTime (Path.positiveStep {n = 3} site axis)

forwardPreservesStartTime : ∀ b → startTime (forwardBond b) ≡ startTime b
forwardPreservesStartTime
  (Torus.pair (Torus.pair (Torus.pair t x) (Torus.pair y z)) axis) = refl

forwardPreservesEndTime : ∀ b → endTime (forwardBond b) ≡ endTime b
forwardPreservesEndTime
  (Torus.pair (Torus.pair (Torus.pair t x) (Torus.pair y z)) Torus.zeroᵢ) = refl
forwardPreservesEndTime
  (Torus.pair (Torus.pair (Torus.pair t x) (Torus.pair y z)) (Torus.sucᵢ Torus.zeroᵢ)) = refl
forwardPreservesEndTime
  (Torus.pair (Torus.pair (Torus.pair t x) (Torus.pair y z)) (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ))) = refl
forwardPreservesEndTime
  (Torus.pair (Torus.pair (Torus.pair t x) (Torus.pair y z)) (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ)))) = refl

PositiveHalfBond : (Torus.CyclicIndex Torus.four → Set) → Bond → Set
PositiveHalfBond allowed b = allowed (startTime b) × allowed (endTime b)

forwardPositiveHalfBond :
  ∀ allowed b → PositiveHalfBond allowed b → PositiveHalfBond allowed (forwardBond b)
forwardPositiveHalfBond allowed b inside =
  subst allowed (sym (forwardPreservesStartTime b)) (proj₁ inside) ,
  subst allowed (sym (forwardPreservesEndTime b)) (proj₂ inside)

-- Strict positive half of the side-four SITE reflection t -> -t.
-- Only t=1 is interior; links that cross a boundary are excluded.
strictSitePositiveTime : Torus.CyclicIndex Torus.four → Set
strictSitePositiveTime t = t ≡ Torus.sucᵢ Torus.zeroᵢ

module _ {Value Scalar : Set} where

  DependsOnlyOnPositiveHalf :
    (Torus.CyclicIndex Torus.four → Set) → (Vector {Value = Value} → Scalar) → Set
  DependsOnlyOnPositiveHalf allowed F =
    ∀ left right →
    (∀ b → PositiveHalfBond allowed b →
      Codec.decodeOriginalBonds Torus.four left b ≡
      Codec.decodeOriginalBonds Torus.four right b) →
    F left ≡ F right

  forwardPreservesPositiveHalfDependence :
    ∀ allowed (F : Vector {Value = Value} → Scalar) →
    DependsOnlyOnPositiveHalf allowed F →
    DependsOnlyOnPositiveHalf allowed (λ links → F (forwardVector links))
  forwardPreservesPositiveHalfDependence allowed F local left right agree =
    local (forwardVector left) (forwardVector right)
      (λ b inside →
        trans (Reindex.reindexAt Torus.four forwardBond left b)
          (trans (agree (forwardBond b) (forwardPositiveHalfBond allowed b inside))
            (sym (Reindex.reindexAt Torus.four forwardBond right b))))

-- This is support transport for the literal original vector action.
-- Physical gauge invariance, complex function admission and RP still
-- use the actual original group/measure owners, not this predicate.
