{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.YMClayRouteSBidiSharedMiddleExact where

------------------------------------------------------------------------
-- ROUTE-S BIDI SHARED MIDDLE
--
-- This is a normalized interface theorem, not a physical estimate.  The
-- forward Wilson producer and the backward OS consumer must meet on one
-- carrier.  The constructor below intersects their requirements without
-- weakening either edge and without manufacturing any analytic witness.
--
-- The physical meanings are owned by:
--   * CMP116: BalabanCMP116DifferentiatedLocalizationSourceExact
--   * Wilson/R278: YMClayOriginalWilsonAllTimesOS1R556R281BIDIExact
--   * OS/H3: YangMillsClayCMP119CoreSemigroupH3Exact
--
-- Source calibration: T. Balaban, "Renormalization Group Approach to
-- Lattice Gauge Field Theories. II. Cluster Expansions", CMP 116 (1988),
-- DOI 10.1007/BF01239022.  The record below is DASHI's normalized
-- same-object extension; it is not attributed to that source.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Product using (_×_; _,_)
open import DASHI.Physics.YangMills.CompactLieProofLevel

record RouteSBidiForward (Carrier : Set) : Set₁ where
  field
    carrier : Carrier
    sameCarrierExpectationTripleWeld : Set
    uniformCMP116WilsonLocalization : Set
    sameFamilyTailConvergence : Set

record RouteSBidiBackward (Carrier : Set) : Set₁ where
  field
    carrier : Carrier
    sameFamilyTailConvergence : Set
    transferSpectrumIdentification : Set

record RouteSBidiSharedMiddle (Carrier : Set) : Set₁ where
  field
    carrier : Carrier
    sameCarrierExpectationTripleWeld : Set
    uniformCMP116WilsonLocalization : Set
    forwardTail : Set
    backwardTail : Set
    transferSpectrumIdentification : Set

-- Reverse-solve the two endpoint requirements into one typed middle.  The
-- equality is intentionally explicit: a tail theorem on another carrier is
-- not silently accepted as a same-family limit theorem.
routeSBidiSharedMiddle :
  ∀ {Carrier : Set} →
  (forward : RouteSBidiForward Carrier) →
  (backward : RouteSBidiBackward Carrier) →
  RouteSBidiSharedMiddle Carrier
routeSBidiSharedMiddle forward backward = record
  { RouteSBidiSharedMiddle.carrier =
      RouteSBidiForward.carrier forward
  ; RouteSBidiSharedMiddle.sameCarrierExpectationTripleWeld =
      RouteSBidiForward.sameCarrierExpectationTripleWeld forward
  ; RouteSBidiSharedMiddle.uniformCMP116WilsonLocalization =
      RouteSBidiForward.uniformCMP116WilsonLocalization forward
  ; RouteSBidiSharedMiddle.forwardTail =
      RouteSBidiForward.sameFamilyTailConvergence forward
  ; RouteSBidiSharedMiddle.backwardTail =
      RouteSBidiBackward.sameFamilyTailConvergence backward
  ; RouteSBidiSharedMiddle.transferSpectrumIdentification =
      RouteSBidiBackward.transferSpectrumIdentification backward
  }

-- These projections are the two endpoint acceptors.  They deliberately return
-- the original propositions, rather than a Boolean status or a weaker proxy.
forwardEdgeAcceptsSharedMiddle :
  ∀ {Carrier : Set}
  (forward : RouteSBidiForward Carrier) →
  RouteSBidiSharedMiddle Carrier →
  RouteSBidiForward.sameCarrierExpectationTripleWeld forward ×
  RouteSBidiForward.uniformCMP116WilsonLocalization forward ×
  RouteSBidiForward.sameFamilyTailConvergence forward
forwardEdgeAcceptsSharedMiddle forward middle =
  RouteSBidiForward.sameCarrierExpectationTripleWeld forward ,
  RouteSBidiForward.uniformCMP116WilsonLocalization forward ,
  RouteSBidiSharedMiddle.forwardTail middle

backwardEdgeAcceptsSharedMiddle :
  ∀ {Carrier : Set}
  (backward : RouteSBidiBackward Carrier) →
  RouteSBidiSharedMiddle Carrier →
  RouteSBidiBackward.sameFamilyTailConvergence backward ×
  RouteSBidiBackward.transferSpectrumIdentification backward
backwardEdgeAcceptsSharedMiddle backward middle =
  RouteSBidiBackward.sameFamilyTailConvergence backward ,
  RouteSBidiSharedMiddle.transferSpectrumIdentification middle

routeSBidiSharedMiddlePreservesCarrier :
  ∀ {Carrier : Set}
  (forward : RouteSBidiForward Carrier)
  (backward : RouteSBidiBackward Carrier) →
  RouteSBidiSharedMiddle.carrier
    (routeSBidiSharedMiddle forward backward)
  ≡ RouteSBidiForward.carrier forward
routeSBidiSharedMiddlePreservesCarrier forward backward = refl

routeSBidiSharedMiddleCompilerLevel : ProofLevel
routeSBidiSharedMiddleCompilerLevel = machineChecked

-- Fail-closed status: the normalized junction does not assert that any of the
-- three physical propositions has an inhabitant.
routeSBidiPhysicalPromotion : Bool
routeSBidiPhysicalPromotion = false

routeSBidiPhysicalPromotionIsFalse : routeSBidiPhysicalPromotion ≡ false
routeSBidiPhysicalPromotionIsFalse = refl
