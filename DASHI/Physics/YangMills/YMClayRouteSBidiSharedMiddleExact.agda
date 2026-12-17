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
open import Relation.Binary.PropositionalEquality using (subst)
open import DASHI.Physics.YangMills.CompactLieProofLevel

record RouteSBidiForward (Carrier : Set) : Set₁ where
  field
    carrier : Carrier
    -- Structural carrier attachment.  This is not a fourth analytic gate:
    -- the literal rational/real expectation weld is part of inhabiting the
    -- same Wilson presentation whose thermodynamic tail is required below.
    sameCarrierExpectationTripleWeld : Set
    uniformCMP116WilsonLocalization : Set
    sameFamilyTailConvergence : Set

record RouteSBidiBackward (Carrier : Set) : Set₁ where
  field
    carrier : Carrier
    sameFamilyTailConvergence : Set
    transferSpectrumIdentification : Set

record RouteSBidiSharedMiddle
    {Carrier : Set}
    (forward : RouteSBidiForward Carrier)
    (backward : RouteSBidiBackward Carrier) : Set₁ where
  field
    carrier : Carrier
    carrierAgreement :
      RouteSBidiForward.carrier forward
      ≡ RouteSBidiBackward.carrier backward
    sameCarrierExpectationTripleWeld : Set
    uniformCMP116WilsonLocalization : Set
    sameFamilyTail : Set
    tailAgreement :
      RouteSBidiForward.sameFamilyTailConvergence forward
      ≡ RouteSBidiBackward.sameFamilyTailConvergence backward
    transferSpectrumIdentification : Set

-- Reverse-solve the two endpoint requirements into one typed middle.  The
-- equality is intentionally explicit: a tail theorem on another carrier is
-- not silently accepted as a same-family limit theorem.
routeSBidiSharedMiddle :
  ∀ {Carrier : Set} →
  (forward : RouteSBidiForward Carrier) →
  (backward : RouteSBidiBackward Carrier) →
  RouteSBidiForward.carrier forward ≡ RouteSBidiBackward.carrier backward →
  RouteSBidiForward.sameFamilyTailConvergence forward
    ≡ RouteSBidiBackward.sameFamilyTailConvergence backward →
  RouteSBidiSharedMiddle forward backward
routeSBidiSharedMiddle forward backward carrierAgreement tailAgreement = record
  { RouteSBidiSharedMiddle.carrier =
      RouteSBidiForward.carrier forward
  ; RouteSBidiSharedMiddle.carrierAgreement = carrierAgreement
  ; RouteSBidiSharedMiddle.sameCarrierExpectationTripleWeld =
      RouteSBidiForward.sameCarrierExpectationTripleWeld forward
  ; RouteSBidiSharedMiddle.uniformCMP116WilsonLocalization =
      RouteSBidiForward.uniformCMP116WilsonLocalization forward
  ; RouteSBidiSharedMiddle.sameFamilyTail =
      RouteSBidiForward.sameFamilyTailConvergence forward
  ; RouteSBidiSharedMiddle.tailAgreement = tailAgreement
  ; RouteSBidiSharedMiddle.transferSpectrumIdentification =
      RouteSBidiBackward.transferSpectrumIdentification backward
  }

-- These projections are the two endpoint acceptors.  They deliberately return
-- the original propositions, rather than a Boolean status or a weaker proxy.
forwardEdgeAcceptsSharedMiddle :
  ∀ {Carrier : Set}
  (forward : RouteSBidiForward Carrier) →
  (backward : RouteSBidiBackward Carrier) →
  (middle : RouteSBidiSharedMiddle forward backward) →
  RouteSBidiForward.carrier forward
    ≡ RouteSBidiSharedMiddle.carrier middle ×
  RouteSBidiForward.sameCarrierExpectationTripleWeld forward ×
  RouteSBidiForward.uniformCMP116WilsonLocalization forward ×
  RouteSBidiForward.sameFamilyTailConvergence forward
forwardEdgeAcceptsSharedMiddle forward backward middle =
  refl ,
  RouteSBidiForward.sameCarrierExpectationTripleWeld forward ,
  RouteSBidiForward.uniformCMP116WilsonLocalization forward ,
  RouteSBidiSharedMiddle.sameFamilyTail middle

backwardEdgeAcceptsSharedMiddle :
  ∀ {Carrier : Set}
  (forward : RouteSBidiForward Carrier) →
  (backward : RouteSBidiBackward Carrier) →
  (middle : RouteSBidiSharedMiddle forward backward) →
  RouteSBidiBackward.carrier backward
    ≡ RouteSBidiSharedMiddle.carrier middle ×
  RouteSBidiBackward.sameFamilyTailConvergence backward ×
  RouteSBidiBackward.transferSpectrumIdentification backward
backwardEdgeAcceptsSharedMiddle forward backward middle =
  sym (RouteSBidiSharedMiddle.carrierAgreement middle) ,
  subst (λ tail → tail)
    (RouteSBidiSharedMiddle.tailAgreement middle)
    (RouteSBidiSharedMiddle.sameFamilyTail middle) ,
  RouteSBidiSharedMiddle.transferSpectrumIdentification middle

routeSBidiSharedMiddlePreservesCarrier :
  ∀ {Carrier : Set}
  (forward : RouteSBidiForward Carrier)
  (backward : RouteSBidiBackward Carrier) →
  RouteSBidiForward.carrier forward ≡ RouteSBidiBackward.carrier backward →
  RouteSBidiForward.sameFamilyTailConvergence forward
    ≡ RouteSBidiBackward.sameFamilyTailConvergence backward →
  RouteSBidiSharedMiddle.carrier
    (routeSBidiSharedMiddle forward backward carrierAgreement tailAgreement)
  ≡ RouteSBidiForward.carrier forward
routeSBidiSharedMiddlePreservesCarrier forward backward carrierAgreement tailAgreement = refl

routeSBidiSharedMiddleCompilerLevel : ProofLevel
routeSBidiSharedMiddleCompilerLevel = machineChecked

-- Fail-closed status: the normalized junction does not assert that any of the
-- three physical propositions has an inhabitant.  The carrier weld remains
-- explicit because endpoint equality must not be inferred from a shared type.
routeSBidiPhysicalPromotion : Bool
routeSBidiPhysicalPromotion = false

routeSBidiPhysicalPromotionIsFalse : routeSBidiPhysicalPromotion ≡ false
routeSBidiPhysicalPromotionIsFalse = refl
