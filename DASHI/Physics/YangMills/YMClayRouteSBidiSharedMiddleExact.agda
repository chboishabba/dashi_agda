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
open import Relation.Binary.PropositionalEquality using (subst; sym)
open import DASHI.Physics.YangMills.CompactLieProofLevel

-- Carrier is Set₂ because the existing proof-bearing H5/same-H packages are
-- Set₂-valued objects.  Keeping this at Set₁ would make the advertised
-- terminal carrier impossible to pass to the BIDI middle.
record RouteSBidiForward (Carrier : Set₂) : Set₃ where
  field
    carrier : Carrier
    -- Structural carrier attachment.  This is not a fourth analytic gate:
    -- the literal rational/real expectation weld is part of inhabiting the
    -- same Wilson presentation whose thermodynamic tail is required below.
    sameCarrierExpectationTripleWeld : Set₁
    sameCarrierExpectationTripleWeldWitness :
      sameCarrierExpectationTripleWeld
    uniformCMP116WilsonLocalization : Set₁
    uniformCMP116WilsonLocalizationWitness :
      uniformCMP116WilsonLocalization
    sameFamilyTailConvergence : Set₁
    sameFamilyTailConvergenceWitness :
      sameFamilyTailConvergence

record RouteSBidiBackward (Carrier : Set₂) : Set₃ where
  field
    carrier : Carrier
    sameFamilyTailConvergence : Set₁
    sameFamilyTailConvergenceWitness :
      sameFamilyTailConvergence
    transferSpectrumIdentification : Set₁
    transferSpectrumIdentificationWitness :
      transferSpectrumIdentification

record RouteSBidiSharedMiddle
    {Carrier : Set₂}
    (forward : RouteSBidiForward Carrier)
    (backward : RouteSBidiBackward Carrier) : Set₃ where
  field
    carrier : Carrier
    carrierAgreement :
      RouteSBidiForward.carrier forward
      ≡ RouteSBidiBackward.carrier backward
    sameCarrierExpectationTripleWeld : Set₁
    sameCarrierExpectationTripleWeldWitness :
      sameCarrierExpectationTripleWeld
    uniformCMP116WilsonLocalization : Set₁
    uniformCMP116WilsonLocalizationWitness :
      uniformCMP116WilsonLocalization
    sameFamilyTail : Set₁
    sameFamilyTailWitness : sameFamilyTail
    tailAgreement :
      RouteSBidiForward.sameFamilyTailConvergence forward
      ≡ RouteSBidiBackward.sameFamilyTailConvergence backward
    tailWitnessAgreement :
      subst (λ tail → tail)
        tailAgreement
        (RouteSBidiForward.sameFamilyTailConvergenceWitness forward)
      ≡ RouteSBidiBackward.sameFamilyTailConvergenceWitness backward
    transferSpectrumIdentification : Set₁
    transferSpectrumIdentificationWitness :
      transferSpectrumIdentification

record RouteSBidiForwardAcceptance
    {Carrier : Set₂}
    (forward : RouteSBidiForward Carrier)
    (backward : RouteSBidiBackward Carrier)
    (middle : RouteSBidiSharedMiddle forward backward) : Set₃ where
  field
    carrierMatches :
      RouteSBidiForward.carrier forward
      ≡ RouteSBidiSharedMiddle.carrier middle
    expectationTripleWitness :
      RouteSBidiForward.sameCarrierExpectationTripleWeld forward
    localizationWitness :
      RouteSBidiForward.uniformCMP116WilsonLocalization forward
    tailWitness :
      RouteSBidiForward.sameFamilyTailConvergence forward

record RouteSBidiBackwardAcceptance
    {Carrier : Set₂}
    (forward : RouteSBidiForward Carrier)
    (backward : RouteSBidiBackward Carrier)
    (middle : RouteSBidiSharedMiddle forward backward) : Set₃ where
  field
    carrierMatches :
      RouteSBidiBackward.carrier backward
      ≡ RouteSBidiSharedMiddle.carrier middle
    tailWitness :
      RouteSBidiBackward.sameFamilyTailConvergence backward
    transferSpectrumWitness :
      RouteSBidiBackward.transferSpectrumIdentification backward

------------------------------------------------------------------------
-- SAME-H PHYSICAL WELD
------------------------------------------------------------------------

-- The generic endpoint records are useful for auditing independently
-- supplied routes.  The terminal construction must be stronger: one
-- physical Wilson/OS object owns every analytic witness.  In particular,
-- propositionally equal tails from two independently selected objects are
-- not accepted as a substitute for same-object identity.
--
-- This is a DASHI normalization of the same-H requirement.  It is not an
-- analytic theorem and deliberately has no inhabitant in this module.
record RouteSSameHPhysicalWeld (Carrier : Set₂) : Set₃ where
  field
    carrier : Carrier
    sameCarrierExpectationTripleWeld : Set₁
    sameCarrierExpectationTripleWeldWitness :
      sameCarrierExpectationTripleWeld
    uniformCMP116WilsonLocalization : Set₁
    uniformCMP116WilsonLocalizationWitness :
      uniformCMP116WilsonLocalization
    sameFamilyTailConvergence : Set₁
    sameFamilyTailConvergenceWitness :
      sameFamilyTailConvergence
    transferSpectrumIdentification : Set₁
    transferSpectrumIdentificationWitness :
      transferSpectrumIdentification

open RouteSSameHPhysicalWeld public

routeSSameHForward :
  ∀ {Carrier : Set₂} →
  RouteSSameHPhysicalWeld Carrier →
  RouteSBidiForward Carrier
routeSSameHForward weld = record
  { RouteSBidiForward.carrier = carrier weld
  ; RouteSBidiForward.sameCarrierExpectationTripleWeld =
      sameCarrierExpectationTripleWeld weld
  ; RouteSBidiForward.sameCarrierExpectationTripleWeldWitness =
      sameCarrierExpectationTripleWeldWitness weld
  ; RouteSBidiForward.uniformCMP116WilsonLocalization =
      uniformCMP116WilsonLocalization weld
  ; RouteSBidiForward.uniformCMP116WilsonLocalizationWitness =
      uniformCMP116WilsonLocalizationWitness weld
  ; RouteSBidiForward.sameFamilyTailConvergence =
      sameFamilyTailConvergence weld
  ; RouteSBidiForward.sameFamilyTailConvergenceWitness =
      sameFamilyTailConvergenceWitness weld
  }

routeSSameHBackward :
  ∀ {Carrier : Set₂} →
  RouteSSameHPhysicalWeld Carrier →
  RouteSBidiBackward Carrier
routeSSameHBackward weld = record
  { RouteSBidiBackward.carrier = carrier weld
  ; RouteSBidiBackward.sameFamilyTailConvergence =
      sameFamilyTailConvergence weld
  ; RouteSBidiBackward.sameFamilyTailConvergenceWitness =
      sameFamilyTailConvergenceWitness weld
  ; RouteSBidiBackward.transferSpectrumIdentification =
      transferSpectrumIdentification weld
  ; RouteSBidiBackward.transferSpectrumIdentificationWitness =
      transferSpectrumIdentificationWitness weld
  }

-- The forward edge, intermediate object, and backward edge are projections
-- of one record.  The generic constructor therefore receives only refl,
-- retaining the original physical witness rather than a replacement proof.
routeSSameHSharedMiddle :
  ∀ {Carrier : Set₂} (weld : RouteSSameHPhysicalWeld Carrier) →
  RouteSBidiSharedMiddle
    (routeSSameHForward weld)
    (routeSSameHBackward weld)
routeSSameHSharedMiddle weld =
  routeSBidiSharedMiddle
    (routeSSameHForward weld)
    (routeSSameHBackward weld)
    refl
    refl
    refl

routeSSameHSharedMiddlePreservesWitnesses :
  ∀ {Carrier : Set₂} (weld : RouteSSameHPhysicalWeld Carrier) →
  subst (λ tail → tail)
    (RouteSBidiSharedMiddle.tailAgreement
      (routeSSameHSharedMiddle weld))
    (RouteSBidiSharedMiddle.sameFamilyTailWitness
      (routeSSameHSharedMiddle weld))
    ≡ sameFamilyTailConvergenceWitness weld
routeSSameHSharedMiddlePreservesWitnesses weld = refl

routeSSameHPhysicalWeldCompilerLevel : ProofLevel
routeSSameHPhysicalWeldCompilerLevel = machineChecked

-- Interface completion is not physical promotion.  This remains false until
-- a genuine same-H object supplies all four fields above.
routeSSameHPhysicalPromotion : Bool
routeSSameHPhysicalPromotion = false

routeSSameHPhysicalPromotionIsFalse :
  routeSSameHPhysicalPromotion ≡ false
routeSSameHPhysicalPromotionIsFalse = refl

-- Reverse-solve the two endpoint requirements into one typed middle.  The
-- equality is intentionally explicit: a tail theorem on another carrier is
-- not silently accepted as a same-family limit theorem.
routeSBidiSharedMiddle :
  ∀ {Carrier : Set₂} →
  (forward : RouteSBidiForward Carrier) →
  (backward : RouteSBidiBackward Carrier) →
  RouteSBidiForward.carrier forward ≡ RouteSBidiBackward.carrier backward →
  (tailAgreement :
    RouteSBidiForward.sameFamilyTailConvergence forward
      ≡ RouteSBidiBackward.sameFamilyTailConvergence backward) →
  subst (λ tail → tail)
    tailAgreement
    (RouteSBidiForward.sameFamilyTailConvergenceWitness forward)
    ≡ RouteSBidiBackward.sameFamilyTailConvergenceWitness backward →
  RouteSBidiSharedMiddle forward backward
routeSBidiSharedMiddle forward backward carrierAgreement tailAgreement
    tailWitnessAgreement = record
  { RouteSBidiSharedMiddle.carrier =
      RouteSBidiForward.carrier forward
  ; RouteSBidiSharedMiddle.carrierAgreement = carrierAgreement
  ; RouteSBidiSharedMiddle.sameCarrierExpectationTripleWeld =
      RouteSBidiForward.sameCarrierExpectationTripleWeld forward
  ; RouteSBidiSharedMiddle.sameCarrierExpectationTripleWeldWitness =
      RouteSBidiForward.sameCarrierExpectationTripleWeldWitness forward
  ; RouteSBidiSharedMiddle.uniformCMP116WilsonLocalization =
      RouteSBidiForward.uniformCMP116WilsonLocalization forward
  ; RouteSBidiSharedMiddle.uniformCMP116WilsonLocalizationWitness =
      RouteSBidiForward.uniformCMP116WilsonLocalizationWitness forward
  ; RouteSBidiSharedMiddle.sameFamilyTail =
      RouteSBidiForward.sameFamilyTailConvergence forward
  ; RouteSBidiSharedMiddle.sameFamilyTailWitness =
      RouteSBidiForward.sameFamilyTailConvergenceWitness forward
  ; RouteSBidiSharedMiddle.tailAgreement = tailAgreement
  ; RouteSBidiSharedMiddle.tailWitnessAgreement = tailWitnessAgreement
  ; RouteSBidiSharedMiddle.transferSpectrumIdentification =
      RouteSBidiBackward.transferSpectrumIdentification backward
  ; RouteSBidiSharedMiddle.transferSpectrumIdentificationWitness =
      RouteSBidiBackward.transferSpectrumIdentificationWitness backward
  }

-- These projections are the two endpoint acceptors.  They carry the original
-- proof witnesses, rather than merely returning proposition types, a Boolean
-- status, or a weaker proxy.
forwardEdgeAcceptsSharedMiddle :
  ∀ {Carrier : Set₂}
  (forward : RouteSBidiForward Carrier) →
  (backward : RouteSBidiBackward Carrier) →
  (middle : RouteSBidiSharedMiddle forward backward) →
  RouteSBidiForwardAcceptance forward backward middle
forwardEdgeAcceptsSharedMiddle forward backward middle = record
  { RouteSBidiForwardAcceptance.carrierMatches = refl
  ; RouteSBidiForwardAcceptance.expectationTripleWitness =
      RouteSBidiSharedMiddle.sameCarrierExpectationTripleWeldWitness middle
  ; RouteSBidiForwardAcceptance.localizationWitness =
      RouteSBidiSharedMiddle.uniformCMP116WilsonLocalizationWitness middle
  ; RouteSBidiForwardAcceptance.tailWitness =
      RouteSBidiSharedMiddle.sameFamilyTailWitness middle
  }

backwardEdgeAcceptsSharedMiddle :
  ∀ {Carrier : Set₂}
  (forward : RouteSBidiForward Carrier) →
  (backward : RouteSBidiBackward Carrier) →
  (middle : RouteSBidiSharedMiddle forward backward) →
  RouteSBidiBackwardAcceptance forward backward middle
backwardEdgeAcceptsSharedMiddle forward backward middle = record
  { RouteSBidiBackwardAcceptance.carrierMatches =
      sym (RouteSBidiSharedMiddle.carrierAgreement middle)
  ; RouteSBidiBackwardAcceptance.tailWitness =
      RouteSBidiBackward.sameFamilyTailConvergenceWitness backward
  ; RouteSBidiBackwardAcceptance.transferSpectrumWitness =
      RouteSBidiSharedMiddle.transferSpectrumIdentificationWitness middle
  }

-- The endpoint projection exposes the same-witness equation itself.  This is
-- useful to terminal consumers that need to rewrite a forward tail proof into
-- the backward tail type without losing proof-object identity.
routeSBidiTailWitnessAgreement :
  ∀ {Carrier : Set₂}
  (forward : RouteSBidiForward Carrier) →
  (backward : RouteSBidiBackward Carrier) →
  (middle : RouteSBidiSharedMiddle forward backward) →
  subst (λ tail → tail)
    (RouteSBidiSharedMiddle.tailAgreement middle)
    (RouteSBidiSharedMiddle.sameFamilyTailWitness middle)
    ≡ RouteSBidiBackward.sameFamilyTailConvergenceWitness backward
routeSBidiTailWitnessAgreement forward backward middle =
  RouteSBidiSharedMiddle.tailWitnessAgreement middle

routeSBidiSharedMiddlePreservesCarrier :
  ∀ {Carrier : Set₂}
  (forward : RouteSBidiForward Carrier)
  (backward : RouteSBidiBackward Carrier) →
  RouteSBidiForward.carrier forward ≡ RouteSBidiBackward.carrier backward →
  (tailAgreement :
    RouteSBidiForward.sameFamilyTailConvergence forward
      ≡ RouteSBidiBackward.sameFamilyTailConvergence backward) →
  subst (λ tail → tail)
    tailAgreement
    (RouteSBidiForward.sameFamilyTailConvergenceWitness forward)
    ≡ RouteSBidiBackward.sameFamilyTailConvergenceWitness backward →
  RouteSBidiSharedMiddle.carrier
    (routeSBidiSharedMiddle forward backward carrierAgreement tailAgreement
      tailWitnessAgreement)
  ≡ RouteSBidiForward.carrier forward
routeSBidiSharedMiddlePreservesCarrier forward backward carrierAgreement
    tailAgreement tailWitnessAgreement = refl

routeSBidiSharedMiddleCompilerLevel : ProofLevel
routeSBidiSharedMiddleCompilerLevel = machineChecked

-- Fail-closed status: the normalized junction does not assert that any of the
-- three physical propositions has an inhabitant.  The carrier weld remains
-- explicit because endpoint equality must not be inferred from a shared type.
routeSBidiPhysicalPromotion : Bool
routeSBidiPhysicalPromotion = false

routeSBidiPhysicalPromotionIsFalse : routeSBidiPhysicalPromotion ≡ false
routeSBidiPhysicalPromotionIsFalse = refl
