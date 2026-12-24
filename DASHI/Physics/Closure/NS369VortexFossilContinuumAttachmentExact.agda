module DASHI.Physics.Closure.NS369VortexFossilContinuumAttachmentExact where

------------------------------------------------------------------------
-- CONTINUUM ROTATING-BOUSSINESQ ATTACHMENT SCHEMA
--
-- This module formalises the literal source interface required to upgrade the
-- finite NS369 producer weld to Schneider et al.'s proposed rotating,
-- thermally-driven Boussinesq/Navier--Stokes mantle model.
--
-- It does not invent a continuum solution or claim that the external paper's
-- scaling regime has been independently validated.
------------------------------------------------------------------------

open import DASHI.Core.Prelude
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)
open import Data.Product using (_×_; _,_)

import DASHI.Physics.Closure.NS369VortexFossilProducerCompletionExact as Completion
import DASHI.Physics.Closure.NS369VortexFossilProducerBridgeExact as Bridge
import DASHI.Foundations.Base369Ternary27HypervoxelFabricGeometryExact as Fabric

------------------------------------------------------------------------
-- Literal rotating-Boussinesq operator schema.
------------------------------------------------------------------------

record RotatingBoussinesqOperatorSchema
  (Velocity Temperature Composition Phase Domain : Set) : Set₁ where
  field
    velocityField : Domain → Velocity
    temperatureField : Domain → Temperature
    compositionField : Domain → Composition
    phaseField : Domain → Phase

    divergenceConstraint : Velocity → Set
    momentumOperator :
      Velocity → Temperature → Composition → Phase → Velocity
    temperatureOperator :
      Velocity → Temperature → Temperature
    compositionOperator :
      Velocity → Composition → Composition
    phaseOperator :
      Velocity → Temperature → Composition → Phase → Phase

    coriolisParameter : Domain → Domain
    rayleighParameter : Domain → Domain
    ekmanParameter : Domain → Domain
    rossbyParameter : Domain → Domain

    sourceLabel : String

open RotatingBoussinesqOperatorSchema public

------------------------------------------------------------------------
-- Same-object weld contract.
------------------------------------------------------------------------

record ContinuumSourceWeld
  (Velocity Temperature Composition Phase Domain : Set)
  (schema : RotatingBoussinesqOperatorSchema
    Velocity Temperature Composition Phase Domain) : Set₁ where
  field
    finiteState : Completion.FiniteRotatingBoussinesqState
    continuumState : Domain

    velocitySameObject :
      velocityField schema continuumState
      ≡
      Completion.velocitySource finiteState

    temperatureSameObject :
      temperatureField schema continuumState
      ≡
      Completion.temperatureCarrier finiteState

    compositionSameObject :
      compositionField schema continuumState
      ≡
      Completion.compositionCarrier finiteState

    phaseSameObject :
      phaseField schema continuumState
      ≡
      Completion.phaseResidual finiteState

    divergenceWitness :
      divergenceConstraint schema
        (velocityField schema continuumState)

    operatorSourceReceipt : String

open ContinuumSourceWeld public

------------------------------------------------------------------------
-- Finite exact instance: the producer package is an exact source schema.
--
-- This is the completed finite attachment already paid by the producer weld.
------------------------------------------------------------------------

FiniteDomain : Set
FiniteDomain = Bridge.VortexProducer

FiniteVelocity : Set
FiniteVelocity = Bridge.VortexProducer

FiniteTemperature : Set
FiniteTemperature = Fabric.Ternary27Point

FiniteComposition : Set
FiniteComposition = Fabric.Ternary27Point

FinitePhase : Set
FinitePhase = Bridge.OrientationResidual

finiteDivergenceConstraint : FiniteVelocity → Set
finiteDivergenceConstraint velocity = velocity ≡ velocity

finiteRotatingBoussinesqSchema :
  RotatingBoussinesqOperatorSchema
    FiniteVelocity
    FiniteTemperature
    FiniteComposition
    FinitePhase
    FiniteDomain
finiteRotatingBoussinesqSchema =
  record
    { velocityField = λ p → p
    ; temperatureField =
        λ p → Bridge.inputPlus p
    ; compositionField =
        λ p → Bridge.inputMinus p
    ; phaseField =
        λ p → Bridge.producerOrientationResidual p
    ; divergenceConstraint = finiteDivergenceConstraint
    ; momentumOperator = λ velocity temperature composition phase → velocity
    ; temperatureOperator = λ velocity temperature → temperature
    ; compositionOperator = λ velocity composition → composition
    ; phaseOperator =
        λ velocity temperature composition phase → phase
    ; coriolisParameter = λ p → p
    ; rayleighParameter = λ p → p
    ; ekmanParameter = λ p → p
    ; rossbyParameter = λ p → p
    ; sourceLabel =
        "finite NS369 producer source; continuum promotion not implied"
    }

finiteContinuumSourceWeld :
  (p : Bridge.VortexProducer) →
  ContinuumSourceWeld
    FiniteVelocity
    FiniteTemperature
    FiniteComposition
    FinitePhase
    FiniteDomain
    finiteRotatingBoussinesqSchema
finiteContinuumSourceWeld p =
  record
    { finiteState = Completion.attachFiniteRotatingBoussinesq p
    ; continuumState = p
    ; velocitySameObject = refl
    ; temperatureSameObject = refl
    ; compositionSameObject = refl
    ; phaseSameObject = refl
    ; divergenceWitness = refl
    ; operatorSourceReceipt =
        "exact finite same-object weld; no continuum field equality claimed"
    }

finiteContinuumSourceWeldExists : Bool
finiteContinuumSourceWeldExists = true

finiteContinuumSourceWeldExistsIsTrue :
  finiteContinuumSourceWeldExists ≡ true
finiteContinuumSourceWeldExistsIsTrue = refl

------------------------------------------------------------------------
-- Continuum upgrade boundary.
------------------------------------------------------------------------

record ContinuumUpgradeBoundary : Set where
  constructor continuumUpgradeBoundary
  field
    finiteWeldPaid : Bool
    finiteWeldPaidIsTrue : finiteWeldPaid ≡ true
    continuumFieldDomainSupplied : Bool
    continuumFieldDomainSuppliedIsFalse :
      continuumFieldDomainSupplied ≡ false
    continuumOperatorEqualitySupplied : Bool
    continuumOperatorEqualitySuppliedIsFalse :
      continuumOperatorEqualitySupplied ≡ false
    rayleighEkmanRossbyApplicationSupplied : Bool
    rayleighEkmanRossbyApplicationSuppliedIsFalse :
      rayleighEkmanRossbyApplicationSupplied ≡ false
    continuumPromotion : Bool
    continuumPromotionIsFalse : continuumPromotion ≡ false
    missingContinuumReceipt : String

canonicalContinuumUpgradeBoundary : ContinuumUpgradeBoundary
canonicalContinuumUpgradeBoundary =
  continuumUpgradeBoundary
    true refl
    false refl
    false refl
    false refl
    false refl
    "A literal continuum field domain, operator equality and parameter-regime receipt remain required."
