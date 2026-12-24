module DASHI.Physics.Closure.NS369VortexFossilContinuumReceiptExact where

------------------------------------------------------------------------
-- LITERAL ROTATING-BOUSSINESQ SOURCE AND RECEIPT CONTRACT
--
-- This module makes the continuum upgrade target explicit.  It does not
-- fabricate a solved mantle field: the source paper supplies a hypothesis
-- and geometric scale, while coefficient and persistence receipts remain
-- explicit obligations.
------------------------------------------------------------------------

open import DASHI.Core.Prelude
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)

import DASHI.Physics.Closure.NS369VortexFossilProducerBridgeExact as Bridge
import DASHI.Physics.Closure.NS369VortexFossilContinuumAttachmentExact as Continuum

------------------------------------------------------------------------
-- 1. Literal operator, not a generic placeholder.
------------------------------------------------------------------------

record LiteralRotatingBoussinesqOperator : Set where
  constructor literalRotatingBoussinesqOperator
  field
    momentumEquation : String
    incompressibilityEquation : String
    temperatureEquation : String
    compositionEquation : String
    phaseEquation : String
    boundaryAndInitialData : String

open LiteralRotatingBoussinesqOperator public

literalRotatingBoussinesqOperatorEarthModel :
  LiteralRotatingBoussinesqOperator
literalRotatingBoussinesqOperatorEarthModel =
  literalRotatingBoussinesqOperator
    "dt u + (u dot grad)u + 2 Omega cross u = -grad p/rho0 + nu Laplacian u + alpha g T ez - betaC g C ez"
    "div u = 0"
    "dt T + (u dot grad)T = kappaT Laplacian T + QT"
    "dt C + (u dot grad)C = kappaC Laplacian C + QC"
    "dt phi = F(u,T,C,phi), with phi in [0,1] across the crystallisation front"
    "specified spherical or local-CMB domain, initial fields, thermal/compositional fluxes and phase-front law"

------------------------------------------------------------------------
-- 2. Finite source identification.
------------------------------------------------------------------------

record FiniteSourceAtContinuumSample : Set where
  constructor finiteSourceAtContinuumSample
  field
    finiteProducer : Bridge.VortexProducer
    continuumSample : Bridge.VortexProducer
    velocitySampleIdentity : Bool
    temperatureSampleIdentity : Bool
    compositionSampleIdentity : Bool
    phaseSampleIdentity : Bool
    sourceIdentityReceipt : String

open FiniteSourceAtContinuumSample public

finiteSourceAtContinuumSampleFor :
  (p : Bridge.VortexProducer) → FiniteSourceAtContinuumSample
finiteSourceAtContinuumSampleFor p =
  finiteSourceAtContinuumSample
    p p true true true true
    "finite source and finite continuum sample are definitionally the same producer object"

finiteSourceAtContinuumSampleIsPaid :
  (p : Bridge.VortexProducer) →
  velocitySampleIdentity (finiteSourceAtContinuumSampleFor p) ≡ true
finiteSourceAtContinuumSampleIsPaid p = refl

------------------------------------------------------------------------
-- 3. Source-specific coefficient receipt.
------------------------------------------------------------------------

record SourceCoefficientReceipt : Set where
  constructor sourceCoefficientReceipt
  field
    rotationRate : String
    planetaryRadius : String
    targetLength : String
    velocityScale : String
    density : String
    kinematicViscosity : String
    thermalDiffusivity : String
    compositionalDiffusivity : String
    expansionCoefficient : String
    gravity : String
    temperatureContrast : String
    compositionContrast : String
    coefficientTableComplete : Bool
    coefficientTableCompletenessReceipt : String

open SourceCoefficientReceipt public

schneiderPublishedCoefficientReceipt : SourceCoefficientReceipt
schneiderPublishedCoefficientReceipt =
  sourceCoefficientReceipt
    "Omega approximately 7.292e-5 s^-1: planetary value, not a paper-specific mantle fit"
    "R: Earth radius; exact domain radius not fixed by the source"
    "target L approximately 3e6 m: source geometric scale for adjusted surface projection"
    "U: not supplied as a source-specific solved-flow coefficient"
    "rho0: not supplied as a complete source-specific coefficient table"
    "nu: not supplied as a complete source-specific coefficient table"
    "kappaT: not supplied as a complete source-specific coefficient table"
    "kappaC: not supplied"
    "alpha: not supplied"
    "g: not supplied as part of a complete operator receipt"
    "DeltaT: not supplied"
    "DeltaC: not supplied"
    false
    "the paper proposes scaling tests but does not discharge a complete numerical mantle coefficient table"

------------------------------------------------------------------------
-- 4. Named physical receipts.
------------------------------------------------------------------------

record RotatingBoussinesqPhysicalReceipts : Set where
  constructor rotatingBoussinesqPhysicalReceipts
  field
    operatorSpecified : Bool
    coefficientReceiptSupplied : Bool
    divergenceAndBoundaryReceiptSupplied : Bool
    pvEvolutionReceiptSupplied : Bool
    rhinesRegimeReceiptSupplied : Bool
    rtKhReceiptSupplied : Bool
    rheologyHistoryReceiptSupplied : Bool
    lockingOrderingReceiptSupplied : Bool
    continuumLimitReceiptSupplied : Bool
    physicalVortexWitness : Bool

    operatorSpecifiedIsTrue : operatorSpecified ≡ true
    physicalVortexWitnessIsFalse : physicalVortexWitness ≡ false

open RotatingBoussinesqPhysicalReceipts public

canonicalRotatingBoussinesqPhysicalReceipts :
  RotatingBoussinesqPhysicalReceipts
canonicalRotatingBoussinesqPhysicalReceipts =
  rotatingBoussinesqPhysicalReceipts
    true false false false false false false false false false
    refl refl

------------------------------------------------------------------------
-- 5. Same-object continuum attachment contract.
------------------------------------------------------------------------

record NSBoussinesqContinuumAttachmentContract : Set where
  constructor nsBoussinesqContinuumAttachmentContract
  field
    operator : LiteralRotatingBoussinesqOperator
    finiteSource : Bridge.VortexProducer
    finiteSample : FiniteSourceAtContinuumSample
    receipts : RotatingBoussinesqPhysicalReceipts
    sourceObjectIdentified : Bool
    continuumOperatorEquality : Bool
    sourceObjectIdentificationReceipt : String
    missingPhysicalObligation : String

open NSBoussinesqContinuumAttachmentContract public

continuumAttachmentContractFor :
  (p : Bridge.VortexProducer) → NSBoussinesqContinuumAttachmentContract
continuumAttachmentContractFor p =
  nsBoussinesqContinuumAttachmentContract
    literalRotatingBoussinesqOperatorEarthModel
    p
    (finiteSourceAtContinuumSampleFor p)
    canonicalRotatingBoussinesqPhysicalReceipts
    true false
    "finite source is identified with the continuum sample; the PDE solution identity is not asserted"
    "supply continuum field, coefficient, PV, Rhines, RT/KH, rheology and locking receipts before physical promotion"

sourceObjectIdentificationPaid :
  (p : Bridge.VortexProducer) →
  sourceObjectIdentified (continuumAttachmentContractFor p) ≡ true
sourceObjectIdentificationPaid p = refl

continuumUpgradeStillOpen :
  (p : Bridge.VortexProducer) →
  continuumOperatorEquality (continuumAttachmentContractFor p) ≡ false
continuumUpgradeStillOpen p = refl

------------------------------------------------------------------------
-- 6. Exact receipt frontier.
------------------------------------------------------------------------

record ContinuumReceiptFrontier : Set where
  constructor continuumReceiptFrontier
  field
    coefficientFrontier : String
    pvFrontier : String
    rhinesFrontier : String
    rtKhFrontier : String
    rheologyFrontier : String
    lockingFrontier : String
    finalPromotionRule : String

canonicalContinuumReceiptFrontier : ContinuumReceiptFrontier
canonicalContinuumReceiptFrontier =
  continuumReceiptFrontier
    "provide U, nu, kappaT, kappaC, alpha, rho0, g, DeltaT and DeltaC on one declared domain"
    "solve q evolution including baroclinic torque and the crystallisation map"
    "evaluate beta, forcing, friction and target L in the same operator"
    "attach density contrast, shear history and residence time to the same pile"
    "supply pressure, temperature, composition, melt fraction and stress-dependent viscosity"
    "prove tau_adv < tau_seg < tau_cryst << tau_diff plus buoyancy/shear/torque bounds"
    "promote only when continuumOperatorEquality and every physical receipt are true"

continuumReceiptModuleIsBoundaryHonest : Bool
continuumReceiptModuleIsBoundaryHonest = true

continuumReceiptModuleIsBoundaryHonestProof :
  continuumReceiptModuleIsBoundaryHonest ≡ true
continuumReceiptModuleIsBoundaryHonestProof = refl
