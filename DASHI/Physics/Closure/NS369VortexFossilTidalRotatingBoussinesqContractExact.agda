module DASHI.Physics.Closure.NS369VortexFossilTidalRotatingBoussinesqContractExact where

------------------------------------------------------------------------
-- TIDAL ROTATING-BOUSSINESQ CONTINUUM CONTRACT
--
-- This module isolates the one remaining physical route: a finite-amplitude
-- tidal/elliptical response in a rotating BMO/core geometry.  It records the
-- exact obligations without treating the linear, partially non-rotating
-- literature model as a completed mantle solution.
------------------------------------------------------------------------

open import DASHI.Core.Prelude
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)

import DASHI.Physics.Closure.NS369VortexFossilRadiiPolyCertificateExact as Radii

import DASHI.Physics.Closure.NS369VortexFossilProjection369Exact as Pi369

------------------------------------------------------------------------
-- 1. Operator contract.
------------------------------------------------------------------------

record TidalRotatingBoussinesqOperator : Set where
  constructor tidalRotatingBoussinesqOperator
  field
    momentumEquation : String
    divergenceEquation : String
    temperatureEquation : String
    compositionEquation : String
    phaseEquation : String
    tidalForcingTerm : String
    domainAndInterface : String

open TidalRotatingBoussinesqOperator public

literalTidalRotatingBoussinesqOperator : TidalRotatingBoussinesqOperator
literalTidalRotatingBoussinesqOperator =
  tidalRotatingBoussinesqOperator
    "dt u + (u dot grad)u + 2 Omega cross u = -grad p/rho0 + nu Laplacian u + alpha g T ez - betaC g C ez + F_tide"
    "div u = 0"
    "dt T + (u dot grad)T = kappaT Laplacian T + QT"
    "dt C + (u dot grad)C = kappaC Laplacian C + QC"
    "dt phi = Fphase(u,T,C,phi)"
    "F_tide = -grad(Phi_lunar)/rho0, including the degree-2 interfacial potential"
    "rotating spherical core-BMO domains, density interface, CMB/top boundary conditions and crystallisation front"

------------------------------------------------------------------------
-- 2. Required rotating nonlinear witness.
------------------------------------------------------------------------

record TidalContinuumWitness : Set where
  constructor tidalContinuumWitness
  field
    operator : TidalRotatingBoussinesqOperator
    coriolisRetained : Bool
    nonlinearAdvectionRetained : Bool
    finiteAmplitudeSolutionSupplied : Bool
    degreeTwoInterfaceSupplied : Bool
    resonanceFrequencySupplied : Bool
    viscousDampingSupplied : Bool
    boundaryConditionsSupplied : Bool
    phaseFrontSupplied : Bool
    sameObjectFiniteSourceTraceSupplied : Bool
    witnessConclusion : String

open TidalContinuumWitness public

canonicalTidalContinuumWitness : TidalContinuumWitness
canonicalTidalContinuumWitness =
  tidalContinuumWitness
    literalTidalRotatingBoussinesqOperator
    false true false true false false false false false
    "literature route identified; rotating finite-amplitude solution remains open"

------------------------------------------------------------------------
-- 3. Coupled dynamo constraint.
------------------------------------------------------------------------

record TidalDynamoConstraint : Set where
  constructor tidalDynamoConstraint
  field
    electricalConductivity : String
    magneticDiffusivity : String
    magneticReynoldsNumber : String
    rotationConstraint : String
    conductivityVelocityConstraint : String
    coupledThermalHistory : String
    dynamoReceiptSupplied : Bool
    conclusion : String

canonicalTidalDynamoConstraint : TidalDynamoConstraint
canonicalTidalDynamoConstraint =
  tidalDynamoConstraint
    "sigma for the BMO fluid"
    "eta_m = 1 / (mu0 sigma)"
    "Rm = U L / eta_m"
    "rotating thin-shell regime and Ekman dependence"
    "strong-field action requires the supplied sigma-times-U threshold"
    "BMO thickness, heat flow, conductivity and spin history"
    false
    "dynamo compatibility is a coupled receipt, not implied by elliptical resonance"

------------------------------------------------------------------------
-- 4. Claim status boundary.
------------------------------------------------------------------------

data LiteralVelocityVortexClaimStatus : Set where
  literalClaimSuperseded : LiteralVelocityVortexClaimStatus
  literalClaimOpenOnlyUnderForcedContinuum : LiteralVelocityVortexClaimStatus

data RelationalThermochemicalClaimStatus : Set where
  relationalClaimAdmittedAsFormalRoute : RelationalThermochemicalClaimStatus

record VortexFossilClaimBoundary : Set where
  constructor vortexFossilClaimBoundary
  field
    literalStatus : LiteralVelocityVortexClaimStatus
    relationalStatus : RelationalThermochemicalClaimStatus
    tidalRouteLiteratureSupported : Bool
    tidalRotatingContinuumPaid : Bool
    dynamoCouplingPaid : Bool
    literalClaimPromoted : Bool
    relationalClaimPromoted : Bool
    boundaryReceipt : String

open VortexFossilClaimBoundary public

canonicalVortexFossilClaimBoundary : VortexFossilClaimBoundary
canonicalVortexFossilClaimBoundary =
  vortexFossilClaimBoundary
    literalClaimSuperseded
    relationalClaimAdmittedAsFormalRoute
    true false false false true
    "literal frozen velocity is superseded as the default interpretation; a forced rotating continuum may reopen only through the remaining receipts"

------------------------------------------------------------------------
-- 5. Exact remaining tidal lemmas.
------------------------------------------------------------------------

record TidalReceiptFrontier : Set where
  constructor tidalReceiptFrontier
  field
    rotatingModeExistence : String
    finiteAmplitudeContinuation : String
    viscousResonanceBalance : String
    phaseFrontCoupling : String
    sameObjectTrace : String
    dynamoCompatibility : String
    promotionRule : String

canonicalTidalReceiptFrontier : TidalReceiptFrontier
canonicalTidalReceiptFrontier =
  tidalReceiptFrontier
    "prove a degree-2 rotating interfacial mode exists at the supplied parameters"
    "continue the mode to finite amplitude with nonlinear advection retained"
    "bound resonance width, phase lag and viscous damping"
    "couple the mode to BMO crystallisation and compositional locking"
    "identify the finite NS369 source with the trace of that same solution"
    "discharge Rm, conductivity, velocity, rotation and thermal-history bounds"
    "promote only when every tidal and dynamo field is supplied and paid"

tidalRotatingContinuumOpen : Bool
tidalRotatingContinuumOpen = true

tidalRotatingContinuumOpenProof : tidalRotatingContinuumOpen ≡ true
tidalRotatingContinuumOpenProof = refl
