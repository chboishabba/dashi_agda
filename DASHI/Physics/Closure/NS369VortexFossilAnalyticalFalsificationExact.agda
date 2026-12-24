module DASHI.Physics.Closure.NS369VortexFossilAnalyticalFalsificationExact where

------------------------------------------------------------------------
-- ANALYTICAL FALSIFICATION PREDICATES FOR THE VORTEX-FOSSIL HYPOTHESIS
--
-- These records encode the exact obligations suggested by the Rhines,
-- potential-vorticity, and rheological arguments.  They do not promote any
-- numerical estimate to a theorem and do not treat the Rhines scale as a
-- universal hard ceiling.
------------------------------------------------------------------------

open import DASHI.Core.Prelude
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)

------------------------------------------------------------------------
-- Dimensionless parameter interface.
------------------------------------------------------------------------

record RotatingBoussinesqParameterWitness : Set where
  constructor rotatingBoussinesqParameterWitness
  field
    ekmanDefinition : String
    rayleighDefinition : String
    convectiveRossbyDefinition : String
    rhinesDefinition : String
    lockingDefinition : String

    ekmanRegimeAdmitted : Bool
    geostrophicRegimeAdmitted : Bool
    rhinesScaleComputed : Bool
    lockingRegimeAdmitted : Bool

    physicalCoefficientSource : String
    numericalEvaluationReceipt : String

open RotatingBoussinesqParameterWitness public

canonicalRotatingBoussinesqParameterWitness :
  RotatingBoussinesqParameterWitness
canonicalRotatingBoussinesqParameterWitness =
  rotatingBoussinesqParameterWitness
    "Ek = nu / (2 Omega L^2)"
    "Ra = alpha g DeltaT L^3 / (nu kappa)"
    "Ro_c = sqrt(Ra Ek^2 / Pr)"
    "L_R = sqrt(U / beta)"
    "Phi_lock = composition + shear + phase persistence conditions"
    false false false false
    "source-specific mantle coefficients required"
    "no numerical Schneider-regime evaluation supplied"

------------------------------------------------------------------------
-- Rhines predicate.
------------------------------------------------------------------------

record RhinesScalePredicate : Set where
  constructor rhinesScalePredicate
  field
    betaPositive : Bool
    velocityScaleSupplied : Bool
    targetScaleSupplied : Bool
    rhinesRatioDefined : Bool
    targetExceedsComputedRhinesScale : Bool

    cascadeArrestClaim : Bool
    cascadeArrestClaimIsNotAutomatic :
      cascadeArrestClaim ≡ false

    alternativeLargeScaleMechanism : String
    requiredConclusion : String
    conclusionPaid : Bool

open RhinesScalePredicate public

canonicalRhinesScalePredicate : RhinesScalePredicate
canonicalRhinesScalePredicate =
  rhinesScalePredicate
    false false false false false
    false refl
    "friction, forcing, domain geometry, coherent-vortex circulation and/or Lorentz coupling"
    "if the evaluated L_R is below the target scale, the selected vortex regime is excluded under the stated model"
    false

------------------------------------------------------------------------
-- Potential-vorticity / layer-collapse predicate.
------------------------------------------------------------------------

record PotentialVorticityLayerCollapsePredicate : Set where
  constructor potentialVorticityLayerCollapsePredicate
  field
    pvLaw : String
    layerThicknessTrajectory : String
    baroclinicTorqueTerm : String
    crystallisationTime : String
    lockTime : String

    inviscidPVAssumptionAdmitted : Bool
    baroclinicTermControlled : Bool
    phaseTransitionModelSupplied : Bool
    pvDestructionConclusion : Bool

    pvDestructionConclusionIsNotAutomatic :
      pvDestructionConclusion ≡ false

    requiredConclusion : String
    conclusionPaid : Bool

open PotentialVorticityLayerCollapsePredicate public

canonicalPotentialVorticityLayerCollapsePredicate :
  PotentialVorticityLayerCollapsePredicate
canonicalPotentialVorticityLayerCollapsePredicate =
  potentialVorticityLayerCollapsePredicate
    "q = (zeta + f) / H in the shallow-water reduction"
    "H(t) -> 0 during crystallisation"
    "baroclinic torque = (grad rho x grad p) / rho^2"
    "tau_cryst"
    "tau_lock"
    false false false false refl
    "PV evolution must be evaluated with the sign convention, baroclinic source and phase-transition model fixed"
    false

------------------------------------------------------------------------
-- Rayleigh-Taylor / Kelvin-Helmholtz / rheology predicate.
------------------------------------------------------------------------

record RheologicalStabilityPredicate : Set where
  constructor rheologicalStabilityPredicate
  field
    densityContrast : String
    viscosityRatio : String
    strainRate : String
    buoyancyNumber : String
    rheologyLaw : String
    residenceTime : String

    rayleighTaylorCriterionSupplied : Bool
    kelvinHelmholtzCriterionSupplied : Bool
    arrheniusParametersSupplied : Bool
    viscosityContrastBoundSupplied : Bool
    thermalBuoyancyCompared : Bool
    slabShearHistorySupplied : Bool

    stabilityConclusion : String
    stabilityConclusionPaid : Bool

open RheologicalStabilityPredicate public

canonicalRheologicalStabilityPredicate :
  RheologicalStabilityPredicate
canonicalRheologicalStabilityPredicate =
  rheologicalStabilityPredicate
    "Delta rho"
    "gamma = mu_pile / mu_mantle"
    "epsilon-dot"
    "B = Delta rho g H / (mu epsilon-dot)"
    "mu = mu_0 exp((E* + P V*) / (R T))"
    "4 Gyr"
    false false false false false false
    "the hot-and-dense tradeoff must be evaluated in a coupled stability model"
    false

------------------------------------------------------------------------
-- Producer-preserving lock predicate.
------------------------------------------------------------------------

record ProducerPreservingLockPredicate : Set where
  constructor producerPreservingLockPredicate
  field
    advectiveTime : String
    segregationTime : String
    crystallisationTime : String
    diffusionTime : String
    densityBuoyancyInequality : String
    shearInequality : String
    pvTorqueInequality : String

    orderingWitnessSupplied : Bool
    buoyancyWitnessSupplied : Bool
    shearWitnessSupplied : Bool
    pvTorqueWitnessSupplied : Bool
    producerPreservationWitnessSupplied : Bool

    physicalLockConclusion : String
    physicalLockConclusionPaid : Bool

open ProducerPreservingLockPredicate public

canonicalProducerPreservingLockPredicate :
  ProducerPreservingLockPredicate
canonicalProducerPreservingLockPredicate =
  producerPreservingLockPredicate
    "tau_adv = L / U"
    "tau_seg"
    "tau_cryst"
    "tau_diff = L^2 / kappa_C"
    "Delta rho_C / (rho alpha Delta T) > 1"
    "Delta rho_C g L / (mu_pile epsilon-dot) >> 1"
    "integrated baroclinic torque << initial vorticity"
    false false false false false
    "the producer survives the physical locking map"
    false

------------------------------------------------------------------------
-- Aggregate analytical falsification boundary.
------------------------------------------------------------------------

record VortexFossilAnalyticalFalsificationBoundary : Set where
  constructor vortexFossilAnalyticalFalsificationBoundary
  field
    rhinesPredicateFormalized : Bool
    pvPredicateFormalized : Bool
    rheologyPredicateFormalized : Bool
    lockingPredicateFormalized : Bool

    rhinesHardCeilingPromoted : Bool
    rhinesHardCeilingPromotedIsFalse :
      rhinesHardCeilingPromoted ≡ false
    pvAutomaticDestructionPromoted : Bool
    pvAutomaticDestructionPromotedIsFalse :
      pvAutomaticDestructionPromoted ≡ false
    arrheniusAutomaticContradictionPromoted : Bool
    arrheniusAutomaticContradictionPromotedIsFalse :
      arrheniusAutomaticContradictionPromoted ≡ false

    physicalWitnessSpaceEvaluated : Bool
    physicalWitnessSpaceEvaluatedIsFalse :
      physicalWitnessSpaceEvaluated ≡ false
    externalHypothesisFalsified : Bool
    externalHypothesisFalsifiedIsFalse :
      externalHypothesisFalsified ≡ false

canonicalVortexFossilAnalyticalFalsificationBoundary :
  VortexFossilAnalyticalFalsificationBoundary
canonicalVortexFossilAnalyticalFalsificationBoundary =
  vortexFossilAnalyticalFalsificationBoundary
    true true true true
    false refl
    false refl
    false refl
    false refl
    false refl
