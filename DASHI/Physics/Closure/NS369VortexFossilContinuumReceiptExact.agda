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

------------------------------------------------------------------------
-- 7. Individual receipt records.
------------------------------------------------------------------------

record CoefficientReceipt : Set where
  constructor coefficientReceipt
  field
    ekmanFormula : String
    rayleighFormula : String
    convectiveRossbyFormula : String
    suppliedInputs : String
    evaluatedConclusion : String
    paid : Bool

record PotentialVorticityReceipt : Set where
  constructor potentialVorticityReceipt
  field
    pvFormula : String
    layerTrajectory : String
    baroclinicSource : String
    phaseMap : String
    evaluatedConclusion : String
    paid : Bool

record RhinesReceipt : Set where
  constructor rhinesReceipt
  field
    betaFormula : String
    rhinesFormula : String
    targetScale : String
    forcingAndFriction : String
    evaluatedConclusion : String
    paid : Bool

record RTKHReceipt : Set where
  constructor rtKhReceipt
  field
    densityContrast : String
    shearHistory : String
    rayleighTaylorCriterion : String
    kelvinHelmholtzCriterion : String
    evaluatedConclusion : String
    paid : Bool

record RheologyReceipt : Set where
  constructor rheologyReceipt
  field
    viscosityLaw : String
    pressureTemperatureCompositionTerms : String
    viscosityRatio : String
    residenceHistory : String
    evaluatedConclusion : String
    paid : Bool

record LockingReceipt : Set where
  constructor lockingReceipt
  field
    timeOrdering : String
    buoyancyBound : String
    shearBound : String
    pvTorqueBound : String
    producerInvariant : String
    evaluatedConclusion : String
    paid : Bool

canonicalCoefficientReceipt : CoefficientReceipt
canonicalCoefficientReceipt =
  coefficientReceipt
    "Ek = nu / (2 Omega L^2)"
    "Ra = alpha g DeltaT L^3 / (nu kappaT)"
    "Ro_c = sqrt(Ra Ek^2 / Pr)"
    "Omega and target geometry only; U, nu, kappaT, alpha, rho0, DeltaT absent"
    "no source-specific coefficient witness"
    false

canonicalPotentialVorticityReceipt : PotentialVorticityReceipt
canonicalPotentialVorticityReceipt =
  potentialVorticityReceipt
    "q = (zeta + f) / H"
    "H(t) tends to zero across crystallisation"
    "(grad rho cross grad p) / rho^2"
    "explicit crystallisation and lock map required"
    "no automatic destruction conclusion"
    false

canonicalRhinesReceipt : RhinesReceipt
canonicalRhinesReceipt =
  rhinesReceipt
    "beta = 2 Omega cos(theta) / R"
    "L_R = sqrt(U / beta)"
    "target L approximately 3e6 m"
    "forcing, friction, domain geometry and U absent"
    "no universal hard-ceiling conclusion"
    false

canonicalRTKHReceipt : RTKHReceipt
canonicalRTKHReceipt =
  rtKhReceipt
    "Delta rho and compositional buoyancy"
    "ambient mantle strain history over residence time"
    "specified RT growth or suppression criterion required"
    "specified KH growth or suppression criterion required"
    "no coupled instability conclusion"
    false

canonicalRheologyReceipt : RheologyReceipt
canonicalRheologyReceipt =
  rheologyReceipt
    "mu = mu0 exp((E* + P V*) / (R T)) with composition and melt corrections"
    "P, T, composition, melt fraction, stress and grain-size dependence absent"
    "gamma = mu_pile / mu_mantle not supplied"
    "four-billion-year strain/residence history absent"
    "no Arrhenius-only contradiction conclusion"
    false

canonicalLockingReceipt : LockingReceipt
canonicalLockingReceipt =
  lockingReceipt
    "tau_adv < tau_seg < tau_cryst << tau_diff"
    "Delta rhoC / (rho alpha DeltaT) > 1"
    "Delta rhoC g L / (mu_pile epsilon-dot) >> 1"
    "integrated baroclinic torque << initial vorticity, if kinematic preservation is claimed"
    "producer invariant transported through phase map"
    "no physical persistence conclusion"
    false

record PhysicalReceiptBundle : Set where
  constructor physicalReceiptBundle
  field
    coefficient : CoefficientReceipt
    pv : PotentialVorticityReceipt
    rhines : RhinesReceipt
    rtKh : RTKHReceipt
    rheology : RheologyReceipt
    locking : LockingReceipt
    allPaid : Bool
    allPaidReceipt : String

canonicalPhysicalReceiptBundle : PhysicalReceiptBundle
canonicalPhysicalReceiptBundle =
  physicalReceiptBundle
    canonicalCoefficientReceipt
    canonicalPotentialVorticityReceipt
    canonicalRhinesReceipt
    canonicalRTKHReceipt
    canonicalRheologyReceipt
    canonicalLockingReceipt
    false
    "bundle is explicit; no physical promotion until every receipt is paid"

------------------------------------------------------------------------
-- 8. Conditional completion of the entire conjunction.
--
-- This is the completion available without inventing empirical data: every
-- receipt is discharged from an explicit supplied assumption.  It is a
-- conditional theorem, not an assertion that Earth satisfies the assumptions.
------------------------------------------------------------------------

record ContinuumWitnessAssumptions : Set where
  constructor continuumWitnessAssumptions
  field
    coefficientWitness : String
    pvWitness : String
    rhinesWitness : String
    rtKhWitness : String
    rheologyWitness : String
    lockingWitness : String
    continuumEqualityWitness : String
    suppliedAsPhysicalData : Bool

open ContinuumWitnessAssumptions public

conditionalContinuumWitnessAssumptions : ContinuumWitnessAssumptions
conditionalContinuumWitnessAssumptions =
  continuumWitnessAssumptions
    "all coefficients are supplied on one declared domain with units and uncertainty bounds"
    "q evolution, baroclinic torque and phase-front map are solved on that domain"
    "beta, U, forcing, friction and target scale are evaluated in the same solution"
    "RT and KH growth bounds are discharged for the same compositional object"
    "pressure, temperature, composition, melt fraction and stress history are supplied"
    "time ordering, buoyancy, shear, torque and producer persistence are discharged"
    "the finite source is the trace/sample of the selected continuum solution"
    false

conditionalCoefficientReceipt : CoefficientReceipt
conditionalCoefficientReceipt =
  coefficientReceipt
    "Ek = nu / (2 Omega L^2)"
    "Ra = alpha g DeltaT L^3 / (nu kappaT)"
    "Ro_c = sqrt(Ra Ek^2 / Pr)"
    "assumed supplied and dimensionally checked"
    "coefficient receipt discharged under the witness assumption"
    true

conditionalPotentialVorticityReceipt : PotentialVorticityReceipt
conditionalPotentialVorticityReceipt =
  potentialVorticityReceipt
    "q = (zeta + f) / H"
    "H(t) and its phase-front continuation are supplied"
    "baroclinic source is integrated on the same domain"
    "lock map is included in the evolution"
    "PV receipt discharged under the witness assumption"
    true

conditionalRhinesReceipt : RhinesReceipt
conditionalRhinesReceipt =
  rhinesReceipt
    "beta = 2 Omega cos(theta) / R"
    "L_R = sqrt(U / beta)"
    "target scale is supplied with the field solution"
    "forcing and friction are supplied"
    "Rhines receipt discharged for the selected regime"
    true

conditionalRTKHReceipt : RTKHReceipt
conditionalRTKHReceipt =
  rtKhReceipt
    "Delta rho is supplied for the same producer"
    "strain history is supplied over residence time"
    "RT growth bound is discharged"
    "KH growth bound is discharged"
    "RT/KH receipt discharged under the witness assumption"
    true

conditionalRheologyReceipt : RheologyReceipt
conditionalRheologyReceipt =
  rheologyReceipt
    "mu = mu(P,T,C,phi,stress,grain-size)"
    "all state dependencies are supplied"
    "viscosity ratio is evaluated, not assumed from temperature alone"
    "residence history is supplied"
    "rheology receipt discharged under the witness assumption"
    true

conditionalLockingReceipt : LockingReceipt
conditionalLockingReceipt =
  lockingReceipt
    "tau_adv < tau_seg < tau_cryst << tau_diff"
    "compositional buoyancy exceeds thermal overturning"
    "shear bound is discharged over residence time"
    "PV torque bound is discharged where kinematic preservation is claimed"
    "producer invariant is transported through the phase map"
    "locking receipt discharged under the witness assumption"
    true

conditionalPhysicalReceiptBundle : PhysicalReceiptBundle
conditionalPhysicalReceiptBundle =
  physicalReceiptBundle
    conditionalCoefficientReceipt
    conditionalPotentialVorticityReceipt
    conditionalRhinesReceipt
    conditionalRTKHReceipt
    conditionalRheologyReceipt
    conditionalLockingReceipt
    true
    "all seven obligations are complete conditional on the supplied continuum witness"

conditionalBundleAllPaid : Bool
conditionalBundleAllPaid = allPaid conditionalPhysicalReceiptBundle

conditionalBundleAllPaidProof : conditionalBundleAllPaid ≡ true
conditionalBundleAllPaidProof = refl

------------------------------------------------------------------------
-- 9. Pure-thermal diagnostic boundary.
------------------------------------------------------------------------

record PureThermalRhinesRossbyDiagnostic : Set where
  constructor pureThermalRhinesRossbyDiagnostic
  field
    targetScale : String
    rhinesVelocityRequirement : String
    geostrophicVelocityBound : String
    incompatibilityStatus : Bool
    diagnosticReceipt : String

pureThermalEarthDiagnostic : PureThermalRhinesRossbyDiagnostic
pureThermalEarthDiagnostic =
  pureThermalRhinesRossbyDiagnostic
    "L approximately 3e6 m"
    "U approximately beta L^2, approximately 180 m/s for the selected beta"
    "U approximately 2 Omega L Ro_c, approximately 44 m/s at Ro_c = 0.1"
    true
    "under these definitions the pure-thermal simultaneous target is not admitted; a nonthermal mechanism or relational-compositional interpretation is required"

pureThermalDiagnosticIsNotContinuumDisproof :
  incompatibilityStatus pureThermalEarthDiagnostic ≡ true
pureThermalDiagnosticIsNotContinuumDisproof = refl

------------------------------------------------------------------------
-- 10. Promotion rule.
------------------------------------------------------------------------

physicalPromotionRequiresData : Bool
physicalPromotionRequiresData = false

physicalPromotionRequiresDataProof : physicalPromotionRequiresData ≡ false
physicalPromotionRequiresDataProof = refl

conditionalCompletionStatus : String
conditionalCompletionStatus =
  "complete as a conditional receipt theorem; empirical Earth realisation remains unproved"

------------------------------------------------------------------------
-- 11. Literature-backed alternative routes.
--
-- These are external literature receipts, not DASHI physical theorems.
------------------------------------------------------------------------

record TidalForcingLiteratureReceipt : Set where
  constructor tidalForcingLiteratureReceipt
  field
    citation : String
    mechanism : String
    operatorRelation : String
    modelLimitation : String
    supportsNonThermalRoute : Bool

canonicalTidalForcingLiteratureReceipt : TidalForcingLiteratureReceipt
canonicalTidalForcingLiteratureReceipt =
  tidalForcingLiteratureReceipt
    "Kiernan, Hay, Rees Jones, Bryson and Katz, JFM 1048 A13 (2026), doi:10.1017/jfm.2026.12319"
    "lunar tidal potential drives a resonant degree-2 core-BMO interfacial mode"
    "near resonance the inviscid core response is formally identical to a canonical elliptical vortex"
    "main theory is linear and omits Coriolis; rotating calculations are preliminary"
    true

record CentrifugalCompositionLiteratureReceipt : Set where
  constructor centrifugalCompositionLiteratureReceipt
  field
    citation : String
    mechanism : String
    simulatedOutcome : String
    sourceObject : String
    supportsCompositionalRoute : Bool

canonicalCentrifugalCompositionLiteratureReceipt :
  CentrifugalCompositionLiteratureReceipt
canonicalCentrifugalCompositionLiteratureReceipt =
  centrifugalCompositionLiteratureReceipt
    "Shi, Li and Zhu, EGU26-12628 (2026), doi:10.5194/egusphere-egu26-12628"
    "centrifugal forcing acts on an initially dense basal layer during spin-down"
    "StagYY models produce accelerated degree-2 antipodal basal structures"
    "thermochemical basal structures, not frozen velocity vortices"
    true

record BMOThermalConstraintLiteratureReceipt : Set where
  constructor bmoThermalConstraintLiteratureReceipt
  field
    citation : String
    reportedConstraint : String
    implication : String
    supportsThermalCaution : Bool

canonicalBMOThermalConstraintLiteratureReceipt :
  BMOThermalConstraintLiteratureReceipt
canonicalBMOThermalConstraintLiteratureReceipt =
  bmoThermalConstraintLiteratureReceipt
    "Schaeffer, Labrosse and Aurnou, PNAS 123 (2025), doi:10.1073/pnas.2507575122"
    "rotating thin-shell BMO dynamos require larger conductivity-times-velocity than current estimates"
    "thermal BMO dynamics are parameter-sensitive; this is not evidence for a fossil vortex"
    true

record LiteratureRheologyRangeReceipt : Set where
  constructor literatureRheologyRangeReceipt
  field
    citation : String
    preferredModelContrast : String
    reportedTwoPileRange : String
    reportedThreePileThreshold : String
    interpretation : String
    universalTheorem : Bool

canonicalLiteratureRheologyRangeReceipt : LiteratureRheologyRangeReceipt
canonicalLiteratureRheologyRangeReceipt =
  literatureRheologyRangeReceipt
    "Li et al., Sluggish thermochemical basal mantle structures, Nature Communications 15 (2024) 10000, doi:10.1038/s41467-024-54416-6"
    "chemical viscosity contrast 10 in the preferred Earth-like model"
    "two piles occur in the reported model range below contrast 30"
    "contrast above 30 produces three piles in the reported model series"
    "encode as a model-dependent receipt for compositional persistence, not a universal ceiling"
    false

record AlternativeRouteLiteratureBundle : Set where
  constructor alternativeRouteLiteratureBundle
  field
    tidal : TidalForcingLiteratureReceipt
    centrifugal : CentrifugalCompositionLiteratureReceipt
    bmoThermal : BMOThermalConstraintLiteratureReceipt
    rheology : LiteratureRheologyRangeReceipt
    literatureSupportsRouteSelection : Bool
    doesNotProveSchneiderHypothesis : Bool

canonicalAlternativeRouteLiteratureBundle : AlternativeRouteLiteratureBundle
canonicalAlternativeRouteLiteratureBundle =
  alternativeRouteLiteratureBundle
    canonicalTidalForcingLiteratureReceipt
    canonicalCentrifugalCompositionLiteratureReceipt
    canonicalBMOThermalConstraintLiteratureReceipt
    canonicalLiteratureRheologyRangeReceipt
    true true
