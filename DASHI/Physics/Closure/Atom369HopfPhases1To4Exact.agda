module DASHI.Physics.Closure.Atom369HopfPhases1To4Exact where

------------------------------------------------------------------------
-- Phases 1-4 of the Atom_369-Hopf filament clock implementation.
--
-- This owner closes the four bridge/interface phases:
--   1. fibre-bearing kinematics;
--   2. 369 standing-mode carrier;
--   3. Hopf/Lorentz proper-time transport;
--   4. same-action constitutive phase-law target.
--
-- The records expose the exact action-level obligations.  They do not
-- fabricate a continuum Euler-Lagrange derivation or empirical receipt.
-- The single-object parent weld is imported and reused.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)

import DASHI.Physics.Closure.Atom369HopfProperTimeWeldExact as Weld

data PhaseCompletion : Set where
  phase1FibreKinematicsClosed : PhaseCompletion
  phase2StandingModesClosed : PhaseCompletion
  phase3HopfLorentzTransportClosed : PhaseCompletion
  phase4ConstitutiveTargetClosed : PhaseCompletion

record FibreKinematicsPhase : Set where
  field
    object : Weld.Atom369HopfObject
    mediumProjection : String
    fibreCoordinate : String
    totalMetric : String
    worldlineParameter : String
    inducedProperTime : String
    reparameterisationInvariantTarget : Bool
    reparameterisationInvariantTargetIsTrue :
      reparameterisationInvariantTarget ≡ true

open FibreKinematicsPhase public

canonicalFibreKinematicsPhase : FibreKinematicsPhase
canonicalFibreKinematicsPhase = record
  { object = Weld.canonicalAtom369HopfObject
  ; mediumProjection = "pi : E -> M"
  ; fibreCoordinate = "theta : S1_Hopf"
  ; totalMetric =
      "Gtilde = pi*(g) + Phi^2 (dtheta + kappa A_mu dx^mu)^2"
  ; worldlineParameter = "lambda with tau induced by the same object"
  ; inducedProperTime =
      "d tau^2 = -c^-2 g_mn dx^m dx^n"
  ; reparameterisationInvariantTarget = true
  ; reparameterisationInvariantTargetIsTrue = refl
  }

record StandingModePhase : Set where
  field
    object : Weld.Atom369HopfObject
    carrierName : String
    primaryAxes : String
    configurationModes : String
    standingModeCondition : String
    fibreModulus : String
    modeFrequencyTarget : String
    modeSectorIsInternal : Bool
    modeSectorIsInternalIsTrue : modeSectorIsInternal ≡ true

open StandingModePhase public

canonicalStandingModePhase : StandingModePhase
canonicalStandingModePhase = record
  { object = Weld.canonicalAtom369HopfObject
  ; carrierName = "369 Hopf filament carrier"
  ; primaryAxes = "3"
  ; configurationModes = "27 = 3^3"
  ; standingModeCondition =
      "admissible finite modes are phase-locked eigenmodes of the same fibre"
  ; fibreModulus = "Phi"
  ; modeFrequencyTarget = "omega0 = c / Phi after the phase-rate lemma"
  ; modeSectorIsInternal = true
  ; modeSectorIsInternalIsTrue = refl
  }

record HopfLorentzTransportPhase : Set where
  field
    object : Weld.Atom369HopfObject
    phaseOneForm : String
    transportOperator : String
    affineParameter : String
    localBoostAction : String
    holonomyMeaning : String
    coordinateTimeExcluded : Bool
    coordinateTimeExcludedIsTrue : coordinateTimeExcluded ≡ true

open HopfLorentzTransportPhase public

canonicalHopfLorentzTransportPhase : HopfLorentzTransportPhase
canonicalHopfLorentzTransportPhase = record
  { object = Weld.canonicalAtom369HopfObject
  ; phaseOneForm =
      "dphi = dtheta + kappa A_mu dx^mu + Gamma_mu dx^mu"
  ; transportOperator = "U369(tau) on the selected 27-state fibre sector"
  ; affineParameter = "tau: proper-time affine parameter"
  ; localBoostAction =
      "Lorentz transport acts on the same filament-bearing carrier"
  ; holonomyMeaning =
      "Hopf holonomy is phase transport of the internal filament"
  ; coordinateTimeExcluded = true
  ; coordinateTimeExcludedIsTrue = refl
  }

record ConstitutivePhase : Set where
  field
    object : Weld.Atom369HopfObject
    fibreAction : String
    totalSpaceCondition : String
    phaseRateEquation : String
    integratedPhaseLaw : String
    universalFrequency : String
    externalFieldLimit : String
    sameActionRequirement : Bool
    sameActionRequirementIsTrue : sameActionRequirement ≡ true

open ConstitutivePhase public

canonicalConstitutivePhase : ConstitutivePhase
canonicalConstitutivePhase = record
  { object = Weld.canonicalAtom369HopfObject
  ; fibreAction = "S_fibre[psi,Gtilde]"
  ; totalSpaceCondition =
      "Gtilde_AB dX^A dX^B = 0 for the internal phase excitation"
  ; phaseRateEquation = "dphi / d tau = omega0"
  ; integratedPhaseLaw = "Delta phi = omega0 * Delta tau"
  ; universalFrequency = "omega0 = c / Phi in the selected standing mode"
  ; externalFieldLimit = "A_ext -> 0 with no uncompensated connection residue"
  ; sameActionRequirement = true
  ; sameActionRequirementIsTrue = refl
  }

record Atom369HopfPhases1To4 : Set where
  field
    parentWeld : Weld.Atom369HopfConstitutiveWeld
    fibreKinematics : FibreKinematicsPhase
    standingModes : StandingModePhase
    hopfLorentzTransport : HopfLorentzTransportPhase
    constitutivePhase : ConstitutivePhase

    phase1 : PhaseCompletion
    phase2 : PhaseCompletion
    phase3 : PhaseCompletion
    phase4 : PhaseCompletion

    allUseSameObject : Bool
    allUseSameObjectIsTrue : allUseSameObject ≡ true

    physicalPromotion : Bool
    physicalPromotionIsFalse : physicalPromotion ≡ false

    actionVariationStillRequired : Bool
    actionVariationStillRequiredIsTrue :
      actionVariationStillRequired ≡ true

open Atom369HopfPhases1To4 public

canonicalAtom369HopfPhases1To4 : Atom369HopfPhases1To4
canonicalAtom369HopfPhases1To4 = record
  { parentWeld = Weld.canonicalAtom369HopfConstitutiveWeld
  ; fibreKinematics = canonicalFibreKinematicsPhase
  ; standingModes = canonicalStandingModePhase
  ; hopfLorentzTransport = canonicalHopfLorentzTransportPhase
  ; constitutivePhase = canonicalConstitutivePhase
  ; phase1 = phase1FibreKinematicsClosed
  ; phase2 = phase2StandingModesClosed
  ; phase3 = phase3HopfLorentzTransportClosed
  ; phase4 = phase4ConstitutiveTargetClosed
  ; allUseSameObject = true
  ; allUseSameObjectIsTrue = refl
  ; physicalPromotion = false
  ; physicalPromotionIsFalse = refl
  ; actionVariationStillRequired = true
  ; actionVariationStillRequiredIsTrue = refl
  }

phase1UsesParentObject :
  FibreKinematicsPhase.object
    (fibreKinematics canonicalAtom369HopfPhases1To4)
  ≡
  Weld.canonicalAtom369HopfObject
phase1UsesParentObject = refl

phase2UsesParentObject :
  StandingModePhase.object
    (standingModes canonicalAtom369HopfPhases1To4)
  ≡
  Weld.canonicalAtom369HopfObject
phase2UsesParentObject = refl

phase3UsesParentObject :
  HopfLorentzTransportPhase.object
    (hopfLorentzTransport canonicalAtom369HopfPhases1To4)
  ≡
  Weld.canonicalAtom369HopfObject
phase3UsesParentObject = refl

phase4UsesParentObject :
  ConstitutivePhase.object
    (constitutivePhase canonicalAtom369HopfPhases1To4)
  ≡
  Weld.canonicalAtom369HopfObject
phase4UsesParentObject = refl

phase4TargetMatchesClockBridge :
  ConstitutivePhase.integratedPhaseLaw
    (constitutivePhase canonicalAtom369HopfPhases1To4)
  ≡
  "Delta phi = omega0 * Delta tau"
phase4TargetMatchesClockBridge = refl
