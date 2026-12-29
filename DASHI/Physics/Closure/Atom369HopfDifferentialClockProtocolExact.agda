module DASHI.Physics.Closure.Atom369HopfDifferentialClockProtocolExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)
open import Data.List.Base using (List; _∷_; [])

import DASHI.Physics.Closure.Atom369HopfCoupledVariationExact as Coupled
import DASHI.Physics.Closure.AtomicClockSISecondCalibrationBridge as SI
import DASHI.Physics.Closure.QuantumClockDimensionlessObservableLaw as ClockLaw

------------------------------------------------------------------------
-- Phase 11: differential clock / impulse protocol.
--
-- The protocol is parameterised by the physical coupling, geometry,
-- modulus, drive, and telemetry.  It gives a null-Maxwell control and a
-- non-zero-Hopf alternative without inventing values for absent inputs.
------------------------------------------------------------------------

record DifferentialConfiguration : Set where
  field
    lockedArm : String
    controlArm : String
    coLocation : String
    MaxwellNullCondition : String
    HopfOnCondition : String
    HopfOffCondition : String
    modulusCondition : String
    thermalCondition : String
    driveCondition : String

open DifferentialConfiguration public

canonicalDifferentialConfiguration : DifferentialConfiguration
canonicalDifferentialConfiguration =
  record
    { lockedArm = "369 phase-locked Atom369Hopf carrier"
    ; controlArm = "unlocked or symmetry-reversed carrier with matched ordinary clock"
    ; coLocation = "same gravitational potential, temperature, shielding, and coordinate path"
    ; MaxwellNullCondition = "F_EM(mu nu) = 0 throughout the interaction region, with topology and boundary conditions recorded"
    ; HopfOnCondition = "R_phase(mu nu) u^nu is non-zero or phase holonomy is topologically non-trivial"
    ; HopfOffCondition = "same apparatus with the 369 lock removed or phase-curl source reversed"
    ; modulusCondition = "partial_mu Phi = 0 in the universal comparison volume"
    ; thermalCondition = "drive-induced locking exceeds decoherence rate and thermal leakage"
    ; driveCondition = "Omega_drive is below the measured Delta omega_369 gap in the adiabatic lane"
    }

record DifferentialObservable : Set where
  field
    phaseBeat : String
    fractionalFrequency : String
    differentialAcceleration : String
    impulse : String
    MaxwellNullPrediction : String
    HopfAlternativePrediction : String
    standardPhysicsControl : String

open DifferentialObservable public

canonicalDifferentialObservable : DifferentialObservable
canonicalDifferentialObservable =
  record
    { phaseBeat = "y_phi = (phi_locked - phi_control)/(2 pi T)"
    ; fractionalFrequency = "delta_nu/nu = [Delta phi/(omega0 T)] - 1"
    ; differentialAcceleration = "Delta a^mu = c Phi (R_phase^mu_nu u^nu) when F_EM=0 and partial Phi=0"
    ; impulse = "J^mu = integral Delta a^mu d tau, with opposite field/Hopf momentum recorded"
    ; MaxwellNullPrediction = "F_EM=0 and R_phase=0 implies y_phi=0 and Delta a=0 after matched calibration"
    ; HopfAlternativePrediction = "F_EM=0 and R_phase not equal to 0 predicts a non-zero differential phase or impulse"
    ; standardPhysicsControl = "ordinary Stark, Zeeman, collisional, refractive, servo, thermal, and mechanical channels are measured and subtracted"
    }

record SIParameterSurface : Set where
  field
    cs133Anchor : String
    hertzDefinition : String
    phaseUnit : String
    accelerationUnit : String
    missingInputs : List String

open SIParameterSurface public

canonicalSIParameterSurface : SIParameterSurface
canonicalSIParameterSurface =
  record
    { cs133Anchor = "9192631770 cycles per SI second"
    ; hertzDefinition = "Hz = cycle per second; phase beat is converted through the measured interrogation time T"
    ; phaseUnit = "radian or cycle, fixed before unblinding"
    ; accelerationUnit = "m s^-2"
    ; missingInputs =
        "kappa"
        ∷ "Phi and omega0"
        ∷ "R_phase geometry and drive amplitude"
        ∷ "interrogation time and lock bandwidth"
        ∷ "mass, field envelope, and telemetry uncertainty"
        ∷ []
    }

record Phase11ProtocolGate : Set where
  field
    configuration : DifferentialConfiguration
    observable : DifferentialObservable
    si : SIParameterSurface
    blindAnalysis : Bool
    blindAnalysisIsTrue : blindAnalysis ≡ true
    measurableSignatureRequired : Bool
    measurableSignatureRequiredIsTrue : measurableSignatureRequired ≡ true
    numericalPredictionAvailable : Bool
    numericalPredictionAvailableIsFalse : numericalPredictionAvailable ≡ false
    exactRemainingLemma : String
    boundary : List String

open Phase11ProtocolGate public

canonicalPhase11ProtocolGate : Phase11ProtocolGate
canonicalPhase11ProtocolGate =
  record
    { configuration = canonicalDifferentialConfiguration
    ; observable = canonicalDifferentialObservable
    ; si = canonicalSIParameterSurface
    ; blindAnalysis = true
    ; blindAnalysisIsTrue = refl
    ; measurableSignatureRequired = true
    ; measurableSignatureRequiredIsTrue = refl
    ; numericalPredictionAvailable = false
    ; numericalPredictionAvailableIsFalse = refl
    ; exactRemainingLemma =
        "instantiate kappa, Phi, R_phase, gap, apparatus geometry, and uncertainty model; then compute the power/impulse and clock-beat curves"
    ; boundary =
        "the protocol is falsifiable but not numerically instantiated"
        ∷ "a static pure-gauge connection produces no local force; only holonomy or phase curvature can supply the alternative channel"
        ∷ "no non-zero experimental result is claimed"
        ∷ []
    }

record Phase11Deliverable : Set where
  field
    owner : String
    gate : Phase11ProtocolGate
    deliverables : List String

open Phase11Deliverable public

canonicalPhase11Deliverable : Phase11Deliverable
canonicalPhase11Deliverable =
  record
    { owner = "Atom369HopfDifferentialClockProtocolExact.agda"
    ; gate = canonicalPhase11ProtocolGate
    ; deliverables =
        "co-located locked/control clock design"
        ∷ "null-Maxwell / non-zero-Hopf prediction split"
        ∷ "SI observable equations"
        ∷ "blind-analysis and calibration controls"
        ∷ []
    }
