module DASHI.Physics.Closure.Atom369HopfExperimentalInstantiationExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)
open import Data.List.Base using (List; _∷_; [])

import DASHI.Physics.Closure.Atom369HopfDifferentialClockProtocolExact as Protocol

------------------------------------------------------------------------
-- SI experiment instantiation.  Inputs are explicit so numerical values
-- cannot be smuggled into the formal surface.
------------------------------------------------------------------------

record ExperimentalInputs : Set where
  field
    kappa : String
    Phi : String
    omega0 : String
    Rphase : String
    interrogationTime : String
    driveFrequency : String
    spectralGap : String
    driveMatrixElement : String
    carrierMass : String
    geometry : String
    temperature : String
    decoherenceRate : String
    lockBandwidth : String
    uncertaintyModel : String

open ExperimentalInputs public

record ExperimentEquations : Set where
  field
    phaseBeat : String
    fractionalFrequency : String
    acceleration : String
    impulse : String
    driveThreshold : String
    decoherenceGate : String
    SIConversion : String

open ExperimentEquations public

canonicalExperimentEquations : ExperimentEquations
canonicalExperimentEquations =
  record
    { phaseBeat = "y_phi = (phi_lock - phi_control)/(2 pi T)"
    ; fractionalFrequency = "delta_nu/nu = y_phi"
    ; acceleration = "Delta a^mu = c Phi R_phase^mu_nu u^nu when F_EM=0 and grad Phi=0"
    ; impulse = "Delta P^mu = integral Delta a^mu m_eff d tau"
    ; driveThreshold = "B_crit = Delta E_369 / |<v_perp,V_drive v_0>| per declared drive normalization"
    ; decoherenceGate = "lockRate > decoherenceRate and driveFrequency << Delta omega_369"
    ; SIConversion = "T in seconds, y_phi dimensionless, Delta a in m s^-2, Delta P in kg m s^-1"
    }

record ExperimentInstantiationGate : Set where
  field
    protocol : Protocol.Phase11ProtocolGate
    equations : ExperimentEquations
    inputs : ExperimentalInputs
    requiredInputCount : String
    allInputsSupplied : Bool
    allInputsSuppliedIsFalse : allInputsSupplied ≡ false
    numericalRunAvailable : Bool
    numericalRunAvailableIsFalse : numericalRunAvailable ≡ false
    exactRemainingInputs : List String

open ExperimentInstantiationGate public

canonicalExperimentInstantiationGate : ExperimentInstantiationGate
canonicalExperimentInstantiationGate =
  record
    { protocol = Protocol.canonicalPhase11ProtocolGate
    ; equations = canonicalExperimentEquations
    ; inputs =
        record
          { kappa = "UNSUPPLIED"
          ; Phi = "UNSUPPLIED"
          ; omega0 = "UNSUPPLIED"
          ; Rphase = "UNSUPPLIED"
          ; interrogationTime = "UNSUPPLIED"
          ; driveFrequency = "UNSUPPLIED"
          ; spectralGap = "UNSUPPLIED"
          ; driveMatrixElement = "UNSUPPLIED"
          ; carrierMass = "UNSUPPLIED"
          ; geometry = "UNSUPPLIED"
          ; temperature = "UNSUPPLIED"
          ; decoherenceRate = "UNSUPPLIED"
          ; lockBandwidth = "UNSUPPLIED"
          ; uncertaintyModel = "UNSUPPLIED"
          }
    ; requiredInputCount = "14 authoritative inputs"
    ; allInputsSupplied = false
    ; allInputsSuppliedIsFalse = refl
    ; numericalRunAvailable = false
    ; numericalRunAvailableIsFalse = refl
    ; exactRemainingInputs =
        "measured or authoritative kappa and Phi"
        ∷ "selected R_phase geometry and drive normalization"
        ∷ "Delta omega_369 and drive matrix element"
        ∷ "matched clock/interrogation and lock parameters"
        ∷ "mass, temperature, decoherence, and uncertainty model"
        ∷ []
    }
