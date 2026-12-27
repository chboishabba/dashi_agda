module DASHI.Physics.Closure.Atom369HopfSIInstantiationExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String)

------------------------------------------------------------------------
-- Exact SI-derived calibration lane for the Atom369-Hopf action.
--
-- c, Delta-nu-Cs, and h are existing SI defining constants.  Phi and
-- m_eff below are derived model calibration values under the declared
-- angular-frequency and p_theta = hbar conventions.  They are not
-- asserted as measured atomic structure.
------------------------------------------------------------------------

record SIAnchor : Set where
  field
    speedOfLight_m_s : Nat
    cs133Frequency_Hz : Nat
    planckConstant : String
    speedOfLightIsExact : speedOfLight_m_s ≡ 299792458
    cs133FrequencyIsExact : cs133Frequency_Hz ≡ 9192631770
    sourceOwner : String

open SIAnchor public

canonicalSIAnchor : SIAnchor
canonicalSIAnchor =
  record
    { speedOfLight_m_s = 299792458
    ; cs133Frequency_Hz = 9192631770
    ; planckConstant = "6.62607015e-34 J s"
    ; speedOfLightIsExact = refl
    ; cs133FrequencyIsExact = refl
    ; sourceOwner =
        "DASHI.Physics.Closure.AtomicClockSISecondCalibrationBridge plus existing SI registry"
    }

record DerivedSIModelValues : Set where
  field
    angularFrequency : String
    fibreModulus : String
    fibreModulusApprox_m : String
    wavelengthApprox_m : String
    effectiveMass : String
    effectiveMassApprox_kg : String
    derivation : String
    interpretationBoundary : String

open DerivedSIModelValues public

canonicalDerivedSIModelValues : DerivedSIModelValues
canonicalDerivedSIModelValues =
  record
    { angularFrequency = "omega0 = 2 pi * 9192631770 s^-1"
    ; fibreModulus = "Phi = c / omega0 = 299792458 / (2 pi * 9192631770) m"
    ; fibreModulusApprox_m = "0.0051904017028161055 m"
    ; wavelengthApprox_m = "c / nu_Cs = 0.03261225571749406 m"
    ; effectiveMass = "m_eff = h * nu_Cs / c^2 when p_theta = hbar"
    ; effectiveMassApprox_kg = "6.777265312312068e-41 kg"
    ; derivation =
        "use omega0 = 2 pi nu_Cs, Phi = c/omega0, and m_eff c^2 = hbar omega0 = h nu_Cs"
    ; interpretationBoundary =
        "SI-derived model calibration only; Phi and m_eff are not measured Cs atomic-structure claims"
    }

record SIInstantiationSurface : Set where
  field
    anchor : SIAnchor
    derived : DerivedSIModelValues
    exactSIValuesAttached : Bool
    exactSIValuesAttachedIsTrue : exactSIValuesAttached ≡ true
    modelSpecificInputsStillRequired : Bool
    modelSpecificInputsStillRequiredIsTrue :
      modelSpecificInputsStillRequired ≡ true
    remainingInputs : String

open SIInstantiationSurface public

canonicalSIInstantiationSurface : SIInstantiationSurface
canonicalSIInstantiationSurface =
  record
    { anchor = canonicalSIAnchor
    ; derived = canonicalDerivedSIModelValues
    ; exactSIValuesAttached = true
    ; exactSIValuesAttachedIsTrue = refl
    ; modelSpecificInputsStillRequired = true
    ; modelSpecificInputsStillRequiredIsTrue = refl
    ; remainingInputs =
        "kappa, R_phase projection, drive matrix element, spectral gap, carrier platform mass, decoherence, lock bandwidth, and apparatus noise"
    }
