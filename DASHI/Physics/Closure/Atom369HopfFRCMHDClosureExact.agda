{-# OPTIONS --safe #-}
module DASHI.Physics.Closure.Atom369HopfFRCMHDClosureExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)

-- Adapter contract. Native MHD/Navier–Stokes/FRC owners remain authoritative.
record FRCMHDClosure : Set where
  field
    nativeMHDOwner : String
    twoFluidAction : String
    electronMomentum : String
    ionMomentum : String
    ordinaryForceLimit : String
    phaseCurlForce : String
    coherenceOrderParameter : String
    decoherenceFilter : String
    energyMomentumExchange : String
    ordinaryLimitVerified : Bool
    ordinaryLimitVerifiedIsFalse : ordinaryLimitVerified ≡ false
    sameRegimeTelemetry : Bool
    sameRegimeTelemetryIsFalse : sameRegimeTelemetry ≡ false
    reactorPromotion : Bool
    reactorPromotionIsFalse : reactorPromotion ≡ false

canonicalFRCMHDClosure : FRCMHDClosure
canonicalFRCMHDClosure = record
  { nativeMHDOwner = "existing MHD/Navier-Stokes, FRC, confinement and Greenwald owners"
  ; twoFluidAction = "P_alpha_mu = hbar*partial_mu theta_alpha + q_alpha*A_mu + p_theta*Gamma_phase_mu"
  ; electronMomentum = "m_e*n_e*u_e^nu*nabla_nu*u_e_mu = -grad_mu p_e + n_e*q_e*F_EM_mu_nu*u_e^nu + phase_e"
  ; ionMomentum = "m_i*n_i*u_i^nu*nabla_nu*u_i_mu = -grad_mu p_i + n_i*q_i*F_EM_mu_nu*u_i^nu + phase_i"
  ; ordinaryForceLimit = "R_phase = 0 or C_lock = 0 => pressure + rho_e*E + J cross B"
  ; phaseCurlForce = "f_phase = C_lock*n_alpha*p_theta*c*Phi*R_phase_mu_nu*u_alpha^nu"
  ; coherenceOrderParameter = "C_lock in [0,1], supplied by phase-lock model"
  ; decoherenceFilter = "C_lock -> 0 when collision/decoherence rate dominates lock drive"
  ; energyMomentumExchange = "receiver + plasma + field + boundary momentum flux = 0"
  ; ordinaryLimitVerified = false
  ; ordinaryLimitVerifiedIsFalse = refl
  ; sameRegimeTelemetry = false
  ; sameRegimeTelemetryIsFalse = refl
  ; reactorPromotion = false
  ; reactorPromotionIsFalse = refl
  }

record FRCMHDBoundary : Set where
  field
    standardMHDRecoveredWhenPhaseOff : Bool
    standardMHDRecoveredWhenPhaseOffIsTrue : standardMHDRecoveredWhenPhaseOff ≡ true
    hopfCouplingChangesLawsonByDefault : Bool
    hopfCouplingChangesLawsonByDefaultIsFalse : hopfCouplingChangesLawsonByDefault ≡ false
    energyMomentumClosureRequired : Bool
    energyMomentumClosureRequiredIsTrue : energyMomentumClosureRequired ≡ true

canonicalFRCMHDBoundary : FRCMHDBoundary
canonicalFRCMHDBoundary = record
  { standardMHDRecoveredWhenPhaseOff = true
  ; standardMHDRecoveredWhenPhaseOffIsTrue = refl
  ; hopfCouplingChangesLawsonByDefault = false
  ; hopfCouplingChangesLawsonByDefaultIsFalse = refl
  ; energyMomentumClosureRequired = true
  ; energyMomentumClosureRequiredIsTrue = refl
  }
