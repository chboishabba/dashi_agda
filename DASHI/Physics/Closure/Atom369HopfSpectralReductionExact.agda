module DASHI.Physics.Closure.Atom369HopfSpectralReductionExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.String using (String)
open import Data.List.Base using (List; _∷_; [])

import DASHI.Foundations.Base369Ternary27HypervoxelFabricGeometryExact as Base369
import DASHI.Algebra.Quantum.QutritWeyl as Weyl
import DASHI.Physics.Closure.Atom369HopfActionDischargeExact as Discharge

------------------------------------------------------------------------
-- Phase 10: continuum-to-discrete 369 spectral reduction.
--
-- The finite 27-state geometry and QutritWeyl phase carrier are existing
-- owners.  This module adds the missing same-object spectral projection
-- contract; it does not conflate the 27-cube spectrum with a circle
-- spectrum without an explicit intertwiner.
------------------------------------------------------------------------

record ContinuousFibreOperator : Set where
  field
    domain : String
    operator : String
    boundaryCondition : String
    modeBasis : String
    eigenvalueLaw : String
    properTimeFrequencyLaw : String
    selfAdjointTarget : Bool
    selfAdjointTargetIsTrue : selfAdjointTarget ≡ true

open ContinuousFibreOperator public

canonicalContinuousFibreOperator : ContinuousFibreOperator
canonicalContinuousFibreOperator =
  record
    { domain = "Hopf fibre S1 with theta identified modulo 2 pi"
    ; operator = "L_Hopf = -Phi^-2 D_theta^2 + V_369(Phi)"
    ; boundaryCondition = "periodic phase section with declared holonomy sector"
    ; modeBasis = "exp(i n theta), n in Z, after connection-covariant derivative is fixed"
    ; eigenvalueLaw = "lambda_n = n^2/Phi^2 + V_369(Phi) in the constant-modulus sector"
    ; properTimeFrequencyLaw = "omega_n = c sqrt(lambda_n - lambda_ground) on the selected phase branch"
    ; selfAdjointTarget = true
    ; selfAdjointTargetIsTrue = refl
    }

record Finite369Projection : Set where
  field
    sourceGeometry : String
    qutritSource : String
    stateCount : Nat
    stateCountIs27 : stateCount ≡ 27
    configurationFactorisation : String
    projectionMap : String
    intertwinerTarget : String
    gapDefinition : String
    criticalDriveDefinition : String

open Finite369Projection public

canonicalFinite369Projection : Finite369Projection
canonicalFinite369Projection =
  record
    { sourceGeometry = "DASHI.Foundations.Base369Ternary27HypervoxelFabricGeometryExact"
    ; qutritSource = "DASHI.Algebra.Quantum.QutritWeyl"
    ; stateCount = 27
    ; stateCountIs27 = refl
    ; configurationFactorisation = "27 = 3^3"
    ; projectionMap = "P_369 : H_continuous -> H_27, with P_369^2 = P_369"
    ; intertwinerTarget = "P_369 L_Hopf = H_369 P_369 on the admissible carrier domain"
    ; gapDefinition = "Delta omega_369 = omega_1 - omega_0, with omega_j from the same projected operator"
    ; criticalDriveDefinition = "B_crit is the smallest drive for which coupling to the complement reaches Delta omega_369"
    }

record SpectralReductionGate : Set where
  field
    continuous : ContinuousFibreOperator
    finite : Finite369Projection
    holonomySectorFixed : Bool
    holonomySectorFixedIsTrue : holonomySectorFixed ≡ true
    sameObjectReduction : String
    noSpectrumConflation : String
    exactRemainingLemma : String
    promotion : Bool
    promotionIsFalse : promotion ≡ false
    boundary : List String

open SpectralReductionGate public

canonicalSpectralReductionGate : SpectralReductionGate
canonicalSpectralReductionGate =
  record
    { continuous = canonicalContinuousFibreOperator
    ; finite = canonicalFinite369Projection
    ; holonomySectorFixed = true
    ; holonomySectorFixedIsTrue = refl
    ; sameObjectReduction =
        "the finite carrier is a projected spectral sector of the same Hopf fibre action"
    ; noSpectrumConflation =
        "the existing ternary-cube Laplacian spectrum is not identified with S1 eigenvalues without P_369 and an intertwiner"
    ; exactRemainingLemma =
        "construct P_369 and prove the operator intertwining plus the measured 369 gap"
    ; promotion = false
    ; promotionIsFalse = refl
    ; boundary =
        "analytic gap value still requires Phi, V369, connection sector, and boundary data"
        ∷ "B_crit remains parameterised until the drive matrix element and gap are supplied"
        ∷ "no coherent spectroscopy result is fabricated"
        ∷ []
    }

record Phase10Deliverable : Set where
  field
    owner : String
    gate : SpectralReductionGate
    deliverables : List String

open Phase10Deliverable public

canonicalPhase10Deliverable : Phase10Deliverable
canonicalPhase10Deliverable =
  record
    { owner = "Atom369HopfSpectralReductionExact.agda"
    ; gate = canonicalSpectralReductionGate
    ; deliverables =
        "continuous Sturm-Liouville/Hopf operator"
        ∷ "27-state projection and QutritWeyl attachment"
        ∷ "operator-intertwining obligation"
        ∷ "Delta omega_369 and B_crit definitions"
        ∷ []
    }
