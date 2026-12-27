module DASHI.Physics.Closure.Atom369HopfSpectralIntertwinerExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String)
open import Data.List.Base using (List; _∷_; [])

import DASHI.Physics.Closure.Atom369HopfSpectralReductionExact as Reduction
import DASHI.Foundations.Base369Ternary27HypervoxelFabricGeometryExact as Base369
import DASHI.Algebra.Quantum.QutritWeyl as Weyl

------------------------------------------------------------------------
-- Continuous-to-27-state intertwiner and gap ledger.
------------------------------------------------------------------------

record ProjectionData : Set where
  field
    continuousHilbertSpace : String
    finiteHilbertSpace : String
    projection : String
    inclusion : String
    idempotence : String
    stateCount : Nat
    stateCountIs27 : stateCount ≡ 27
    qutritFactorisation : String

open ProjectionData public

canonicalProjectionData : ProjectionData
canonicalProjectionData =
  record
    { continuousHilbertSpace = "H_cont = L2(S1_Hopf, dtheta) in a fixed holonomy sector"
    ; finiteHilbertSpace = "H_369 = span of the admissible 27 carrier states"
    ; projection = "P_369 : H_cont -> H_369"
    ; inclusion = "I_369 : H_369 -> H_cont"
    ; idempotence = "P_369 I_369 = id_H369 and I_369 P_369 is the selected spectral projector"
    ; stateCount = 27
    ; stateCountIs27 = refl
    ; qutritFactorisation = "H_369 ~= H_3 tensor H_3 tensor H_3"
    }

record IntertwinerData : Set where
  field
    continuousOperator : String
    finiteOperator : String
    intertwiningEquation : String
    adjointCompatibility : String
    eigenvectorTransport : String
    gap : String
    criticalDrive : String
    qutritCompatibility : String
    operatorEqualityAvailable : Bool
    operatorEqualityAvailableIsFalse :
      operatorEqualityAvailable ≡ false

open IntertwinerData public

canonicalIntertwinerData : IntertwinerData
canonicalIntertwinerData =
  record
    { continuousOperator = "L_Hopf = -Phi^-2 D_theta^2 + V369(Phi)"
    ; finiteOperator = "H_369 = P_369 L_Hopf I_369"
    ; intertwiningEquation = "P_369 L_Hopf = H_369 P_369 on Dom(L_Hopf)"
    ; adjointCompatibility = "P_369 is orthogonal in the declared fibre inner product"
    ; eigenvectorTransport = "L_Hopf v_j = lambda_j v_j implies H_369(P_369 v_j) = lambda_j(P_369 v_j)"
    ; gap = "Delta omega_369 = omega_1 - omega_0 = c (sqrt(lambda_1)-sqrt(lambda_0))"
    ; criticalDrive =
        "B_crit is the smallest drive with |<v_perp, V_drive v_0>| >= Delta E_369"
    ; qutritCompatibility = "P_369 commutes with the declared QutritWeyl C3 phase action"
    ; operatorEqualityAvailable = false
    ; operatorEqualityAvailableIsFalse = refl
    }

record ExistingFiniteSpectrumAttachment : Set where
  field
    geometryOwner : String
    geometryFact : String
    qutritOwner : String
    qutritFact : String
    cubeSpectrumBoundary : String
    noConflationWitness : String

open ExistingFiniteSpectrumAttachment public

canonicalExistingFiniteSpectrumAttachment : ExistingFiniteSpectrumAttachment
canonicalExistingFiniteSpectrumAttachment =
  record
    { geometryOwner = "DASHI.Foundations.Base369Ternary27HypervoxelFabricGeometryExact"
    ; geometryFact = "the carrier has exactly 27 states with 27 = 3^3"
    ; qutritOwner = "DASHI.Algebra.Quantum.QutritWeyl"
    ; qutritFact = "the finite C3/Weyl commutation certificate is exact"
    ; cubeSpectrumBoundary =
        "the existing ternary-cube Laplacian spectrum is a finite graph spectrum, not automatically the S1 spectrum"
    ; noConflationWitness =
        "only an inhabited P_369 intertwiner may identify the selected continuous eigenvalues with H_369"
    }

record Phase10MaxCutDeliverable : Set where
  field
    reduction : Reduction.SpectralReductionGate
    projectionData : ProjectionData
    intertwiner : IntertwinerData
    existingAttachment : ExistingFiniteSpectrumAttachment
    projectionImplemented : Bool
    projectionImplementedIsFalse : projectionImplemented ≡ false
    exactRemainingLemmas : List String

open Phase10MaxCutDeliverable public

canonicalPhase10MaxCutDeliverable : Phase10MaxCutDeliverable
canonicalPhase10MaxCutDeliverable =
  record
    { reduction = Reduction.canonicalSpectralReductionGate
    ; projectionData = canonicalProjectionData
    ; intertwiner = canonicalIntertwinerData
    ; existingAttachment = canonicalExistingFiniteSpectrumAttachment
    ; projectionImplemented = false
    ; projectionImplementedIsFalse = refl
    ; exactRemainingLemmas =
        "construct the 27-dimensional invariant subspace"
        ∷ "prove orthogonal projection and operator intertwining"
        ∷ "supply Phi and V369 to evaluate Delta omega_369"
        ∷ "supply the drive matrix element to evaluate B_crit"
        ∷ []
    }
