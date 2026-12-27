module DASHI.Physics.Closure.Atom369HopfSpectralIntertwinerExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String)
open import Data.List.Base using (List; _∷_; [])

import DASHI.Physics.Closure.Atom369HopfSpectralReductionExact as Reduction
import DASHI.Moonshine.Base369Ternary27SpectralSymmetryIrrepBridgeExact as ExistingSpectral
import DASHI.Moonshine.Base369Ternary27CharacterAdjacencyEquivarianceExact as ExistingCharacter
import DASHI.Moonshine.Base369Ternary27PathCubeSpectralBandsExact as ExistingBands

------------------------------------------------------------------------
-- Existing spectral-intertwiner reuse for Atom369-Hopf.
--
-- The repository already owns the finite C3^3 / 27-sector spectral,
-- character, adjacency-equivariance, and path-cube surfaces.  This module
-- attaches those owners to Atom369.  It does not relabel them as an
-- S1 continuum theorem.
------------------------------------------------------------------------

record Existing369SpectralWeld : Set where
  field
    spectralOwner : String
    characterOwner : String
    adjacencyOwner : String
    pathBandOwner : String
    finiteCarrier : String
    finiteStateCount : Nat
    finiteStateCountIs27 : finiteStateCount ≡ 27
    finiteIntertwinerReused : Bool
    finiteIntertwinerReusedIsTrue : finiteIntertwinerReused ≡ true
    attributionBoundary : String

open Existing369SpectralWeld public

canonicalExisting369SpectralWeld : Existing369SpectralWeld
canonicalExisting369SpectralWeld =
  record
    { spectralOwner =
        "DASHI.Moonshine.Base369Ternary27SpectralSymmetryIrrepBridgeExact"
    ; characterOwner =
        "DASHI.Moonshine.Base369Ternary27CharacterAdjacencyEquivarianceExact"
    ; adjacencyOwner =
        "DASHI.Moonshine.Base369Ternary27SignedSymmetryMonsterIntertwinerExact"
    ; pathBandOwner =
        "DASHI.Moonshine.Base369Ternary27PathCubeSpectralBandsExact"
    ; finiteCarrier = "C3 tensor C3 tensor C3 = 27 finite carrier sectors"
    ; finiteStateCount = 27
    ; finiteStateCountIs27 = refl
    ; finiteIntertwinerReused = true
    ; finiteIntertwinerReusedIsTrue = refl
    ; attributionBoundary =
        "finite C3^3 spectral/character transport is reused; no C3^3 = Z/27 or S1 identification is asserted"
    }

record Atom369ContinuumAttachment : Set where
  field
    continuousDomain : String
    continuousOperator : String
    finiteProjection : String
    finiteInclusion : String
    finiteIntertwiningEquation : String
    finiteGapFormula : String
    criticalDriveFormula : String
    continuumToFiniteProjection : String
    continuumProjectionInhabited : Bool
    continuumProjectionInhabitedIsFalse :
      continuumProjectionInhabited ≡ false
    exactRemainingLemma : String

open Atom369ContinuumAttachment public

canonicalAtom369ContinuumAttachment : Atom369ContinuumAttachment
canonicalAtom369ContinuumAttachment =
  record
    { continuousDomain = "L2(S1_Hopf, dtheta) in a declared holonomy sector"
    ; continuousOperator = "L_Hopf = -Phi^-2 D_theta^2 + V369(Phi)"
    ; finiteProjection = "P_369 : H_cont -> H_27"
    ; finiteInclusion = "I_369 : H_27 -> H_cont"
    ; finiteIntertwiningEquation = "P_369 L_Hopf = H_369 P_369"
    ; finiteGapFormula = "Delta omega_369 = omega_1 - omega_0"
    ; criticalDriveFormula =
        "B_crit is set by the first drive matrix element that reaches Delta E_369"
    ; continuumToFiniteProjection =
        "the finite C3^3 projection is owned; the physical S1 Galerkin realization is a separate attachment"
    ; continuumProjectionInhabited = false
    ; continuumProjectionInhabitedIsFalse = refl
    ; exactRemainingLemma =
        "supply an explicit S1 operator, domain, boundary condition, and unitary Galerkin map whose projected action equals the reused finite H_369"
    }

record Phase10MaxCutDeliverable : Set where
  field
    existingFiniteWeld : Existing369SpectralWeld
    continuumAttachment : Atom369ContinuumAttachment
    finiteSpectralSurfaceClosed : Bool
    finiteSpectralSurfaceClosedIsTrue : finiteSpectralSurfaceClosed ≡ true
    physicalContinuumSurfaceClosed : Bool
    physicalContinuumSurfaceClosedIsFalse :
      physicalContinuumSurfaceClosed ≡ false
    exactRemainingLemmas : List String

open Phase10MaxCutDeliverable public

canonicalPhase10MaxCutDeliverable : Phase10MaxCutDeliverable
canonicalPhase10MaxCutDeliverable =
  record
    { existingFiniteWeld = canonicalExisting369SpectralWeld
    ; continuumAttachment = canonicalAtom369ContinuumAttachment
    ; finiteSpectralSurfaceClosed = true
    ; finiteSpectralSurfaceClosedIsTrue = refl
    ; physicalContinuumSurfaceClosed = false
    ; physicalContinuumSurfaceClosedIsFalse = refl
    ; exactRemainingLemmas =
        "reuse the existing finite spectral/character intertwiner owners"
        ∷ "construct the same-object S1 Galerkin map if a physical continuum realization is claimed"
        ∷ "evaluate Delta omega_369 and B_crit only after Phi, V369, and drive normalization are supplied"
        ∷ []
    }
