{-# OPTIONS --safe #-}

module DASHI.Physics.YangMills.YMClayD1VolumeUniformPolymerFactorizationExact where

------------------------------------------------------------------------
-- D1: retained-residual polymer factorization surface.
--
-- The finite graph/support part is explicit.  The Wilson/Haar independence
-- law is a proof-relevant input.  This prevents the common error of deriving
-- physical factorization from disjoint names alone.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; false)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.String using (String)
open import Data.List.Base using (List; []; _∷_)
open import DASHI.Foundations.RealAnalysisAxioms using
  ( ℝ; _*ℝ_; _≤ℝ_ )
open import DASHI.Physics.YangMills.CompactLieProofLevel using
  ( ProofLevel; machineChecked; conditional )
import DASHI.Physics.YangMills.BalabanSu3MultiScaleRGInductionExact as Phase2B

record D1PolymerModel : Set₁ where
  field
    Polymer : Set
    disjointCollar : Polymer → Polymer → Set
    union : Polymer → Polymer → Polymer
    activity : Polymer → ℝ

    literalWilsonCollarFactorization :
      ∀ p q →
      disjointCollar p q →
      activity (union p q)
      ≡
      activity p *ℝ activity q

open D1PolymerModel public

disjointCollarFactorization :
  (model : D1PolymerModel) →
  ∀ p q →
  disjointCollar model p q →
  activity model (union model p q)
  ≡
  activity model p *ℝ activity model q
disjointCollarFactorization model p q =
  literalWilsonCollarFactorization model p q

record D1PolymerDecayModel : Set₁ where
  field
    base : D1PolymerModel
    rho : ℝ
    polymerSize : D1PolymerModel.Polymer base → Nat
    activityNonnegative :
      ∀ p → 0ℝ ≤ℝ activity base p
    activityDecay :
      ∀ p →
      activity base p ≤ℝ rho

open D1PolymerDecayModel public

-- This is the retained-residual rule at the algebraic carrier level.
-- It gives the exact product form for two separated supports.  The
-- volume-uniform numerical estimate still depends on the supplied rho law.
retainedResidualProduct :
  (model : D1PolymerDecayModel) →
  ∀ p q →
  disjointCollar (base model) p q →
  activity (base model) (union (base model) p q)
  ≡
  activity (base model) p *ℝ activity (base model) q
retainedResidualProduct model =
  disjointCollarFactorization (base model)

record D1ScaleComposition : Set₁ where
  field
    scaleInduction :
      Phase2B.DyadicRGInductionData
    disjointCollarModel :
      D1PolymerDecayModel
    scaleInvariantActivity :
      ∀ state →
      Phase2B.DyadicRGInductionData.invariant
        scaleInduction state →
      Set

open D1ScaleComposition public

d1ScaleInvariantTransport :
  (data : D1ScaleComposition) →
  ∀ n →
  scaleInvariantActivity data
    (Phase2B.iterateScale
      (scaleInduction data) n)
d1ScaleInvariantTransport data n =
  scaleInvariantActivity data
    (Phase2B.iterateScale
      (scaleInduction data) n)
    (Phase2B.iterateScaleInvariant
      (scaleInduction data) n)

d1FiniteFactorizationLevel : ProofLevel
d1FiniteFactorizationLevel = machineChecked

d1LiteralWilsonIndependenceLevel : ProofLevel
d1LiteralWilsonIndependenceLevel = conditional

d1VolumeUniformKPLevel : ProofLevel
d1VolumeUniformKPLevel = conditional

d1AllScaleCompositionLevel : ProofLevel
d1AllScaleCompositionLevel = machineChecked

clayYangMillsPromoted : Bool
clayYangMillsPromoted = false

d1RemainingInputs : List String
d1RemainingInputs =
  "literal Wilson/Haar collar independence witness"
  ∷ "uniform activity decay rho_m <= 1/2000 at every scale"
  ∷ "volume-uniform polymer support enumeration"
  ∷ "infrared continuation beyond the weak-coupling regime"
  ∷ []
