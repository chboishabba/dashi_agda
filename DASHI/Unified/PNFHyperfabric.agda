module DASHI.Unified.PNFHyperfabric where

open import Agda.Builtin.Bool using (false)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Empty using (⊥)
open import Data.List.Base using (List; _∷_; [])

import DASHI.Interop.PNFHyperfabric369 as Hyperfabric
import DASHI.Interop.SensibLawResidualLattice as Residual
import DASHI.Interop.UnifiedMathLanguageAssertedProofs as Asserted
import DASHI.Interop.UnifiedMathLanguageSpine as Unified
import DASHI.Unified.InvariantSpine as Spine
import DASHI.Unified.BalabanIbrahimParetoSnowballTOEExact as ParetoSnowballTOE
import DASHI.Cognition.PNF.SetwiseGroupedFibreProjectionExact as DeltaProjection
import DASHI.Cognition.PNF.AffectedBoundaryLocalReductionExact as LocalReduction
import DASHI.Cognition.PNF.SentenceAnaphorSetwiseProjectionExact as Anaphor
import DASHI.Cognition.PNF.RelationDeltaReconciliationExact as RelationDeltaExact
import DASHI.Cognition.PNF.RelationDeltaReconciliationRegression as RelationDelta
import DASHI.Interop.IntrospectiveProofLoopExact as Introspective

pnfHyperfabricSurface : Hyperfabric.PNFHyperfabric369Surface
pnfHyperfabricSurface =
  Hyperfabric.canonicalPNFHyperfabric369Surface

pnfHyperfabricObject : Spine.UnifiedObjectInvariant
pnfHyperfabricObject =
  Spine.unifiedObjectInvariant
    "pnf-hyperfabric-369-parent"
    Unified.legalPnfItirLane
    "PNF 369 hyperfabric observations"
    "PNF/dialectic/tri-truth/document-time -> hyperfabric object"
    Unified.hyperfabricCarrier
    (Hyperfabric.objectRoleVector Hyperfabric.universalMathLanguageHyperfabric)
    Residual.exact
    Asserted.internalDefinitionalProof
    Spine.stronglyInvariant
    (Spine.softJProjection "PNF hyperfabric tracks SSP/Monster carriers without literal modular-j authority")
    (Spine.softFormalProjectionBundle "PNF hyperfabric inherits Hecke/Bott/Kolmogorov/category projections as carrier structure")

canonicalPNFHyperfabricObjects : List Spine.UnifiedObjectInvariant
canonicalPNFHyperfabricObjects =
  pnfHyperfabricObject ∷ []

pnfHyperfabricJPromotionBlocked :
  Spine.objectExternalJPromotion pnfHyperfabricObject ≡ false
pnfHyperfabricJPromotionBlocked =
  refl

------------------------------------------------------------------------
-- CONTEXTUAL-SEMANTIC-FRACTRAN-TOE-MAXCUT
-- Contextual semantic FRACTRAN / SSSP max-cut normalization.
-- The theorem owner remains DASHI.Unified.ContextualSemanticFractranTOEMaxCutExact.
------------------------------------------------------------------------

import DASHI.Unified.ContextualSemanticFractranTOEMaxCutExact as ContextualTOE

pnfContextualSemanticFractranMaxCutReceipt :
  ContextualTOE.ContextualSemanticFractranTOEMaxCutReceipt
pnfContextualSemanticFractranMaxCutReceipt =
  ContextualTOE.canonicalContextualSemanticFractranTOEMaxCutReceipt

pnfContextualSemanticFractranZKPFrame :
  ParetoSnowballTOE.TOEZKPFrame
pnfContextualSemanticFractranZKPFrame =
  ContextualTOE.canonicalContextualSemanticFractranTOEZKPFrame

------------------------------------------------------------------------
-- Executable time-indexed section / inverse-limit history.
------------------------------------------------------------------------

import DASHI.ComputerScience.HyperfabricUniversalHistoryExact as Computation
import DASHI.Foundations.StratifiedResolutionTowerExact as HistoryTower

pnfInfiniteGrowthHistory :
  HistoryTower.InverseLimitPoint Computation.Growth.H.prefixTower
pnfInfiniteGrowthHistory = Computation.Growth.whole (Computation.cfg 0 0 0)

pnfInfiniteGrowthHistoryLive :
  Computation.Growth.LiveEnclosure (Computation.cfg 0 0 0)
pnfInfiniteGrowthHistoryLive = Computation.growthWholeLive

import DASHI.ComputerScience.HyperfabricGuardedStalkComputationExact as GuardedComputation

pnfSpatialGrowthHistory :
  HistoryTower.InverseLimitPoint GuardedComputation.Growth.S.H.prefixTower
pnfSpatialGrowthHistory =
  GuardedComputation.Growth.S.whole (Computation.cfg 0 0 0)

pnfSpatialGrowthHistoryLive :
  GuardedComputation.Growth.S.LiveEnclosure (Computation.cfg 0 0 0)
pnfSpatialGrowthHistoryLive = GuardedComputation.growthLive

import DASHI.ComputerScience.HyperfabricCM2UniversalityAdapterExact as CM2

pnfCM2SpatialSimulation :
  (p : CM2.CM2Program) (s : Computation.Config) →
  GuardedComputation.spatialStep (CM2.compile p) s ≡ CM2.cm2Step p s
pnfCM2SpatialSimulation = CM2.geometryCorrect

import DASHI.ComputerScience.HyperfabricNetworkCertificateExamplesExact as DecisionExamples

pnfInfiniteGrowthTargetExcluded :
  (n : Nat) → DecisionExamples.Growth.Fine.Avoids
    DecisionExamples.Growth.FineTarget n
pnfInfiniteGrowthTargetExcluded = DecisionExamples.growthExcluded


------------------------------------------------------------------------
-- Native balanced signed-radix computational universality routes.
------------------------------------------------------------------------
import DASHI.ComputerScience.HyperfabricBalancedExecutionExact as BalancedExec
import DASHI.ComputerScience.HyperfabricBalancedTapeUniversalityExact as BalancedTM

pnfBalancedFiniteTableSimulator : BalancedTM.FiniteTableSimulation
pnfBalancedFiniteTableSimulator = BalancedTM.canonicalFiniteTableSimulation

pnfBalancedCM2History :
  (p : CM2.CM2Program) (s : Computation.Config) (n : Nat) →
  BalancedExec.mapMaybe BalancedExec.decode
    (BalancedExec.Simulation.Native.at p (BalancedExec.encode s) n)
  ≡ BalancedExec.Simulation.Source.at p s n
pnfBalancedCM2History = BalancedExec.Simulation.allTimeDecoded


import DASHI.ComputerScience.HyperfabricFractranCompilerExact as Fractran

pnfFractranCM2Boundary :
  (p : CM2.CM2Program) (s : Computation.Config) (n : Nat) →
  Fractran.Simulation.decodeMaybe
    (Fractran.Simulation.Micro.at p (Fractran.encode s)
      (Fractran.Simulation.double p n))
  ≡ Fractran.Simulation.Source.at p s n
pnfFractranCM2Boundary = Fractran.Simulation.decodedBoundary


------------------------------------------------------------------------
-- Concrete integer FRACTRAN universality, not an assumed arithmetic seam.
------------------------------------------------------------------------
import Agda.Builtin.Maybe as Maybe
import DASHI.ComputerScience.HyperfabricFreshPrimeAtlasExact as PrimeAtlas
import DASHI.ComputerScience.HyperfabricFractranPrimeArithmeticExact as PrimeArithmetic
import DASHI.ComputerScience.HyperfabricFractranTraceExact as FractranTrace

pnfCertifiedControlPrimeAtlas : PrimeAtlas.CertifiedControlAtlas
pnfCertifiedControlPrimeAtlas = PrimeAtlas.canonicalControlAtlas

module PNFIntegerFractran (p : CM2.CM2Program) where
  module Exact = PrimeArithmetic.CM2 p
  boundary :
    (s : Computation.Config) (n : Nat) →
    Exact.W.Integer.at (Exact.rawEncode s) (Fractran.Simulation.double p n)
    ≡ BalancedExec.mapMaybe Exact.rawEncode (Fractran.Simulation.Source.at p s n)
  boundary = Exact.boundary

module PNFFractranTrace (p : Computation.Program) where
  open FractranTrace.MicroHistory p public

import DASHI.ComputerScience.HyperfabricCFGNetworkWeldExact as CFGNetwork
import DASHI.ComputerScience.HyperfabricTypedStateTransportExact as TypedTransport

module PNFCFGNetwork (p : Computation.Program) where
  open CFGNetwork.CFG p public

module PNFTypedTransport (advance : TypedTransport.State → Maybe.Maybe TypedTransport.State) where
  open TypedTransport.Transport advance public

import DASHI.ComputerScience.HyperfabricGraphCopyWrapExact as GraphCopyWrap

module PNFGraphCopyWrap where
  open GraphCopyWrap public

------------------------------------------------------------------------
-- SensibLaw delta-fed PNF execution surface.
--
-- The unified layer is a consumer.  The theorem owners remain in
-- DASHI.Cognition.PNF.
------------------------------------------------------------------------

PNFAnaphorSurfaceIdentityPromotion : Set
PNFAnaphorSurfaceIdentityPromotion =
  Anaphor.SurfaceSpellingIsWitnessIdentity

PNFAnaphorCandidateResolutionPromotion : Set
PNFAnaphorCandidateResolutionPromotion =
  Anaphor.CandidateEvidenceResolvesProjectedAnaphor

PNFAnaphorRecursiveSelfUpdate : Set
PNFAnaphorRecursiveSelfUpdate =
  Anaphor.SetwiseProjectionRequiresRecursiveDemandUpdate

PNFAnaphorProceduralProjectionClaim : Set
PNFAnaphorProceduralProjectionClaim =
  Anaphor.ProceduralPerOccurrenceProjectionIsSetBased

pnfAnaphorSurfaceIdentityPromotionImpossible :
  PNFAnaphorSurfaceIdentityPromotion → ⊥
pnfAnaphorSurfaceIdentityPromotionImpossible =
  Anaphor.surfaceSpellingIsNotWitnessIdentity

pnfAnaphorCandidateResolutionPromotionImpossible :
  PNFAnaphorCandidateResolutionPromotion → ⊥
pnfAnaphorCandidateResolutionPromotionImpossible =
  Anaphor.candidateEvidenceCannotResolveProjection

pnfAnaphorRecursiveSelfUpdateImpossible :
  PNFAnaphorRecursiveSelfUpdate → ⊥
pnfAnaphorRecursiveSelfUpdateImpossible =
  Anaphor.setwiseProjectionNeedsNoRecursiveDemandRewrite

pnfAnaphorProceduralProjectionCannotClaimSetBased :
  PNFAnaphorProceduralProjectionClaim → ⊥
pnfAnaphorProceduralProjectionCannotClaimSetBased =
  Anaphor.perOccurrenceProceduralProjectionIsNotSetBased

------------------------------------------------------------------------
-- SensibLaw relation-delta authority routing.
--
-- The unified surface consumes the golden PNF reconciliation theorem. It does
-- not become an independent candidate mutation authority.
------------------------------------------------------------------------

unifiedCandidateRelationOwnerRouting :
  RelationDeltaExact.RelationDeltaOwnerRouting
unifiedCandidateRelationOwnerRouting =
  RelationDelta.singleCandidateRelationOwner


unifiedCandidateRelationExecutionBoundary :
  RelationDeltaExact.RelationDeltaAuthorityBoundary
unifiedCandidateRelationExecutionBoundary =
  RelationDelta.candidateRelationExecutionBoundary


unifiedCandidateRelationZKPFrame : Introspective.ZKPFrame
unifiedCandidateRelationZKPFrame =
  RelationDelta.candidateRelationZKPFrame

import DASHI.ComputerScience.HyperfabricCryptidsMachineWeldExact as Cryptids

module PNFGoldbach21 = Cryptids.Goldbach
module PNFRiemann95 = Cryptids.Riemann

import DASHI.ComputerScience.HyperfabricCryptidsArithmeticExact as CryptidsArithmetic

module PNFCryptidsArithmetic where
  open CryptidsArithmetic public

import DASHI.ComputerScience.HyperfabricCryptidsRangeCertificateExact as CryptidsRange

module PNFCryptidsRange where
  open CryptidsRange public

import DASHI.ComputerScience.HyperfabricCryptidsAggregateAuthorityExact as CryptidsAggregate

module PNFCryptidsAggregate where
  open CryptidsAggregate public

import DASHI.Arithmetic.GoldbachSignedCRTMomentDebtExact as GoldbachMomentDebt

module PNFGoldbachMomentDebt where
  open GoldbachMomentDebt public

import DASHI.Arithmetic.GoldbachAdaptiveSignedDebtExact as GoldbachAdaptiveDebt

module PNFGoldbachAdaptiveDebt where
  open GoldbachAdaptiveDebt public

-- Bounded branching reachability uses the existing relational path owner;
-- no ordinary linear-space claim or external theorem admission.
import DASHI.ComputerScience.HyperfabricBoundedMidpointReachabilityExact as BoundedMidpoint
module PNFBoundedMidpointReachability = BoundedMidpoint

import DASHI.Arithmetic.GoldbachPrimeSupportCapacityExact as GoldbachCapacity

module PNFGoldbachCapacity where
  open GoldbachCapacity public

import DASHI.ComputerScience.HyperfabricContinuationDecisionExact as ContinuationDecision
module PNFContinuationDecision = ContinuationDecision

import DASHI.ComputerScience.HyperfabricRepeatingMacroCertificateExact as RepeatingMacro
module PNFRepeatingMacroCertificate = RepeatingMacro

import DASHI.ComputerScience.HyperfabricObservationPeelingExact as ObservationPeeling
module PNFObservationPeeling = ObservationPeeling

import DASHI.ComputerScience.HyperfabricFinitePeelingExact as FinitePeeling
module PNFFinitePeeling = FinitePeeling

import DASHI.ComputerScience.HyperfabricPeelingStallExact as PeelingStall
module PNFPeelingStall = PeelingStall

import DASHI.ComputerScience.HyperfabricMacroPeelingExact as MacroPeeling
module PNFMacroPeeling = MacroPeeling
