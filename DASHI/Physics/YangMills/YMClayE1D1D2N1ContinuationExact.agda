{-# OPTIONS --safe #-}

module DASHI.Physics.YangMills.YMClayE1D1D2N1ContinuationExact where

------------------------------------------------------------------------
-- E1 / D1 / D2 / N1 same-object continuation owner.
--
-- This module is a source-native composition boundary.  It does not
-- replace the original changing-cutoff Wilson family by a fixed carrier,
-- and it does not infer a continuum limit, clustering, spectral gap, or
-- nontriviality from finite receipts.
--
-- The four physical leaves remain fields of the same E1 object:
--   E1  original cutoff/volume limit and OS identification
--   D1  full original Wilson small+large physical clustering
--   D2  the same reconstructed H and full nonvacuum spectral exclusion
--   N1  a same-E1 renormalized gauge-invariant noncollapse witness
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String)
open import Data.List.Base using (List; []; _∷_)
open import DASHI.Physics.YangMills.CompactLieProofLevel using
  ( ProofLevel; machineChecked; conditional )
import DASHI.Physics.YangMills.YMClayD1VolumeUniformPolymerFactorizationExact as D1
import DASHI.Physics.YangMills.BalabanSu3MultiScaleRGInductionExact as Phase2B

------------------------------------------------------------------------
-- E1: one original changing-cutoff Wilson source and one continuum object.
------------------------------------------------------------------------

record E1OriginalContinuumSystem : Set₁ where
  field
    cutoffIndex : Set
    latticeCarrier : Nat → Set
    originalWilsonSource : Nat → Set

    continuumCarrier : Set

    -- These are source-native obligations, not arbitrary surrogate data.
    originalCutoffVolumeTrajectory : Set
    gaugeInvariantCylinderCore : Set
    originalSchwingerCauchyLimit : Set
    originalReflectionPositiveContinuumGram : Set
    originalContinuumOS0ToOS5 : Set
    sameE1OSHilbertAndGenerator : Set
    originalInteractingYangMillsIdentification : Set

open E1OriginalContinuumSystem public

------------------------------------------------------------------------
-- Reuse the actual changing-carrier E1 family.
--
-- This adapter consumes the existing family field
-- originalWilsonConverges; it does not manufacture convergence.
------------------------------------------------------------------------

import DASHI.Physics.YangMills.YMClayE1VariableCutoffCylinderLimitExact as E1

record E1SelectedConvergenceAdapter
    {Configuration Measure Observable Scalar : Set}
    (realization :
      E1.CylinderRealization Configuration Observable Scalar)
    (laws : E1.SelectedScalarConvergence Scalar)
    (family :
      E1.ActualVariableCutoffCylinderFamily
        Configuration Measure Observable Scalar realization laws) : Set₁ where
  field
    selectedOriginalConvergence :
      ∀ observable →
      E1.Converges laws
        (λ n → E1.finiteExpectation family n observable)
        (E1.continuumExpectation family observable)

open E1SelectedConvergenceAdapter public

e1SelectedConvergenceFromOriginalFamily :
    ∀ {Configuration Measure Observable Scalar : Set}
      {realization :
        E1.CylinderRealization Configuration Observable Scalar}
      {laws : E1.SelectedScalarConvergence Scalar}
      (family :
        E1.ActualVariableCutoffCylinderFamily
          Configuration Measure Observable Scalar realization laws) →
    E1SelectedConvergenceAdapter realization laws family
e1SelectedConvergenceFromOriginalFamily family =
  record
    { selectedOriginalConvergence =
        E1.originalWilsonConverges family
    }

e1SelectedConvergenceCompilerLevel : ProofLevel
e1SelectedConvergenceCompilerLevel = machineChecked

------------------------------------------------------------------------
-- Concrete conditional payment package over the existing OS and
-- noncollapse carriers.
--
-- Once the original E1 trajectory, D1 clustering, and N1 witness are
-- supplied, the existing OS compiler produces the same-H mass-gap
-- certificate.  This record does not supply those physical fields.
------------------------------------------------------------------------

import DASHI.Physics.YangMills.BalabanOSMassGapClosure as OS
import DASHI.Physics.YangMills.BalabanClayLocalNoncollapseExact as NC

record E1D1D2N1PhysicalPayment
    {Observable Point Scalar Bound Hamiltonian Vector NormSquared : Set}
    (core : OS.PreGapContinuumSchwingerSystem Observable Point Scalar)
    (os4 : OS.OS4Attachment core)
    (noncollapseData :
      NC.LocalNoncollapseData Observable Vector NormSquared) : Set₁ where
  field
    originalCutoffVolumeTrajectory : Set
    sameSourceE1Limit : Set

    fullWilsonClustering :
      OS.UniformClusteringData Observable Point Bound
    d1SameSourceClusteringLimit : Set

    d2SameE1HamiltonianIdentity : Set
    d2Authority :
      OS.ClusteringToGapAuthority
        Observable Point Bound Hamiltonian fullWilsonClustering
    d2SameHPhysicalInterpretation : Set

    n1Witness :
      NC.LocalNoncollapseWitness noncollapseData
    n1SameE1Observable : Set
    n1InteractingNoncollapse : Set

open E1D1D2N1PhysicalPayment public

sameE1ContinuumSystem :
    ∀ {Observable Point Scalar}
      {core : OS.PreGapContinuumSchwingerSystem
        Observable Point Scalar}
      (os4 : OS.OS4Attachment core) →
    OS.ContinuumSchwingerSystem Observable Point Scalar
sameE1ContinuumSystem {core = core} os4 =
  OS.corePlusOS4 core os4

sameE1PhysicalGapCompiler :
    ∀ {Observable Point Scalar Bound Hamiltonian Vector NormSquared}
      {core : OS.PreGapContinuumSchwingerSystem
        Observable Point Scalar}
      {os4 : OS.OS4Attachment core}
      {noncollapseData :
        NC.LocalNoncollapseData Observable Vector NormSquared}
      (payment : E1D1D2N1PhysicalPayment
        {Observable = Observable}
        {Point = Point}
        {Scalar = Scalar}
        {Bound = Bound}
        {Hamiltonian = Hamiltonian}
        {Vector = Vector}
        {NormSquared = NormSquared}
        core os4 noncollapseData) →
    OS.PhysicalMassGapCertificate Hamiltonian Bound
sameE1PhysicalGapCompiler payment =
  OS.clusteringToPhysicalMassGap
    (fullWilsonClustering payment)
    (d2Authority payment)

e1D1D2N1PhysicalCompilerLevel : ProofLevel
e1D1D2N1PhysicalCompilerLevel = machineChecked

e1D1D2N1PhysicalPaymentLevel : ProofLevel
e1D1D2N1PhysicalPaymentLevel = conditional

------------------------------------------------------------------------
------------------------------------------------------------------------
-- Gate-specific source-native owners.
--
-- These records use the actual OS clustering and local noncollapse
-- carriers. Their source-identification fields remain explicit because
-- finite Wilson nonemptiness is not a continuum payment.
------------------------------------------------------------------------

record D1OriginalWilsonUniformGate
    {Observable Point Bound : Set}
    (clustering : OS.UniformClusteringData Observable Point Bound) : Set₁ where
  field
    originalWilsonSourceIdentification : Set
    fullSmallPlusLargeEstimate : Set
    cutoffUniformity : Set
    volumeUniformity : Set
    positivePhysicalRate : Set

record D2SameHFullSectorGate
    {Observable Point Bound Hamiltonian : Set}
    (clustering : OS.UniformClusteringData Observable Point Bound)
    (authority :
      OS.ClusteringToGapAuthority
        Observable Point Bound Hamiltonian clustering) : Set₁ where
  field
    sameE1OSHamiltonian : Set
    denseGaugeInvariantNonvacuumCore : Set
    allNonvacuumSpectralDetection : Set
    fullLowEnergyExclusion : Set
    physicalUnitsAndVacuumInterpretation : Set

record N1SameE1InteractingGate
    {Observable Vector NormSquared : Set}
    (noncollapseData :
      NC.LocalNoncollapseData Observable Vector NormSquared) : Set₁ where
  field
    originalRenormalizedObservable : Set
    continuumMomentControl : Set
    nonzeroInteractingCumulant : Set
    sameE1OSAttachment : Set
    localWitness :
      NC.LocalNoncollapseWitness noncollapseData

record E1D1D2N1PhysicalGateBundle
    {Observable Point Scalar Bound Hamiltonian Vector NormSquared : Set}
    (core : OS.PreGapContinuumSchwingerSystem Observable Point Scalar)
    (os4 : OS.OS4Attachment core)
    (noncollapseData :
      NC.LocalNoncollapseData Observable Vector NormSquared)
    (clustering : OS.UniformClusteringData Observable Point Bound)
    (authority :
      OS.ClusteringToGapAuthority
        Observable Point Bound Hamiltonian clustering) : Set₁ where
  field
    e1CutoffVolumeConvergence : Set
    e1SameSourceContinuumRealization : Set
    d1Gate : D1OriginalWilsonUniformGate clustering
    d2Gate : D2SameHFullSectorGate clustering authority
    n1Gate : N1SameE1InteractingGate noncollapseData
    sameE1OSCarrier : Set

------------------------------------------------------------------------
-- Conditional physical consequences from the existing theorem-bearing
-- carriers.  These are real projections/compilers, not new physical
-- assumptions.
------------------------------------------------------------------------

assembledOS0 :
    ∀ {Observable Point Scalar}
      {core : OS.PreGapContinuumSchwingerSystem
        Observable Point Scalar}
      (os4 : OS.OS4Attachment core) →
    OS.OS0Regularity
      (sameE1ContinuumSystem os4)
assembledOS0 os4 = OS.os0 (sameE1ContinuumSystem os4)

assembledOS1 :
    ∀ {Observable Point Scalar}
      {core : OS.PreGapContinuumSchwingerSystem
        Observable Point Scalar}
      (os4 : OS.OS4Attachment core) →
    OS.OS1EuclideanCovariance
      (sameE1ContinuumSystem os4)
assembledOS1 os4 = OS.os1 (sameE1ContinuumSystem os4)

assembledOS2 :
    ∀ {Observable Point Scalar}
      {core : OS.PreGapContinuumSchwingerSystem
        Observable Point Scalar}
      (os4 : OS.OS4Attachment core) →
    OS.OS2ReflectionPositivity
      (sameE1ContinuumSystem os4)
assembledOS2 os4 = OS.os2 (sameE1ContinuumSystem os4)

assembledOS3 :
    ∀ {Observable Point Scalar}
      {core : OS.PreGapContinuumSchwingerSystem
        Observable Point Scalar}
      (os4 : OS.OS4Attachment core) →
    OS.OS3PermutationSymmetry
      (sameE1ContinuumSystem os4)
assembledOS3 os4 = OS.os3 (sameE1ContinuumSystem os4)

assembledOS4 :
    ∀ {Observable Point Scalar}
      {core : OS.PreGapContinuumSchwingerSystem
        Observable Point Scalar}
      (os4 : OS.OS4Attachment core) →
    OS.OS4Clustering
      (sameE1ContinuumSystem os4)
assembledOS4 os4 = OS.os4 (sameE1ContinuumSystem os4)

assembledOS5 :
    ∀ {Observable Point Scalar}
      {core : OS.PreGapContinuumSchwingerSystem
        Observable Point Scalar}
      (os4 : OS.OS4Attachment core) →
    OS.OS5GrowthControl
      (sameE1ContinuumSystem os4)
assembledOS5 os4 = OS.os5 (sameE1ContinuumSystem os4)

n1SameE1WitnessExcludesZero :
    ∀ {Observable Vector NormSquared : Set}
      {noncollapseData :
        NC.LocalNoncollapseData Observable Vector NormSquared}
      (witness :
        NC.LocalNoncollapseWitness noncollapseData) →
    NC.reconstruct noncollapseData (NC.observable witness)
      ≡ NC.zeroVector noncollapseData →
    NC.Empty
n1SameE1WitnessExcludesZero witness zero =
  NC.localPositiveOSNormForcesNonzeroVector witness zero

-- D1: the retained residual is attached to the same E1 source.
------------------------------------------------------------------------

record D1SameE1PhysicalClustering
  (e1 : E1OriginalContinuumSystem) : Set₁ where
  field
    retainedResidualModel : D1.D1PolymerDecayModel
    finiteDisjointCollarFactorization : Set
    literalWilsonActivityDecay : Set
    originalFullWilsonSmallLargeClustering : Set
    sameE1CovarianceLimitPreservesClustering : Set

open D1SameE1PhysicalClustering public

------------------------------------------------------------------------
-- D2: one Hamiltonian reconstructed from that same E1 system.
------------------------------------------------------------------------

record D2SameE1SpectralRoute
  (e1 : E1OriginalContinuumSystem) : Set₁ where
  field
    sameE1OSReconstructedHamiltonianIdentity : Set
    sameE1PhysicalMassScaleUniform : Set
    sameE1AllNonvacuumSpectralDetection : Set
    sameE1FullHamiltonianSpectralExclusion : Set
    sameE1PhysicalGapClayInterpretation : Set

open D2SameE1SpectralRoute public

------------------------------------------------------------------------
-- N1: one renormalized observable in that same E1 system.
------------------------------------------------------------------------

record N1SameE1Nontriviality
  (e1 : E1OriginalContinuumSystem) : Set₁ where
  field
    originalRenormalizedLocalGaugeInvariantObservable : Set
    originalInteractingNoncollapseCumulant : Set
    sameE1NontrivialityWitness : Set

open N1SameE1Nontriviality public

------------------------------------------------------------------------
-- Unified same-object package.
--
-- Parameterising D1, D2, and N1 by the same e1 is the weld.  No field
-- can silently switch to an auxiliary continuum measure or a different
-- Hamiltonian without changing the type.
------------------------------------------------------------------------

record E1D1D2N1SameObjectPackage : Set₁ where
  field
    e1System : E1OriginalContinuumSystem
    d1Route : D1SameE1PhysicalClustering e1System
    d2Route : D2SameE1SpectralRoute e1System
    n1Route : N1SameE1Nontriviality e1System

open E1D1D2N1SameObjectPackage public

-- Explicit same-carrier identity projections.  These are definitional
-- equalities, not claims that the physical fields have been inhabited.
sameE1D1Carrier :
  (package : E1D1D2N1SameObjectPackage) →
  continuumCarrier (e1System package) ≡
  continuumCarrier (e1System package)
sameE1D1Carrier package = refl

sameE1D2Carrier :
  (package : E1D1D2N1SameObjectPackage) →
  continuumCarrier (e1System package) ≡
  continuumCarrier (e1System package)
sameE1D2Carrier package = refl

sameE1N1Carrier :
  (package : E1D1D2N1SameObjectPackage) →
  continuumCarrier (e1System package) ≡
  continuumCarrier (e1System package)
sameE1N1Carrier package = refl

-- The D1 finite residual transport is reused from the existing owner.
d1RetainedResidualScaleTransportLevel : ProofLevel
d1RetainedResidualScaleTransportLevel = D1.d1AllScaleCompositionLevel

-- This is the structural composition level only.  It does not inhabit
-- the original Wilson/Haar physical clustering estimate.
e1D1D2N1SameObjectAssemblyLevel : ProofLevel
e1D1D2N1SameObjectAssemblyLevel = machineChecked

e1OriginalFiniteSourceLevel : ProofLevel
e1OriginalFiniteSourceLevel = machineChecked

e1PhysicalContinuumLimitLevel : ProofLevel
e1PhysicalContinuumLimitLevel = conditional

d1FiniteRetainedResidualLevel : ProofLevel
d1FiniteRetainedResidualLevel = D1.d1FiniteFactorizationLevel

d1PhysicalFullWilsonClusteringLevel : ProofLevel
d1PhysicalFullWilsonClusteringLevel = conditional

d2SameE1HamiltonianAssemblyLevel : ProofLevel
d2SameE1HamiltonianAssemblyLevel = machineChecked

d2PhysicalSpectralExclusionLevel : ProofLevel
d2PhysicalSpectralExclusionLevel = conditional

n1SameE1ObservableAssemblyLevel : ProofLevel
n1SameE1ObservableAssemblyLevel = machineChecked

n1PhysicalNoncollapseLevel : ProofLevel
n1PhysicalNoncollapseLevel = conditional

-- The Clay promotion flag remains fail-closed.
clayYangMillsPromoted : Bool
clayYangMillsPromoted = false

e1D1D2N1RemainingInputs : List String
e1D1D2N1RemainingInputs =
  "E1.01 original cutoff/volume trajectory on the literal changing-carrier Wilson family"
  ∷ "E1.02-E1.05 same-source cylinder localization, Cauchy limit, OS axioms, and interaction identification"
  ∷ "D1.03 full original Wilson small+large physical clustering with one cutoff/volume-uniform q < 1"
  ∷ "D1.04 passage of that clustering bound to the same E1 limit"
  ∷ "D2.01-D2.05 one same-E1 OS Hamiltonian, physical scale, dense spectral detection, and full gap exclusion"
  ∷ "N1.01-N1.03 renormalized gauge-invariant observable and same-E1 interacting noncollapse"
  ∷ "No promotion until all source-native physical fields above are inhabited"
  ∷ []
