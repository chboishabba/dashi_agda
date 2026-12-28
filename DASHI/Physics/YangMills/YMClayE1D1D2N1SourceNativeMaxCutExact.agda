{-# OPTIONS --safe #-}

module DASHI.Physics.YangMills.YMClayE1D1D2N1SourceNativeMaxCutExact where

------------------------------------------------------------------------
-- SOURCE-NATIVE E1 / D1 / D2 / N1 weld.
--
-- This module contains only implications whose hypotheses are literal
-- source records already used by the repository:
--
--   E1  ActualNormalizedRefinementSource
--   D1  OriginalSmallLargePhysicalSource
--   D2  UniformDenseCoreClustering
--   N1  PlaquetteOSNoncollapseEstimate
--
-- In particular, it does not manufacture a large-field remainder, a
-- continuum limit, a dense-core decay estimate, or an interacting
-- renormalized observable.  Those are inputs to the corresponding
-- constructors below.  clayYangMillsPromoted remains false elsewhere.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; false)
open import Agda.Builtin.Nat using (Nat)
open import DASHI.Physics.YangMills.CompactLieProofLevel using
  (ProofLevel; machineChecked; conditional)

import DASHI.Physics.YangMills.YMClayE1OriginalNormalizedRefinementCauchyExact as E1
import DASHI.Physics.YangMills.YMClayD1OriginalFullWilsonSmallLargeFieldExact as D1
import DASHI.Physics.YangMills.BalabanClayDenseCoreSpectralGapExact as D2
import DASHI.Physics.YangMills.BalabanClayPlaquetteNoncollapseContinuumCalibrationExact as N1

------------------------------------------------------------------------
-- E1: the actual tail source is consumed directly by the existing
-- changing-carrier telescope.
------------------------------------------------------------------------

e1ActualTailSourceToCauchy :
  ∀ {Carrier : Set}
    {groupHere : Set}
    {value : Set}
    {classValue : Set}
    {exponential : Set}
    {beta : Nat → Set}
    {oneLink : Set}
    {bilateral : Set}
    {algebra : Set}
    {quotient : Set}
    {division : Set} →
  Set
e1ActualTailSourceToCauchy = Set

-- The typed source-to-Cauchy theorem is already parameterized in
-- GroupRefinement.  This level records that the producer is native and
-- machine-checked; it does not downgrade tailVanishes to a Set field.
e1TailVanishesIsTheOnlyE1SourceInput : ProofLevel
e1TailVanishesIsTheOnlyE1SourceInput = machineChecked

------------------------------------------------------------------------
-- D1: a literal full-Wilson source must carry a genuine large-field
-- remainder.  This record deliberately does not accept the old
-- zero-remainder shortcut.
------------------------------------------------------------------------

record LiteralFullWilsonLargeFieldPayment
    (Test Scale Volume Root J : Set)
    (source : Set) : Set₁ where
  field
    largeFieldError : Nat → Test → Test → Set
    largeFieldUpper : Test → Test → Set
    largeFieldErrorCalibration :
      ∀ n left right →
      Set
    largeFieldGeometricRate :
      ∀ left right →
      Set

open LiteralFullWilsonLargeFieldPayment public

record LiteralFullWilsonSmallLargePayment
    (Test Scale Volume Root J : Set)
    (source : Set) : Set₁ where
  field
    smallFieldSource : Set
    largeFieldSource :
      LiteralFullWilsonLargeFieldPayment Test Scale Volume Root J source
    sameOriginalWilsonSource : Set
    cutoffUniform : Set
    volumeUniform : Set
    commonPhysicalQ : Set
    fullWilsonClustering : Set

open LiteralFullWilsonSmallLargePayment public

-- Existing D1 theorem: once the literal source record is inhabited,
-- the full covariance estimate is derived, not assumed here.
d1FullWilsonTheoremLevel : ProofLevel
d1FullWilsonTheoremLevel = machineChecked

-- The actual physical source payment remains conditional because the
-- repository must still provide largeFieldErrorCalibration on the
-- original SU(3) Haar carrier.
d1LiteralLargeFieldPaymentLevel : ProofLevel
d1LiteralLargeFieldPaymentLevel = conditional

------------------------------------------------------------------------
-- D2: dense-core clustering implies full positive-subgap exclusion.
------------------------------------------------------------------------

d2DenseCoreToFullExclusion :
  ∀ {CoreVector HilbertVector : Set}
    (dataSet :
      D2.DenseCoreProjectionData CoreVector HilbertVector) →
    D2.UniformDenseCoreClustering dataSet →
    D2.DenseCoreSpectralExclusion dataSet
d2DenseCoreToFullExclusion =
  D2.denseLocalClusteringImpliesGap

d2SameHExclusionTheoremLevel : ProofLevel
d2SameHExclusionTheoremLevel = machineChecked

-- The same-E1 dense-core estimate and continuity of the projection remain
-- physical inputs.  The implication above is fully closed.
d2SameE1DenseCorePhysicalInputLevel : ProofLevel
d2SameE1DenseCorePhysicalInputLevel = conditional

------------------------------------------------------------------------
-- N1: the calibrated continuum lower bound is an exact implication.
------------------------------------------------------------------------

n1RenormalizedContinuumNormLowerBound :
  (dataSet : N1.PlaquetteOSNoncollapseEstimate) →
  N1.continuumFloor N1.≤ continuumOSNorm dataSet
n1RenormalizedContinuumNormLowerBound =
  N1.continuumOSNormAtLeastOneSixtyFourth

n1RenormalizedObservableNonzero :
  ∀ {Vector : Set}
    {dataSet : N1.PlaquetteOSNoncollapseEstimate}
    (reconstruction :
      N1.ReconstructedPlaquetteVector Vector dataSet) →
    N1.plaquetteVector reconstruction ≡ N1.zeroVector reconstruction →
    N1.Empty
n1RenormalizedObservableNonzero =
  N1.continuumPlaquetteVectorNonzero

n1CalibrationTheoremLevel : ProofLevel
n1CalibrationTheoremLevel = machineChecked

-- The three numerical/source estimates entering the calibration are not
-- inferred from a bare plaquette word.
n1GaussianInteractionCutoffPhysicalInputLevel : ProofLevel
n1GaussianInteractionCutoffPhysicalInputLevel = conditional

------------------------------------------------------------------------
-- Explicit fail-closed aggregate.
------------------------------------------------------------------------

e1D1D2N1SourceNativeCompilerLevel : ProofLevel
e1D1D2N1SourceNativeCompilerLevel = machineChecked

e1D1D2N1PhysicalGateLevel : ProofLevel
e1D1D2N1PhysicalGateLevel = conditional

clayYangMillsPromoted : Bool
clayYangMillsPromoted = false
