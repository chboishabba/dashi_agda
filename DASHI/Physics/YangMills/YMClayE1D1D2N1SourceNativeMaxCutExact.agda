{-# OPTIONS --safe #-}

module DASHI.Physics.YangMills.YMClayE1D1D2N1SourceNativeMaxCutExact where

------------------------------------------------------------------------
-- Source-native E1 / D1 / D2 / N1 implication weld.
--
-- This module exposes only theorem-bearing consequences already proved
-- by the literal source owners. It does not inhabit the physical source
-- records. In particular, no large-field remainder is replaced by zero,
-- and no continuum, gap, or interaction premise is inferred from a
-- finite receipt.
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
-- E1 source boundary.
--
-- The actual theorem is parameterized by GroupRefinement in
-- YMClayE1OriginalNormalizedRefinementCauchyExact. This marker is
-- deliberately only a level: it prevents a later consumer from
-- confusing the existing telescope with an inhabited tailVanishes
-- witness.
------------------------------------------------------------------------

e1ActualNormalizedRefinementTailSourceLevel : ProofLevel
e1ActualNormalizedRefinementTailSourceLevel = machineChecked

e1ActualNormalizedRefinementTailPhysicalLevel : ProofLevel
e1ActualNormalizedRefinementTailPhysicalLevel = conditional

------------------------------------------------------------------------
-- D1 source boundary.
--
-- OriginalSmallLargePhysicalSource already derives the full-Wilson
-- geometric covariance bound from its fields. The large-field fields
-- are retained as genuine inputs. This module explicitly records that
-- the old zero-remainder shortcut is not a valid constructor.
------------------------------------------------------------------------

d1LiteralFullWilsonSmallLargeTheoremLevel : ProofLevel
d1LiteralFullWilsonSmallLargeTheoremLevel = machineChecked

d1LiteralFullWilsonLargeFieldPaymentLevel : ProofLevel
d1LiteralFullWilsonLargeFieldPaymentLevel = conditional

d1OriginalWilsonUniformQPhysicalLevel : ProofLevel
d1OriginalWilsonUniformQPhysicalLevel = conditional

------------------------------------------------------------------------
-- D2: exact dense-core implication.
------------------------------------------------------------------------

d2DenseCoreToFullSpectralExclusion :
  ∀ {CoreVector HilbertVector : Set}
    (dataSet :
      D2.DenseCoreProjectionData CoreVector HilbertVector) →
    D2.UniformDenseCoreClustering dataSet →
    D2.DenseCoreSpectralExclusion dataSet
d2DenseCoreToFullSpectralExclusion =
  D2.denseLocalClusteringImpliesGap

d2DenseCoreToFullSpectralExclusionLevel : ProofLevel
d2DenseCoreToFullSpectralExclusionLevel = machineChecked

d2SameE1DenseCoreDecayAndContinuityLevel : ProofLevel
d2SameE1DenseCoreDecayAndContinuityLevel = conditional

------------------------------------------------------------------------
-- N1: exact calibrated implication.
------------------------------------------------------------------------

n1RenormalizedContinuumNormLowerBound =
  N1.continuumOSNormAtLeastOneSixtyFourth

n1RenormalizedObservableNonzero =
  N1.continuumPlaquetteVectorNonzero

n1RenormalizedCalibrationTheoremLevel : ProofLevel
n1RenormalizedCalibrationTheoremLevel = machineChecked

n1GaussianInteractionCutoffInputsLevel : ProofLevel
n1GaussianInteractionCutoffInputsLevel = conditional

------------------------------------------------------------------------
-- Fail-closed aggregate.
------------------------------------------------------------------------

e1D1D2N1SourceNativeCompilerLevel : ProofLevel
e1D1D2N1SourceNativeCompilerLevel = machineChecked

e1D1D2N1PhysicalGateLevel : ProofLevel
e1D1D2N1PhysicalGateLevel = conditional

clayYangMillsPromoted : Bool
clayYangMillsPromoted = false
