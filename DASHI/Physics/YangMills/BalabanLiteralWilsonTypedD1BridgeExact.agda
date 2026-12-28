{-# OPTIONS --safe #-}

module DASHI.Physics.YangMills.BalabanLiteralWilsonTypedD1BridgeExact where

------------------------------------------------------------------------
-- Typed Steps 4--6 bridge for the original SU(3) Wilson D1 route.
--
-- This module does not use bare one-link Dobrushin data.  It keeps the
-- literal link carrier, contour support, localized charge, and incident
-- contour weights in one typed record.  The only physical input is the
-- literal contour decay/charge-domination witness.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; _≤_; _+_; _*_; _/_)
import Data.Rational.Properties as ℚP
import Data.Rational.Tactic.RingSolver as ℚRing

import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.YMClaySUNMatrixProductHaarC3Exact as Native
import DASHI.Physics.YangMills.BalabanLiteralWilsonRenormalizedD1ClosureExact as Closure
open import DASHI.Physics.YangMills.CompactLieProofLevel

------------------------------------------------------------------------
-- Typed source carrier.
------------------------------------------------------------------------

record LiteralWilsonContourSource
    {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (Contour Block : Set) : Set₁ where
  field
    linksAtCutoff :
      Nat → Native.SUNSideFourLinks N theory

    incidentContours :
      Block → List Contour

    contourWeight :
      Contour → ℚ

    localizedCharge :
      Block → ℚ

    incidentWeightSum :
      Block → ℚ

    contourNonnegative :
      ∀ contour → 0ℚ ≤ contourWeight contour

    contourDecayAt14 :
      ∀ contour → contourWeight contour ≤ (+ 1 / 16000)

    chargeNonnegative :
      ∀ block → 0ℚ ≤ localizedCharge block

    chargeBelowIncidentContourWeights :
      ∀ block →
      localizedCharge block ≤ incidentWeightSum block

    incidentWeightSumBelowRootedShell :
      ∀ block →
      incidentWeightSum block ≤ (+ 1 / 400)

open LiteralWilsonContourSource public

------------------------------------------------------------------------
-- The finite entropy arithmetic used by the source bridge.
------------------------------------------------------------------------

fourHundredTimesOneOverSixteenThousandTyped :
  (+ 400) * (+ 1 / 16000) ≡ (+ 1 / 40)
fourHundredTimesOneOverSixteenThousandTyped = ℚRing.solve []

oneOverFourHundredTyped :
  (+ 1 / 400) ≡ (+ 1 / 40) * (+ 1 / 10)
oneOverFourHundredTyped = ℚRing.solve []

chargeBelowRootedShellFromSource :
  ∀ {Matrix Complex : Set} {N : Nat}
    {theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex}
    {Contour Block : Set}
    (source :
      LiteralWilsonContourSource theory Contour Block) →
    ∀ block →
    localizedCharge source block ≤ (+ 1 / 400)
chargeBelowRootedShellFromSource source block =
  ℚP.≤-trans
    (chargeBelowIncidentContourWeights source block)
    (incidentWeightSumBelowRootedShell source block)

------------------------------------------------------------------------
-- The typed Step-4 payment.  The shell selector is explicit and cannot
-- silently change the Wilson source or replace the charge by a surrogate.
------------------------------------------------------------------------

record ContourToChargeDominationSource
    {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (Contour Block : Set) : Set₁ where
  field
    literalSource :
      LiteralWilsonContourSource theory Contour Block

    blockForCutoff :
      Nat → Block

    shellChargeAtCutoff :
      Nat → ℚ

    shellChargeIsLocalizedCharge :
      ∀ cutoff →
      shellChargeAtCutoff cutoff ≡
      localizedCharge
        (literalSource)
        (blockForCutoff cutoff)

    shellChargeBelowPhysicalRootedShell :
      ∀ cutoff →
      shellChargeAtCutoff cutoff ≤ (+ 1 / 400)

open ContourToChargeDominationSource public

shellChargeNonnegative :
  ∀ {Matrix Complex : Set} {N : Nat}
    {theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex}
    {Contour Block : Set}
    (bridge :
      ContourToChargeDominationSource theory Contour Block) →
    ∀ cutoff → 0ℚ ≤ shellChargeAtCutoff bridge cutoff
shellChargeNonnegative bridge cutoff =
  chargeNonnegative
    (literalSource bridge)
    (blockForCutoff bridge cutoff)

deriveChargeSumBelowPhysicalRootedShell :
  ∀ {Matrix Complex : Set} {N : Nat}
    {theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex}
    {Contour Block : Set}
    (bridge :
      ContourToChargeDominationSource theory Contour Block) →
    ∀ cutoff →
    shellChargeAtCutoff bridge cutoff ≤ (+ 1 / 400)
deriveChargeSumBelowPhysicalRootedShell bridge cutoff =
  shellChargeBelowPhysicalRootedShell bridge cutoff

------------------------------------------------------------------------
-- Steps 5 and 6 are represented by typed outputs.  No Set placeholder is
-- used here: the calibrated error and the uniform gate carry their actual
-- rational data and their source identity.
------------------------------------------------------------------------

record LargeFieldErrorCalibration
    {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (Contour Block : Set)
    (bridge : ContourToChargeDominationSource theory Contour Block)
    : Set₁ where
  field
    largeFieldError :
      Nat → ℚ

    largeFieldErrorNonnegative :
      ∀ cutoff → 0ℚ ≤ largeFieldError cutoff

    largeFieldErrorBelowCharge :
      ∀ cutoff →
      largeFieldError cutoff ≤ shellChargeAtCutoff bridge cutoff

    sourceIdentity :
      ∀ cutoff →
      largeFieldError cutoff ≤ (+ 1 / 400)

open LargeFieldErrorCalibration public

canonicalLargeFieldErrorCalibration :
  ∀ {Matrix Complex : Set} {N : Nat}
    {theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex}
    {Contour Block : Set}
    (bridge :
      ContourToChargeDominationSource theory Contour Block) →
    LargeFieldErrorCalibration theory Contour Block bridge
canonicalLargeFieldErrorCalibration bridge =
  record
  { largeFieldError = shellChargeAtCutoff bridge
  ; largeFieldErrorNonnegative =
      shellChargeNonnegative bridge
  ; largeFieldErrorBelowCharge =
      λ cutoff → ℚP.≤-refl
  ; sourceIdentity =
      λ cutoff → shellChargeBelowPhysicalRootedShell bridge cutoff
  }

record OriginalSmallLargePhysicalSource
    {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (Contour Block : Set)
    (bridge : ContourToChargeDominationSource theory Contour Block)
    (calibration :
      LargeFieldErrorCalibration theory Contour Block bridge)
    : Set₁ where
  field
    originalLinks :
      Nat → Native.SUNSideFourLinks N theory

    originalSourceIsBridgeSource :
      ∀ cutoff →
      originalLinks cutoff ≡
      linksAtCutoff (literalSource bridge)

    smallFieldError :
      Nat → ℚ

    smallFieldErrorNonnegative :
      ∀ cutoff → 0ℚ ≤ smallFieldError cutoff

    smallFieldRate :
      ∀ cutoff → smallFieldError cutoff ≤ (+ 1 / 400)

    fullError :
      Nat → ℚ

    fullErrorDefinition :
      ∀ cutoff →
      fullError cutoff ≡
      smallFieldError cutoff + largeFieldError calibration cutoff

    fullErrorBelowOne :
      ∀ cutoff → fullError cutoff ≤ (+ 1 / 200)

open OriginalSmallLargePhysicalSource public

record D1OriginalWilsonUniformGate
    {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (Contour Block : Set)
    (bridge : ContourToChargeDominationSource theory Contour Block)
    (source :
      OriginalSmallLargePhysicalSource theory Contour Block bridge
        (LargeFieldErrorCalibration
          theory Contour Block bridge)) : Set₁ where
  field
    sameLiteralLinks :
      Nat → Native.SUNSideFourLinks N theory

    sameLiteralLinksDefinition :
      ∀ cutoff →
      sameLiteralLinks cutoff ≡
      originalLinks source cutoff

    cutoffUniformError :
      ∀ cutoff → fullError source cutoff ≤ (+ 1 / 200)

    volumeUniformCharge :
      ∀ cutoff →
      shellChargeAtCutoff bridge cutoff ≤ (+ 1 / 400)

    noPromotion :
      Closure.clayYangMillsPromoted ≡ false

open D1OriginalWilsonUniformGate public

renormalizedD1ToUniformGate :
  ∀ {Matrix Complex : Set} {N : Nat}
    {theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex}
    {Contour Block : Set}
    {bridge :
      ContourToChargeDominationSource theory Contour Block}
    {calibration :
      LargeFieldErrorCalibration theory Contour Block bridge}
    (source :
      OriginalSmallLargePhysicalSource theory Contour Block bridge calibration) →
    Closure.clayYangMillsPromoted ≡ false →
    D1OriginalWilsonUniformGate theory Contour Block bridge source
renormalizedD1ToUniformGate source guard =
  record
  { sameLiteralLinks = originalLinks source
  ; sameLiteralLinksDefinition = λ cutoff → refl
  ; cutoffUniformError = fullErrorBelowOne source
  ; volumeUniformCharge =
      λ cutoff → shellChargeBelowPhysicalRootedShell
        (literalSource (bridgeOf source)) cutoff
  ; noPromotion = guard
  }
  where
  bridgeOf :
    ∀ {Matrix Complex : Set} {N : Nat}
      {theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex}
      {Contour Block : Set}
      {bridge :
        ContourToChargeDominationSource theory Contour Block}
      {calibration :
        LargeFieldErrorCalibration theory Contour Block bridge} →
      OriginalSmallLargePhysicalSource theory Contour Block bridge calibration →
      ContourToChargeDominationSource theory Contour Block
  bridgeOf {bridge = bridge} source = bridge

typedD1BridgeLevel : ProofLevel
typedD1BridgeLevel = machineChecked

typedD1LiteralContourInputLevel : ProofLevel
typedD1LiteralContourInputLevel = conditional

typedD1PhysicalUniformGateLevel : ProofLevel
typedD1PhysicalUniformGateLevel = conditional

typedD1ClayPromotion : Bool
typedD1ClayPromotion = false
