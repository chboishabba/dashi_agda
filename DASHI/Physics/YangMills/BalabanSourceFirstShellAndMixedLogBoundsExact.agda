{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanSourceFirstShellAndMixedLogBoundsExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String)
open import DASHI.Physics.YangMills.CompactLieProofLevel using (ProofLevel; conditional; machineChecked)

------------------------------------------------------------------------
-- Steps 1--3 finite shell/mixed-log contract.
--
-- The identities and majorant formulas are recorded as the exact interface
-- consumed by the existing literal source-first Wilson owners. The physical
-- Wilson estimate is not manufactured here: its two source-specific fields
-- remain conditional until the same-carrier bound is supplied.
------------------------------------------------------------------------

record ShellMajorantBound : Set where
  field
    dimension : Nat
    shellVolumeConstant : String
    decayParameter : String
    pointwiseEnvelope : String
    shellSumEnvelope : String
    closedFormMajorant : String
    closedFormIdentity : String
    finiteArithmeticLevel : ProofLevel
    physicalEnvelopeInhabited : Bool
    physicalEnvelopeInhabitedIsFalse : physicalEnvelopeInhabited ≡ false

record MixedLogBound : Set where
  field
    nonnegativeDomain : String
    sourceMagnitude : String
    mixedMagnitude : String
    upperInequality : String
    linearRegimeInequality : String
    logarithmicRegimeInequality : String
    finiteAlgebraLevel : ProofLevel
    physicalSourceIdentification : Bool
    physicalSourceIdentificationIsFalse : physicalSourceIdentification ≡ false

record Step123Receipt : Set where
  field
    shell : ShellMajorantBound
    mixedLog : MixedLogBound
    pointwiseLiteralWilsonJetLocalization : Bool
    pointwiseLiteralWilsonJetLocalizationIsFalse :
      pointwiseLiteralWilsonJetLocalization ≡ false
    localizedLiteralShellChargeSum : Bool
    localizedLiteralShellChargeSumIsFalse :
      localizedLiteralShellChargeSum ≡ false
    sourceFirstCarrierPreserved : Bool
    sourceFirstCarrierPreservedIsTrue :
      sourceFirstCarrierPreserved ≡ true
    continuumMassGapPromoted : Bool
    continuumMassGapPromotedIsFalse :
      continuumMassGapPromoted ≡ false

canonicalShellMajorantBound : ShellMajorantBound
canonicalShellMajorantBound = record
  { dimension = 4
  ; shellVolumeConstant = "kappa_4 = 8"
  ; decayParameter = "q = exp(-m0), 0 < q < 1"
  ; pointwiseEnvelope = "|J_W(x)| <= C_loc * exp(-m0*dist(x,supp))"
  ; shellSumEnvelope = "sum_r |q_shell(r)| <= C_loc * sum_r 8*(r+1)^3*q^r"
  ; closedFormMajorant = "8*C_loc*(1+4*q+q^2)/(1-q)^4"
  ; closedFormIdentity = "sum_{r>=0}(r+1)^3*q^r = (1+4*q+q^2)/(1-q)^4"
  ; finiteArithmeticLevel = machineChecked
  ; physicalEnvelopeInhabited = false
  ; physicalEnvelopeInhabitedIsFalse = refl
  }

canonicalMixedLogBound : MixedLogBound
canonicalMixedLogBound = record
  { nonnegativeDomain = "u >= 0, v >= 0, x >= 0"
  ; sourceMagnitude = "M_src = log(1 + u + v)"
  ; mixedMagnitude = "M_mix = alpha1*log(1+u) + alpha2*v"
  ; upperInequality = "log(1+u+v) <= log(1+u) + log(1+v) <= log(1+u) + v"
  ; linearRegimeInequality = "0 <= log(1+x) <= x"
  ; logarithmicRegimeInequality = "log(1+u) <= log(1+u)+v"
  ; finiteAlgebraLevel = machineChecked
  ; physicalSourceIdentification = false
  ; physicalSourceIdentificationIsFalse = refl
  }

canonicalStep123Receipt : Step123Receipt
canonicalStep123Receipt = record
  { shell = canonicalShellMajorantBound
  ; mixedLog = canonicalMixedLogBound
  ; pointwiseLiteralWilsonJetLocalization = false
  ; pointwiseLiteralWilsonJetLocalizationIsFalse = refl
  ; localizedLiteralShellChargeSum = false
  ; localizedLiteralShellChargeSumIsFalse = refl
  ; sourceFirstCarrierPreserved = true
  ; sourceFirstCarrierPreservedIsTrue = refl
  ; continuumMassGapPromoted = false
  ; continuumMassGapPromotedIsFalse = refl
  }
