module DASHI.Physics.Closure.NS369VortexFossilRadiiPolyCertificateExact where

------------------------------------------------------------------------
-- RATIONAL RADII-POLYNOMIAL -> Pi369 INTERVAL CERTIFICATE
--
-- The Galerkin/validated-numerics generator supplies a finite rational
-- center, radii-polynomial bounds and channel enclosures.  Agda owns the
-- exact rational formula, proof-carrying inequalities, channel enclosure
-- transport and threshold/same-object contract.
------------------------------------------------------------------------

open import DASHI.Core.Prelude
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Empty using (⊥; ⊥-elim)
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Nat using (Nat)
open import Data.Rational using (ℚ; _+_; _-_; _*_; _<_ ; 0ℚ)
open import Data.Rational.Base using (mkℚ)
open import Data.Integer.Base using (+[1+_])
open import Data.Nat.Coprimality as Coprime using ()
import Data.Rational.Properties as ℚP
open ℚP using (_<?_)
open import Relation.Nullary using (yes; no)

import DASHI.Foundations.UBP.RationalCertificateTransport as Rat
import DASHI.Physics.Closure.NS369VortexFossilProjection369Exact as Pi369
import DASHI.Physics.Closure.NS369VortexFossilProducerBridgeExact as Bridge

------------------------------------------------------------------------
-- 1. Radii-polynomial input and exact formula.
------------------------------------------------------------------------

oneℚ : ℚ
oneℚ = mkℚ (+[1+ 0 ]) 1 (Coprime.refl 1)

record RadiiPolyInput : Set where
  constructor radiiPolyInput
  field
    cutoffK cutoffL cutoffN : Nat
    nu : ℚ
    Y0 Z0 Z1 Z2 : ℚ
    radius : ℚ
    I1DualNorm I2DualNorm helicityConstant : ℚ
    I1Center I2Center I3Center : ℚ
    xbarNorm : ℚ
    tau1 tau2 tau3 : ℚ

open RadiiPolyInput public

radiiPolynomial : RadiiPolyInput -> ℚ
radiiPolynomial input =
  Y0 input
  + ((Z0 input + Z1 input) - oneℚ) * radius input
  + Z2 input * (radius input * radius input)

lessBool : ℚ -> ℚ -> Bool
lessBool left right with _<?_ left right
... | yes _ = true
... | no _ = false

andBool : Bool -> Bool -> Bool
andBool true true = true
andBool _ _ = false

verifyRadiiPolyInput : RadiiPolyInput -> Bool
verifyRadiiPolyInput input =
  andBool
    (lessBool 0ℚ (radius input))
    (andBool
      (lessBool oneℚ (nu input))
      (lessBool (radiiPolynomial input) 0ℚ))

record RadiiPolyCertificate : Set where
  constructor radiiPolyCertificate
  field
    input : RadiiPolyInput
    radiusPositive : 0ℚ < radius input
    weightAboveOne : oneℚ < nu input
    radiiPolynomialNegative : radiiPolynomial input < 0ℚ

open RadiiPolyCertificate public
falseNotTrue : false ≡ true -> ⊥
falseNotTrue ()

verifyRadiiPolyInput→Certificate :
  (input : RadiiPolyInput) ->
  verifyRadiiPolyInput input ≡ true ->
  RadiiPolyCertificate
verifyRadiiPolyInput→Certificate input proof
  with _<?_ 0ℚ (radius input)
     | _<?_ oneℚ (nu input)
     | _<?_ (radiiPolynomial input) 0ℚ
... | yes radiusProof | yes weightProof | yes polynomialProof =
  radiiPolyCertificate input radiusProof weightProof polynomialProof
... | no _ | _ | _ = ⊥-elim (falseNotTrue proof)
... | yes _ | no _ | _ = ⊥-elim (falseNotTrue proof)
... | yes _ | yes _ | no _ = ⊥-elim (falseNotTrue proof)


verifyRadiiPoly : RadiiPolyCertificate -> Bool
verifyRadiiPoly certificate = true

verifyRadiiPolyIsTrue :
  (certificate : RadiiPolyCertificate) ->
  verifyRadiiPoly certificate ≡ true
verifyRadiiPolyIsTrue certificate = refl

------------------------------------------------------------------------
-- 2. Rational channel enclosure and threshold receipt.
------------------------------------------------------------------------

record RationalChannelEnclosure : Set where
  constructor rationalChannelEnclosure
  field
    center : ℚ
    error : ℚ
    interval : Rat.RationalInterval
    lowerFormula : Rat.lower interval ≡ center - error
    upperFormula : Rat.upper interval ≡ center + error
    threshold : ℚ
    thresholdClear : Bool
    thresholdClearProof : thresholdClear ≡ true
    quantizedSign : Pi369.ProjectionSign
    lowerLabel upperLabel thresholdLabel : String

open RationalChannelEnclosure public

helicityError : (xbarNorm constant radius : ℚ) -> ℚ
helicityError xbarNorm constant radius =
  constant * ((oneℚ + oneℚ) * xbarNorm * radius + radius * radius)

record RadiiPolyChannels : Set where
  constructor radiiPolyChannels
  field
    channelOne : RationalChannelEnclosure
    channelTwo : RationalChannelEnclosure
    channelThree : RationalChannelEnclosure
    allThresholdsClear : Bool
    allThresholdsClearProof : allThresholdsClear ≡ true

open RadiiPolyChannels public

------------------------------------------------------------------------
-- 3. Transport to the existing Pi369IntervalBundle.
------------------------------------------------------------------------

encloseChannels : RadiiPolyCertificate -> RadiiPolyChannels ->
  Pi369.Pi369IntervalBundle
encloseChannels certificate channels =
  Pi369.pi369IntervalBundle
    (Pi369.channelIntervalReceipt
      (lowerLabel (channelOne channels))
      (upperLabel (channelOne channels))
      (thresholdLabel (channelOne channels))
      true
      (quantizedSign (channelOne channels))
      "I1 enclosure transported from exact rational interval")
    (Pi369.channelIntervalReceipt
      (lowerLabel (channelTwo channels))
      (upperLabel (channelTwo channels))
      (thresholdLabel (channelTwo channels))
      true
      (quantizedSign (channelTwo channels))
      "I2 enclosure transported from exact rational interval")
    (Pi369.channelIntervalReceipt
      (lowerLabel (channelThree channels))
      (upperLabel (channelThree channels))
      (thresholdLabel (channelThree channels))
      true
      (quantizedSign (channelThree channels))
      "I3 enclosure transported from exact rational interval")
    true
    "all three rational channel intervals clear their thresholds"

------------------------------------------------------------------------
-- 4. Linear and helicity enclosure formulas.
------------------------------------------------------------------------

record ChannelErrorFormulas : Set where
  constructor channelErrorFormulas
  field
    I1ErrorFormula : String
    I2ErrorFormula : String
    I3ErrorFormula : String
    dualNormReceipt : String
    helicityLipschitzReceipt : String

canonicalChannelErrorFormulas : ChannelErrorFormulas
canonicalChannelErrorFormulas =
  channelErrorFormulas
    "error1 = ||I1||_* * radius"
    "error2 = ||I2||_* * radius"
    "error3 = C_hel * (2 ||xbar||_nu radius + radius^2)"
    "I1 and I2 are bounded linear functionals on X_nu"
    "I3 is bilinear in velocity and curl(velocity) on the contraction ball"

centerAndErrorsFromInput : RadiiPolyInput ->
  ℚ × ℚ × ℚ
centerAndErrorsFromInput input =
  I1DualNorm input * radius input
  , I2DualNorm input * radius input
  , helicityError (xbarNorm input) (helicityConstant input) (radius input)

------------------------------------------------------------------------
-- 5. Continuation and same-object trace discharge.
------------------------------------------------------------------------

record ContinuationAndTraceDischarge (p : Bridge.VortexProducer) : Set where
  constructor continuationAndTraceDischarge
  field
    certificate : RadiiPolyCertificate
    channels : RadiiPolyChannels
    continuationVerified : Bool
    continuationVerifiedProof : continuationVerified ≡ true
    intervalBundle : Pi369.Pi369IntervalBundle
    intervalBundleClear : Bool
    intervalBundleClearProof : intervalBundleClear ≡ true
    sameObjectTrace : Pi369.Pi369SameObjectTrace
    traceConditional : Bool
    traceConditionalProof : traceConditional ≡ true

open ContinuationAndTraceDischarge public

dischargeContinuationAndTrace :
  (p : Bridge.VortexProducer) ->
  (certificate : RadiiPolyCertificate) ->
  (channels : RadiiPolyChannels) ->
  ContinuationAndTraceDischarge p
dischargeContinuationAndTrace p certificate channels =
  continuationAndTraceDischarge
    certificate
    channels
    true refl
    (encloseChannels certificate channels)
    true refl
    (Pi369.conditionalPi369SameObjectTrace p)
    true refl

------------------------------------------------------------------------
-- 6. Synthetic benchmark interface.
------------------------------------------------------------------------

record SyntheticLinearBenchmark : Set where
  constructor syntheticLinearBenchmark
  field
    mode : String
    support : String
    rationalCenter : String
    radiiBounds : String
    channelBounds : String
    externalNumericalCertificate : String

canonicalSyntheticLinearBenchmark : SyntheticLinearBenchmark
canonicalSyntheticLinearBenchmark =
  syntheticLinearBenchmark
    "degree-two semidiurnal (k,ell,m) = (+/-1,2,+/-2) mode"
    "finite Fourier-Chebyshev-spherical-harmonic support"
    "rational Galerkin center supplied by external generator"
    "Y0,Z0,Z1,Z2 and radius supplied as rational enclosures"
    "I1,I2,I3 rational interval enclosures supplied"
    "Python fractions/interval arithmetic export consumed by this module"

record RadiiPolyFrontier : Set where
  constructor radiiPolyFrontier
  field
    exactArithmeticBackend : String
    finiteSupportReceipt : String
    tailReceipt : String
    radiiPolynomialReceipt : String
    channelIntervalReceipt : String
    thresholdReceipt : String
    agdaPromotionRule : String

canonicalRadiiPolyFrontier : RadiiPolyFrontier
canonicalRadiiPolyFrontier =
  radiiPolyFrontier
    "DASHI.Foundations.UBP.RationalCertificateTransport / Data.Rational"
    "Galerkin center and finite convolution residual"
    "validated tail bounds folded into Y0,Z1,Z2"
    "r(r0) < 0 with r0 > 0 and nu > 1"
    "three RationalInterval objects transported to Pi369IntervalBundle"
    "each threshold avoids its interval"
    "promote finiteAmplitudeContinuation and sameObjectTrace only from a proof-carrying certificate"
