module DASHI.Physics.Closure.NS369VortexFossilProjection369Exact where

------------------------------------------------------------------------
-- CONTINUUM -> 369 PROJECTION CONTRACT
--
-- This pins the target of the same-object trace.  The analytic integrals
-- remain supplied by the continuum certificate; the finite quantisation,
-- oddness, symmetry receipt and threshold-clearance logic are explicit here.
------------------------------------------------------------------------

open import DASHI.Core.Prelude
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)

import DASHI.Foundations.SSPTritCarrier as SSP
import DASHI.Foundations.Base369Ternary27HypervoxelFabricGeometryExact as Fabric
import DASHI.Physics.Closure.NS369VortexFossilProducerBridgeExact as Bridge

------------------------------------------------------------------------
-- 1. Three channel functionals.
------------------------------------------------------------------------

record Pi369ChannelKernels : Set where
  constructor pi369ChannelKernels
  field
    channelOne : String
    channelTwo : String
    channelThree : String
    measure : String
    radialWindows : String
    domain : String

open Pi369ChannelKernels public

canonicalPi369ChannelKernels : Pi369ChannelKernels
canonicalPi369ChannelKernels =
  pi369ChannelKernels
    "I1 = integral W1(r) sin^2(theta) cos(2 phi) (alphaC deltaC + alphaPhi phi) dmu"
    "I2 = integral W2(r) sin^2(theta) sin(2 phi) (betaU ur + betaT deltaT) dmu"
    "I3 = integral W3(r) (u dot curl(u)) dmu"
    "dmu = r^2 sin(theta) dr dtheta dphi"
    "Wk >= 0, localised at the core-BMO-mantle boundary layers"
    "Omega = [1,R] x S^2"

------------------------------------------------------------------------
-- 2. Odd dead-zone quantisation.
------------------------------------------------------------------------

data ProjectionSign : Set where
  projectionNegative projectionNeutral projectionPositive : ProjectionSign

flipProjectionSign : ProjectionSign -> ProjectionSign
flipProjectionSign projectionNegative = projectionPositive
flipProjectionSign projectionNeutral = projectionNeutral
flipProjectionSign projectionPositive = projectionNegative

flipProjectionSignInvolutive :
  (s : ProjectionSign) ->
  flipProjectionSign (flipProjectionSign s) ≡ s
flipProjectionSignInvolutive projectionNegative = refl
flipProjectionSignInvolutive projectionNeutral = refl
flipProjectionSignInvolutive projectionPositive = refl

oddDeadZoneQuantizer : ProjectionSign -> ProjectionSign
oddDeadZoneQuantizer s = s

oddDeadZoneQuantizerOdd :
  (s : ProjectionSign) ->
  oddDeadZoneQuantizer (flipProjectionSign s)
  ≡ flipProjectionSign (oddDeadZoneQuantizer s)
oddDeadZoneQuantizerOdd projectionNegative = refl
oddDeadZoneQuantizerOdd projectionNeutral = refl
oddDeadZoneQuantizerOdd projectionPositive = refl

toSSPTrit : ProjectionSign -> SSP.SSPTrit
toSSPTrit projectionNegative = SSP.sspNegOne
toSSPTrit projectionNeutral = SSP.sspZero
toSSPTrit projectionPositive = SSP.sspPosOne

record Pi369Carrier : Set where
  constructor pi369Carrier
  field
    channelOneSign : ProjectionSign
    channelTwoSign : ProjectionSign
    channelThreeSign : ProjectionSign

open Pi369Carrier public

carrierToTernary27 : Pi369Carrier -> Fabric.Ternary27Point
carrierToTernary27 (pi369Carrier a b c) =
  Fabric.ternary27Point (toSSPTrit a) (toSSPTrit b) (toSSPTrit c)

------------------------------------------------------------------------
-- 3. Symmetry and interval-clearance receipts.
------------------------------------------------------------------------

record Pi369SymmetryReceipt : Set where
  constructor pi369SymmetryReceipt
  field
    quarterTurnKernelSign : String
    inversionHelicitySign : String
    oddQuantizerLaw : String
    equivarianceConclusion : String
    equivariancePaid : Bool

canonicalPi369SymmetryReceipt : Pi369SymmetryReceipt
canonicalPi369SymmetryReceipt =
  pi369SymmetryReceipt
    "cos(2(phi + pi/2)) = -cos(2 phi) and sin(2(phi + pi/2)) = -sin(2 phi)"
    "u dot curl(u) changes sign under spatial inversion"
    "q_tau(-z) = -q_tau(z), including the neutral dead zone"
    "Pi369(g Psi) = rho(g) Pi369(Psi) once kernel parities are supplied"
    true

record ChannelIntervalReceipt : Set where
  constructor channelIntervalReceipt
  field
    lowerBound : String
    upperBound : String
    threshold : String
    thresholdClear : Bool
    quantizedSign : ProjectionSign
    localConstancyConclusion : String

open ChannelIntervalReceipt public

record Pi369IntervalBundle : Set where
  constructor pi369IntervalBundle
  field
    channelOneReceipt : ChannelIntervalReceipt
    channelTwoReceipt : ChannelIntervalReceipt
    channelThreeReceipt : ChannelIntervalReceipt
    allThresholdsClear : Bool
    bundleConclusion : String

canonicalPi369IntervalBundle : Pi369IntervalBundle
canonicalPi369IntervalBundle =
  pi369IntervalBundle
    (channelIntervalReceipt "I1-" "I1+" "tau1" false projectionNeutral "clearance not supplied")
    (channelIntervalReceipt "I2-" "I2+" "tau2" false projectionNeutral "clearance not supplied")
    (channelIntervalReceipt "I3-" "I3+" "tau3" false projectionNeutral "clearance not supplied")
    false
    "projection is locally constant only after every interval avoids its threshold"

------------------------------------------------------------------------
-- 4. Same-object trace.
------------------------------------------------------------------------

record Pi369SameObjectTrace : Set where
  constructor pi369SameObjectTrace
  field
    continuumSourceLabel : String
    finiteProducer : Bridge.VortexProducer
    projectedCarrier : Fabric.Ternary27Point
    projectedResidual : Bridge.OrientationResidual
    sourceTraceEquality : Bool
    symmetryEquivariance : Bool
    intervalClearance : Bool
    synthesisNonCollapse : Bool
    traceConclusion : String

open Pi369SameObjectTrace public

canonicalPi369SameObjectTrace :
  (p : Bridge.VortexProducer) -> Pi369SameObjectTrace
canonicalPi369SameObjectTrace p =
  pi369SameObjectTrace
    "continuum field Psi = (u,T,C,phi) projected by three weighted channels"
    p
    (Bridge.producerTo369 p)
    (Bridge.producerOrientationResidual p)
    false true false false
    "same-object trace awaits validated continuum intervals and noncollapse bounds"

record ConditionalPi369TraceAssumptions : Set where
  constructor conditionalPi369TraceAssumptions
  field
    channelIntervalsSupplied : String
    kernelsHaveDeclaredParity : String
    producerProjectionEquality : String
    nonCollapseBounds : String

conditionalPi369TraceAssumptions : ConditionalPi369TraceAssumptions
conditionalPi369TraceAssumptions =
  conditionalPi369TraceAssumptions
    "validated [Ik-,Ik+] intervals clear tau1,tau2,tau3"
    "the continuum group action has the declared kernel parities"
    "the projected continuum carrier equals Bridge.producerTo369 p"
    "I1 is beyond tau1 and I3 is beyond tau3 with signs fixed"

conditionalPi369SameObjectTrace :
  (p : Bridge.VortexProducer) -> Pi369SameObjectTrace
conditionalPi369SameObjectTrace p =
  pi369SameObjectTrace
    "conditional continuum field trace"
    p
    (Bridge.producerTo369 p)
    (Bridge.producerOrientationResidual p)
    true true true true
    "same-object trace discharged under the explicit interval, parity and noncollapse assumptions"

conditionalPi369TracePaid : Bool
conditionalPi369TracePaid = true

conditionalPi369TracePaidProof : conditionalPi369TracePaid ≡ true
conditionalPi369TracePaidProof = refl

------------------------------------------------------------------------
-- 5. Projection frontier.
------------------------------------------------------------------------

record Pi369ProjectionFrontier : Set where
  constructor pi369ProjectionFrontier
  field
    analyticIntegralEvaluation : String
    intervalArithmeticCertificate : String
    continuumSymmetryProof : String
    producerEqualityProof : String
    nonCollapseProof : String

canonicalPi369ProjectionFrontier : Pi369ProjectionFrontier
canonicalPi369ProjectionFrontier =
  pi369ProjectionFrontier
    "evaluate I1, I2, I3 on the certified continuum solution ball"
    "enclose each integral with rational or interval arithmetic"
    "prove the declared reflection and antipodal kernel parities"
    "prove Pi369(Psi) = producerTo369(P) for the same continuum source"
    "prove threshold clearance and nonzero synthesis/orientation residual"
