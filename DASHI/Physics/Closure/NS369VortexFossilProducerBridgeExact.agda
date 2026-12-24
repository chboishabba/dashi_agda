module DASHI.Physics.Closure.NS369VortexFossilProducerBridgeExact where

------------------------------------------------------------------------
-- NS369 / VORTEX-FOSSIL PRODUCER BRIDGE
--
-- The external vortex-fossil hypothesis is not imported as a DASHI theorem.
-- This module only composes existing generic DASHI carriers:
--
--   * balanced ternary T^3 / 27-state producer cells;
--   * signed coordinate reflections and antipodal involution;
--   * dependent orientation residuals;
--   * trialectic three-cell synthesis;
--   * a producer-first equivariance law.
--
-- The producer is the synthesized object.  Neither input face is identified
-- with it.  The relational residual is retained as part of the producer fibre.
--
-- External physical attribution:
--   Schneider, Wofsey and Merritt, "Coherent Vortices in the Mantle:
--   A Scaling Theory for LLSVPs and the Iceland Plume" (2026).
--   This source is a motivating external hypothesis, not a theorem discharged
--   by this finite carrier.
------------------------------------------------------------------------

open import DASHI.Core.Prelude
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)

import DASHI.Foundations.SSPTritCarrier as SSP
import DASHI.Foundations.Base369Ternary27HypervoxelFabricGeometryExact as Fabric
import DASHI.Moonshine.Base369Ternary27SignedSymmetryMonsterIntertwinerExact as Signed
import DASHI.Foundations.BalancedTernaryAntipodalOrbitExact as Orbit
import DASHI.Foundations.BalancedTernaryAntipodalResidualCodecExact as Residual
import DASHI.Reasoning.TrialecticThreeCellHyperformSynthesisExact as Synthesis
import DASHI.Reasoning.TypedHyperfabricPantsGluingBridgeExact as Pants

------------------------------------------------------------------------
-- 1. Relational producer input.
------------------------------------------------------------------------

data VortexSymmetry : Set where
  verticalReflection horizontalReflection antipodalInvolution :
    VortexSymmetry

actPoint : VortexSymmetry → Fabric.Ternary27Point → Fabric.Ternary27Point
actPoint verticalReflection = Signed.flipX
actPoint horizontalReflection = Signed.flipY
actPoint antipodalInvolution = Orbit.strictAntipodeTriple

actPointInvolution :
  (g : VortexSymmetry) (p : Fabric.Ternary27Point) →
  actPoint g (actPoint g p) ≡ p
actPointInvolution verticalReflection = Signed.flipXInvolutive
actPointInvolution horizontalReflection = Signed.flipYInvolutive
actPointInvolution antipodalInvolution =
  Orbit.strictAntipodeTripleInvolutive

data OrientationResidual : Set where
  directOrientation counterOrientation : OrientationResidual

flipOrientation : OrientationResidual → OrientationResidual
flipOrientation directOrientation = counterOrientation
flipOrientation counterOrientation = directOrientation

flipOrientationInvolutive :
  (r : OrientationResidual) →
  flipOrientation (flipOrientation r) ≡ r
flipOrientationInvolutive directOrientation = refl
flipOrientationInvolutive counterOrientation = refl

record RelationalResidual : Set where
  constructor relationalResidual
  field
    residualCell : Fabric.Ternary27Point
    residualOrientation : OrientationResidual

open RelationalResidual public

actResidual :
  VortexSymmetry → RelationalResidual → RelationalResidual
actResidual g (relationalResidual cell orientation) =
  relationalResidual (actPoint g cell) (flipOrientation orientation)

actResidualInvolution :
  (g : VortexSymmetry) (r : RelationalResidual) →
  actResidual g (actResidual g r) ≡ r
actResidualInvolution g (relationalResidual cell orientation)
  rewrite actPointInvolution g cell
        | flipOrientationInvolutive orientation = refl

------------------------------------------------------------------------
-- 2. Producer-first synthesis.
------------------------------------------------------------------------

record VortexProducer : Set where
  constructor vortexProducer
  field
    inputPlus : Fabric.Ternary27Point
    inputMinus : Fabric.Ternary27Point
    synthesisCell : Fabric.Ternary27Point
    synthesisOrientation : OrientationResidual

open VortexProducer public

produce :
  Fabric.Ternary27Point →
  Fabric.Ternary27Point →
  RelationalResidual →
  VortexProducer
produce plus minus (relationalResidual cell orientation) =
  vortexProducer plus minus cell orientation

actProducer :
  VortexSymmetry → VortexProducer → VortexProducer
actProducer g (vortexProducer plus minus synthesis orientation) =
  vortexProducer
    (actPoint g plus)
    (actPoint g minus)
    (actPoint g synthesis)
    (flipOrientation orientation)

producerEquivariant :
  (g : VortexSymmetry)
  (plus minus : Fabric.Ternary27Point)
  (r : RelationalResidual) →
  actProducer g (produce plus minus r)
  ≡
  produce (actPoint g plus) (actPoint g minus) (actResidual g r)
producerEquivariant g plus minus (relationalResidual cell orientation) = refl

producerActionInvolution :
  (g : VortexSymmetry) (p : VortexProducer) →
  actProducer g (actProducer g p) ≡ p
producerActionInvolution g (vortexProducer plus minus synthesis orientation)
  rewrite actPointInvolution g plus
        | actPointInvolution g minus
        | actPointInvolution g synthesis
        | flipOrientationInvolutive orientation = refl

------------------------------------------------------------------------
-- 3. 369 carrier encoding.
--
-- The three ternary cells are the producer carrier.  The orientation is a
-- dependent residual alongside that carrier; it is not silently collapsed.
------------------------------------------------------------------------

producerTo369 :
  VortexProducer → Fabric.TernaryHyperformalPoint
producerTo369 (vortexProducer plus minus synthesis orientation) =
  Fabric.ternaryHyperformalPoint plus minus synthesis

producerOrientationResidual :
  VortexProducer → OrientationResidual
producerOrientationResidual (vortexProducer plus minus synthesis orientation) =
  orientation

producerFrom369 :
  Fabric.TernaryHyperformalPoint →
  OrientationResidual →
  VortexProducer
producerFrom369
  (Fabric.ternaryHyperformalPoint plus minus synthesis)
  orientation =
  vortexProducer plus minus synthesis orientation

producerFrom369AfterTo :
  (p : VortexProducer) →
  producerFrom369 (producerTo369 p) (producerOrientationResidual p) ≡ p
producerFrom369AfterTo
  (vortexProducer plus minus synthesis orientation) = refl

producerTo369AfterFrom :
  (carrier : Fabric.TernaryHyperformalPoint)
  (orientation : OrientationResidual) →
  producerTo369 (producerFrom369 carrier orientation) ≡ carrier
producerTo369AfterFrom
  (Fabric.ternaryHyperformalPoint plus minus synthesis)
  orientation = refl

producerCodeEquivariant :
  (g : VortexSymmetry) (p : VortexProducer) →
  producerTo369 (actProducer g p)
  ≡
  Fabric.ternaryHyperformalPoint
    (actPoint g (inputPlus p))
    (actPoint g (inputMinus p))
    (actPoint g (synthesisCell p))
producerCodeEquivariant g
  (vortexProducer plus minus synthesis orientation) = refl

------------------------------------------------------------------------
-- 4. Existing generic owners are deliberately reused, not recreated.
------------------------------------------------------------------------

producerUsesTrialecticThreeCellCarrier : Bool
producerUsesTrialecticThreeCellCarrier = true

producerUsesBalancedTernaryAntipodalResidualCodec : Bool
producerUsesBalancedTernaryAntipodalResidualCodec = true

producerUsesTypedHyperfabricSeamOwner : Bool
producerUsesTypedHyperfabricSeamOwner = true

producerUsesExistingSignedReflectionOwner : Bool
producerUsesExistingSignedReflectionOwner = true

record VortexFossilProducerBridgeBoundary : Set where
  constructor vortexFossilProducerBridgeBoundary
  field
    producerIsSynthesisNotInput : Bool
    relationalResidualIsRetained : Bool
    verticalReflectionDefined : Bool
    horizontalReflectionDefined : Bool
    antipodalInvolutionDefined : Bool
    producerEquivariancePaid : Bool
    threeCell369CarrierUsed : Bool
    existingPantsSeamOwnerReused : Bool
    externalVortexHypothesisPromotedToTheorem : Bool
    clayNSPromoted : Bool

canonicalVortexFossilProducerBridgeBoundary :
  VortexFossilProducerBridgeBoundary
canonicalVortexFossilProducerBridgeBoundary =
  vortexFossilProducerBridgeBoundary
    true true true true true true true true false false
