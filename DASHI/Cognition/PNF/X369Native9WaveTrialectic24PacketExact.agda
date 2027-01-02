module DASHI.Cognition.PNF.X369Native9WaveTrialectic24PacketExact where

------------------------------------------------------------------------
-- X369 NATIVE9 -> TRIALECTIC 24D PACKET BOUNDARY
--
-- This leaf makes the resident packet type explicit without silently
-- identifying:
--
--   * punctured F3^2 points with E8 roots;
--   * the X369 eight-wave with su(3) adjoint coordinates;
--   * the three lanes with three independent copies;
--   * a phase/polarity label with a literal SU(3) matrix.
--
-- Existing Agda and LeechTransformer owners are reused.  The source-
-- dependent chart, mediated-Z function, and same-object round trip are
-- already implemented at source level; this leaf records the Agda packet
-- boundary and its kernel-admission contract.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (Nat; _+_; _*_)
open import Data.Empty using (⊥)

import DASHI.Foundations.Base369NineCoordinateAggregateBridgeExact as Native9
import DASHI.Cognition.PNF.X369NativeNineStageThirteenChartExact as StageChart
import DASHI.Biology.RelationalAppraisalPointedPhaseExact as Rel
import DASHI.Foundations.Base369MobiusTransport as Polarity
import DASHI.Reasoning.LeechPuncturedNineLearningBridgeExact as Puncture
import DASHI.Reasoning.LeechPuncturedNineArithmeticExact as Arithmetic
import DASHI.Reasoning.TrialecticAttachedTwoCellExact as Attached
import DASHI.Core.FiniteC3OrbitStabilizerExact as C3

------------------------------------------------------------------------
-- 1. A lane retains the eight punctured coordinates and its independent
--    DC/centre witness.  The centre is not reconstructed from the wave.
------------------------------------------------------------------------

record WaveLane (Coefficient : Set) : Set where
  constructor wave-lane
  field
    wave : Puncture.PuncturedPoint → Coefficient
    centre : Coefficient

open WaveLane public

record TrialecticWave24Packet (Coefficient : Set) : Set where
  constructor trialectic-wave24-packet
  field
    leftA : WaveLane Coefficient
    centreZ : WaveLane Coefficient
    rightB : WaveLane Coefficient

open TrialecticWave24Packet public

packetWaveBlock :
  ∀ {Coefficient : Set} →
  TrialecticWave24Packet Coefficient →
  Puncture.WaveBlock24 Coefficient
packetWaveBlock packet =
  Puncture.waveBlock24
    (wave (leftA packet))
    (wave (centreZ packet))
    (wave (rightB packet))

leftCentreRightWaveCount : Nat
leftCentreRightWaveCount = 3

leftCentreRightWaveCountIsThree :
  leftCentreRightWaveCount ≡ 3
leftCentreRightWaveCountIsThree = refl

packetWaveWidth : 24 ≡ 3 * Arithmetic.puncturedNineCount
packetWaveWidth = Arithmetic.one24DChart

packetRetainedCentreWidth : 3 ≡ leftCentreRightWaveCount
packetRetainedCentreWidth = refl

packetTotalRetainedWidth : 27 ≡ 24 + 3
packetTotalRetainedWidth = refl

------------------------------------------------------------------------
-- 2. The source identity and geometric controls are carried alongside the
--    packet.  These are labels/controls, not an implicit SU(3) promotion.
------------------------------------------------------------------------

record Native9WavePacket (Coefficient : Set) : Set where
  constructor native9-wave-packet
  field
    source : Native9.NineTrits
    packet : TrialecticWave24Packet Coefficient
    phase : C3.C3
    polarity : Polarity.OrientationPolarity
    attachedFace : Attached.TrialecticAttachedTwoCell

open Native9WavePacket public

sourceIdentityPreserved :
  ∀ {Coefficient : Set} →
  Native9WavePacket Coefficient →
  Native9.NineTrits
sourceIdentityPreserved = source

packetCarriesAttachedFace :
  ∀ {Coefficient : Set} →
  Native9WavePacket Coefficient →
  Attached.TrialecticAttachedTwoCell
packetCarriesAttachedFace = attachedFace


------------------------------------------------------------------------
-- 2b. Reuse the already-existing native Stage13 source chart.
--
-- This is the concrete finite source witness that the generic packet
-- contract must eventually consume.  It preserves the nine native trits
-- while retaining the independent four Stage13 residual/centre values.
------------------------------------------------------------------------

record Native9Stage13Witness : Set where
  constructor native9-stage13-witness
  field
    sourceNine : Native9.NineTrits
    stageResidual : StageChart.StageFour
    sourceCentral : Rel.SourceCentralCompletionCarrier
    native9RoundTrip :
      StageChart.nativeNineFromCentral sourceCentral ≡ sourceNine
    stageFourRoundTrip :
      StageChart.stageFourFromCentral sourceCentral ≡ stageResidual

open Native9Stage13Witness public

stage13Witness :
  Native9.NineTrits →
  StageChart.StageFour →
  Native9Stage13Witness
stage13Witness sourceNine stageResidual =
  native9-stage13-witness
    sourceNine
    stageResidual
    central
    (StageChart.nineBidi sourceNine stageResidual)
    (StageChart.fourBidi sourceNine stageResidual)
  where
    central : Rel.SourceCentralCompletionCarrier
    central = StageChart.sourceCentralFromNinePlusFour
      sourceNine stageResidual

stage13WitnessPreservesSource :
  (sourceNine : Native9.NineTrits)
  (stageResidual : StageChart.StageFour) →
  StageChart.nativeNineFromCentral
    (sourceCentral (stage13Witness sourceNine stageResidual))
  ≡ sourceNine
stage13WitnessPreservesSource sourceNine stageResidual =
  native9RoundTrip (stage13Witness sourceNine stageResidual)

stage13WitnessPreservesIndependentResidual :
  (sourceNine : Native9.NineTrits)
  (stageResidual : StageChart.StageFour) →
  StageChart.stageFourFromCentral
    (sourceCentral (stage13Witness sourceNine stageResidual))
  ≡ stageResidual
stage13WitnessPreservesIndependentResidual sourceNine stageResidual =
  stageFourRoundTrip (stage13Witness sourceNine stageResidual)

------------------------------------------------------------------------
-- 3. The actual source-dependent weld contract.
--
--    A future admitted instance must provide:
--
--      native9 -> A/B/Z wave lanes + centres
--      A/B -> mediated Z
--      packet + retained witnesses -> native9
--
--    No arbitrary six-float decoder, dimension equality, or copied third
--    lane can inhabit this contract.
------------------------------------------------------------------------

record Native9WaveChartContract (Coefficient : Set) : Set1 where
  field
    encode :
      Native9.NineTrits →
      TrialecticWave24Packet Coefficient
    decode :
      TrialecticWave24Packet Coefficient →
      Maybe Native9.NineTrits
    decodeEncode :
      (source : Native9.NineTrits) →
      decode (encode source) ≡ just source

open Native9WaveChartContract public

------------------------------------------------------------------------
-- 4. The mediated-Z obligation is separated from packet construction.
--
--    derivedZ is source-owned and typed by the same seam/phase/polarity
--    inputs as the packet.  The equality below prevents an implementation
--    from silently substituting an unrelated third copy for the mediated
--    lane.  It does not claim that a derivedZ implementation already exists.
------------------------------------------------------------------------

record MediatedZContract (Coefficient : Set) : Set₁ where
  field
    derivedZ :
      WaveLane Coefficient →
      WaveLane Coefficient →
      Attached.TrialecticAttachedTwoCell →
      C3.C3 →
      Polarity.OrientationPolarity →
      WaveLane Coefficient
    mediate :
      WaveLane Coefficient →
      WaveLane Coefficient →
      Attached.TrialecticAttachedTwoCell →
      C3.C3 →
      Polarity.OrientationPolarity →
      WaveLane Coefficient
    mediatedBySameSourceOperation :
      (a b : WaveLane Coefficient)
      (face : Attached.TrialecticAttachedTwoCell)
      (phase : C3.C3)
      (polarity : Polarity.OrientationPolarity) →
      mediate a b face phase polarity
        ≡ derivedZ a b face phase polarity

open MediatedZContract public

------------------------------------------------------------------------
-- 5. Exact dimensions and explicit negative boundaries.
------------------------------------------------------------------------

e8LikeEightWidthIsOnlyAWidth :
  Arithmetic.puncturedNineCount ≡ 8
e8LikeEightWidthIsOnlyAWidth = Arithmetic.puncturedNineIsEight

threeLanesFit24 :
  24 ≡ 3 * 8
threeLanesFit24 = refl

data SameObjectPromotion : Set where
  sourceProvided : SameObjectPromotion
  notPromotedByCount : SameObjectPromotion

countDoesNotPromoteSameObject :
  notPromotedByCount ≡ sourceProvided → ⊥
countDoesNotPromoteSameObject ()

canonicalSameObjectBoundary : SameObjectPromotion
canonicalSameObjectBoundary = notPromotedByCount

------------------------------------------------------------------------
-- 6. Runtime acceptance shape.
------------------------------------------------------------------------

data PacketAdmission : Set where
  admitted : PacketAdmission
  refused : PacketAdmission

record PacketAdmissionReceipt (Coefficient : Set) : Set where
  constructor packet-admission-receipt
  field
    admission : PacketAdmission
    sourceAddressPresent : Bool
    centresRetained : Bool
    phaseRetained : Bool
    polarityRetained : Bool
    attachedFaceRetained : Bool
    sourceRoundTrip : Bool

canonicalPacketAdmissionBoundary :
  ∀ {Coefficient : Set} →
  PacketAdmissionReceipt Coefficient
canonicalPacketAdmissionBoundary =
  packet-admission-receipt
    refused false false false false false false

------------------------------------------------------------------------
-- The executable source-owned instance already lives in
-- LeechTransformer/scripts/x369_leech24_pants_wave_weld.py, with tests in
-- tests/test_x369_leech24_pants_wave_weld.py.  It supplies three native
-- nine-trit legs, three independent centres, exact reopening, and the
-- five-field seam gate.  This Agda leaf records the corresponding typed
-- boundary without pretending that source-script execution equals Agda
-- kernel acceptance or a calibrated SU(3)/E8/language equivalence.
------------------------------------------------------------------------
