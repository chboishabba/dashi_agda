module DASHI.Analysis.RHGRHIndexedZeroZetaResidualFluxExact where

-- A conservative extension of the existing indexed mode carrier:
-- k can advance and a nonzero residual can be ADDED by a source-accounted
-- transition. Never collapse sign, zero observation or phase at a zero.
--
-- Exact finite mathematical donor: SmithFilsingerTimeIndexedTransferExact
-- uses separately accounted sources, losses and stored remainders. This
-- module merely reuses that accounting discipline, not its physical claims.
--
-- The original Alpoge TLiftK IsLift witness has NOT been constructed here.
-- Cyclotomic zeta_3 is not the analytic Riemann zeta(s).
-- Agda source written; kernel check and genuine Hecke source weld OPEN.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; suc; _+_)
open import Agda.Builtin.Bool using (Bool)
open import Relation.Binary.PropositionalEquality using (trans; cong)
import DASHI.Analysis.RHGRHIndexedZeroZetaPhaseResidualWeldExact as P

private
  module Frame = P.IndexedZeroPhaseFrame

-- Generalise the existing flux step to a source-selected residual map.
-- This is the original reflection square: observedZero is retained history,
-- not a newly evaluated observation of the updated residual.
transportResidual :
  ∀ {Index Sign Residual} →
  (Index → Index) → (Residual → Residual) →
  P.IndexedZeroPhaseFrame Index Sign Residual →
  P.IndexedZeroPhaseFrame Index Sign Residual
transportResidual next update (P.indexedZeroPhaseFrame k m s r z) =
  P.indexedZeroPhaseFrame (next k) m s (update r) z

transportResidualReflects :
  ∀ {Index Sign Residual}
  (next : Index → Index) (update : Residual → Residual)
  (f : P.IndexedZeroPhaseFrame Index Sign Residual) →
  transportResidual next update (P.reflectFrame f)
  ≡ P.reflectFrame (transportResidual next update f)
transportResidualReflects next update (P.indexedZeroPhaseFrame k m s r z) = refl

composeResidualTransport :
  ∀ {Index Sign Residual}
  (next1 next2 : Index → Index) (update1 update2 : Residual → Residual)
  (f : P.IndexedZeroPhaseFrame Index Sign Residual) →
  transportResidual next2 update2 (transportResidual next1 update1 f)
  ≡ transportResidual (λ k → next2 (next1 k))
       (λ r → update2 (update1 r)) f
composeResidualTransport next1 next2 update1 update2
  (P.indexedZeroPhaseFrame k m s r z) = refl

-- A fresh consumer may read the updated residual; it need not preserve
-- the historical observedZero flag as its new answer. The same readout
-- descends through the phase-reflection square, with no phase promotion.
residualConsumerReflects :
  ∀ {Index Sign Residual Answer : Set}
  (read : Residual → Answer) →
  P.IndexedCommutingConsumer
    (λ (f : P.IndexedZeroPhaseFrame Index Sign Residual) →
       read (Frame.residual f))
residualConsumerReflects read = record
  { reflectedConsumer = λ { (P.indexedZeroPhaseFrame k m s r z) → refl } }

transportResidualReadout :
  ∀ {Index Sign Residual Answer : Set}
  (next : Index → Index) (update : Residual → Residual)
  (read : Residual → Answer)
  (f : P.IndexedZeroPhaseFrame Index Sign Residual) →
  read (Frame.residual (transportResidual next update f))
  ≡ read (update (Frame.residual f))
transportResidualReadout next update read (P.indexedZeroPhaseFrame k m s r z) = refl

-- The index and residual are Nat for this exact, subtraction-free
-- accumulation model. Sign remains a separate, explicit field rather
-- than being reconstructed from a net cancellation.
FrameAt : Set
FrameAt = P.IndexedZeroPhaseFrame Nat Bool Nat

-- Source flux is NOT assumed zero. Mode and sign remain intact.
appendResidualFlux : Nat → FrameAt → FrameAt
appendResidualFlux delta = transportResidual suc (λ r → r + delta)

appendResidualFluxIndex :
  (delta : Nat) (f : FrameAt) →
  Frame.index (appendResidualFlux delta f) ≡ suc (Frame.index f)
appendResidualFluxIndex delta (P.indexedZeroPhaseFrame k m s r z) = refl

appendResidualFluxSign :
  (delta : Nat) (f : FrameAt) →
  Frame.sign (appendResidualFlux delta f) ≡ Frame.sign f
appendResidualFluxSign delta (P.indexedZeroPhaseFrame k m s r z) = refl

appendResidualFluxMode :
  (delta : Nat) (f : FrameAt) →
  Frame.mode (appendResidualFlux delta f) ≡ Frame.mode f
appendResidualFluxMode delta (P.indexedZeroPhaseFrame k m s r z) = refl

appendResidualFluxObservation :
  (delta : Nat) (f : FrameAt) →
  Frame.observedZero (appendResidualFlux delta f)
    ≡ Frame.observedZero f
appendResidualFluxObservation delta (P.indexedZeroPhaseFrame k m s r z) = refl

appendResidualFluxLedger :
  (delta : Nat) (f : FrameAt) →
  Frame.residual (appendResidualFlux delta f)
    ≡ Frame.residual f + delta
appendResidualFluxLedger delta (P.indexedZeroPhaseFrame k m s r z) = refl

-- TRUE 1-step commuting square with nonzero residual change:
-- the same delta is carried through phase conjugation.
appendResidualFluxReflects :
  (delta : Nat) (f : FrameAt) →
  appendResidualFlux delta (P.reflectFrame f)
    ≡ P.reflectFrame (appendResidualFlux delta f)
appendResidualFluxReflects delta = transportResidualReflects suc (λ r → r + delta)

-- The source residual, not just its final numerical value, is preserved
-- in the exact order of two additions. This theorem uses two explicit
-- source increments and no inferred inverse/dissipation.
twoFluxStepsLedger :
  (first second : Nat) (f : FrameAt) →
  Frame.residual
    (appendResidualFlux second (appendResidualFlux first f))
    ≡ (Frame.residual f + first) + second
twoFluxStepsLedger first second
  (P.indexedZeroPhaseFrame k m s r z) = refl

twoFluxStepsReflect :
  (first second : Nat) (f : FrameAt) →
  appendResidualFlux second
    (appendResidualFlux first (P.reflectFrame f))
    ≡
  P.reflectFrame
    (appendResidualFlux second (appendResidualFlux first f))
twoFluxStepsReflect first second f =
  trans
    (cong (appendResidualFlux second)
      (appendResidualFluxReflects first f))
    (appendResidualFluxReflects second (appendResidualFlux first f))

-- Concrete selected frame: ζ3-mode, observed zero, signed source and
-- residual 9 is not replaced by zero after the transfer.
sampleResidualGrows :
  Frame.residual
    (appendResidualFlux 4 P.balancedObservedZeroWithZeta)
    ≡ 13
sampleResidualGrows = refl

sampleStillZeta :
  Frame.mode (appendResidualFlux 4 P.balancedObservedZeroWithZeta)
    ≡ P.zetaMode
sampleStillZeta = refl

sampleStillObservedZero :
  Frame.observedZero
    (appendResidualFlux 4 P.balancedObservedZeroWithZeta)
    ≡ Frame.observedZero P.balancedObservedZeroWithZeta
sampleStillObservedZero = refl
