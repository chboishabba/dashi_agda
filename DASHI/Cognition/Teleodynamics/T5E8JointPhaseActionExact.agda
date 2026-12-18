module DASHI.Cognition.Teleodynamics.T5E8JointPhaseActionExact where

-- JMD/DASHI, ChatGPT-assisted synthesis. Classical C3/C5/C2 and E8
-- mathematics retains prior-art attribution. Maya AI (Myo Oo) is a
-- comparison model; u/enilder648 is credited for the supplied artwork.
-- No claim of intrinsic metric recognition or phenomenal consciousness.
open import DASHI.Core.Prelude
open import Relation.Binary.PropositionalEquality using (cong; sym; trans)
import DASHI.Cognition.Teleodynamics.T5E8CyclicActionBridgeExact as C10
import DASHI.Cognition.Teleodynamics.ExceptionalE8Order3SameObjectSymplecticExact as Q
import DASHI.Reasoning.T5E8RelativeComplementCandidateExact as Relative

-- General obstruction: an injective intertwiner into commuting actors
-- forces the source actors to commute. No transported-metric assumption.
commutingTargetForcesSource :
  {X Y : Set} →
  (f : X → Y) →
  (injective : (x y : X) → f x ≡ f y → x ≡ y) →
  (s n : X → X) → (w a : Y → Y) →
  ((x : X) → f (s x) ≡ w (f x)) →
  ((x : X) → f (n x) ≡ a (f x)) →
  ((y : Y) → w (a y) ≡ a (w y)) →
  (x : X) → s (n x) ≡ n (s x)
commutingTargetForcesSource f injective s n w a sf nf commute x =
  injective (s (n x)) (n (s x))
    (trans (sf (n x))
      (trans (cong w (nf x))
        (trans (commute (f x))
          (trans (cong a (sym (sf x))) (sym (nf (s x)))))))

record JointPhaseAction {T Root Base : Set}
    (bridge : C10.C10EquivariantRecognition T Root)
    (relative : T → Base) (quotient : Root → Base) : Set₁ where
  field
    sourcePhase : T → T
    rootPhase : Root → Root
    phaseIntertwines : (x : T) →
      C10.encode bridge (sourcePhase x) ≡ rootPhase (C10.encode bridge x)
    quotientCommutes : (x : T) → quotient (C10.encode bridge x) ≡ relative x
    sourcePhaseOrderThree : (x : T) →
      sourcePhase (sourcePhase (sourcePhase x)) ≡ x
    sourcePhaseRotationCommutes : (x : T) →
      sourcePhase (C10.rotateT bridge x) ≡ C10.rotateT bridge (sourcePhase x)
    sourcePhaseAntipodeCommutes : (x : T) →
      sourcePhase (C10.negateT bridge x) ≡ C10.negateT bridge (sourcePhase x)

-- Concrete finite witness is produced by scripts/check_t5_e8_joint_phase_action.py.
-- The typed interface is not asserted inhabited until that witness is kernelized.
sourceQuotient : Q.E8SimpleRootMod3 → _
sourceQuotient = Q.e8Order3Quotient

originalCount : Relative.kernel5ExpectedCount ≡ 243
originalCount = Relative.kernel5ExpectedCountIs243
