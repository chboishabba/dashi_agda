module DASHI.Cognition.Teleodynamics.T5E8CartanAugmentationWeldExact where

-- JMD/DASHI, ChatGPT-assisted. A4+A4 in E8 is classical lattice
-- mathematics. The new construction aligns its actual bases with the
-- selected five-position rotation, not an intrinsic T5 root recognition.
open import DASHI.Core.Prelude
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
import DASHI.Reasoning.E8StructuredFullWeylReceiptExact as Weyl
import DASHI.Cognition.Teleodynamics.ExceptionalE8Order3SameObjectSymplecticExact as Q
import DASHI.Cognition.Teleodynamics.T5E8JointPhaseActionExact as Joint

-- Coordinate transport must retain the metric, the selected C5 action
-- and the C3 action of the very same root datum.
record CartanChart (A H Scalar : Set) : Set₁ where
  field
    toCartan : A → H
    fromCartan : H → A
    fromTo : (x : A) → fromCartan (toCartan x) ≡ x
    toFrom : (h : H) → toCartan (fromCartan h) ≡ h
    sourcePairing : A → A → Scalar
    targetPairing : H → H → Scalar
    metric : (x y : A) →
      targetPairing (toCartan x) (toCartan y) ≡ sourcePairing x y
    sourceFive : A → A
    targetFive : H → H
    sourceThree : A → A
    targetThree : H → H
    five : (x : A) → toCartan (sourceFive x) ≡ targetFive (toCartan x)
    three : (x : A) → toCartan (sourceThree x) ≡ targetThree (toCartan x)

open CartanChart public

-- Exact commuting square for a joint chart: action on either side,
-- including two consecutive independent actions, preserves the pairing
-- when the target pairing does.
jointActionPairing :
  ∀ {A H Scalar} (C : CartanChart A H Scalar) →
  ((h k : H) → targetPairing C (targetFive C h) (targetFive C k)
    ≡ targetPairing C h k) →
  ((h k : H) → targetPairing C (targetThree C h) (targetThree C k)
    ≡ targetPairing C h k) →
  (x y : A) →
  sourcePairing C (sourceFive C (sourceThree C x))
    (sourceFive C (sourceThree C y)) ≡ sourcePairing C x y
jointActionPairing C f t x y =
  trans (sym (metric C (sourceFive C (sourceThree C x))
                       (sourceFive C (sourceThree C y))))
    (trans (cong (λ z → targetPairing C z
                          (toCartan C (sourceFive C (sourceThree C y))))
                 (five C (sourceThree C x)))
      (trans (cong (targetPairing C (targetFive C (toCartan C (sourceThree C x))))
                   (five C (sourceThree C y)))
        (trans (f (toCartan C (sourceThree C x)) (toCartan C (sourceThree C y)))
          (trans (cong (λ z → targetPairing C z (toCartan C (sourceThree C y)))
                       (three C x))
            (trans (cong (targetPairing C (targetThree C (toCartan C x)))
                         (three C y))
              (trans (t (toCartan C x) (toCartan C y)) (metric C x y))))))

-- Numerical/source-specific matrix identities are handled by the
-- donor-import finite producer; no concrete CartanChart is asserted
-- kernel-inhabited here.
rootCount : Weyl.structuredRootCount Weyl.canonicalStructuredE8WeylReceipt ≡ 240
rootCount = refl

cartanRankCompletion : 4 + 4 ≡ 8
cartanRankCompletion = refl

glueRootCount : 40 + 4 * 50 ≡ 240
glueRootCount = refl
