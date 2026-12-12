module DASHI.Arithmetic.SignedSSPArithmeticObserverBoundaryExact where

-- Classical signed integer valuation projection. The original rich SSP
-- state and semantic core remain authoritative, including orientation.
-- JMD CRT fixture is an arithmetic observer, not a new machine.
-- Source-written, not Agda-kernel accepted.

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Empty using (⊥)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Relation.Binary.PropositionalEquality using (cong)
import DASHI.Biology.SignedSSPFRACTRANWeaveExact as S
import DASHI.Biology.SignedSSPWeaveSemanticCoreReplayExact as Core
import DASHI.Core.ConsumerIndexedResidualRefinementExact as R

arithmeticMultiplicity : S.SignedMultiplicity → ℤ
arithmeticMultiplicity (S.positiveMultiplicity n) = + n
arithmeticMultiplicity S.zeroMultiplicity = + 0
arithmeticMultiplicity (S.negativeMultiplicity zero) = + 0
arithmeticMultiplicity (S.negativeMultiplicity (suc n)) = -[1+ n ]

arithmeticValuation : S.SSPValuation → S.SSPPrime → ℤ
arithmeticValuation v p = arithmeticMultiplicity (v p)

canonicalCoreAt : S.SSPPrime → ℤ
canonicalCoreAt = arithmeticValuation (Core.valuation Core.canonicalVirtualSemanticCore)

canonicalCoreArithmeticProjection :
  (p : S.SSPPrime) →
  canonicalCoreAt p ≡ arithmeticValuation S.virtualFiftyThreeValuation p
canonicalCoreArithmeticProjection p =
  cong arithmeticMultiplicity (Core.canonicalVirtualValuationPointwise p)

canonicalSevenPole : canonicalCoreAt S.ssp7 ≡ -[1+ 0 ]
canonicalSevenPole = refl

canonicalFiftyNinePositive : canonicalCoreAt S.ssp59 ≡ + 1
canonicalFiftyNinePositive = refl

-- The source datatype admits oriented zero payloads. Do not normalize
-- them in the rich state merely because the arithmetic observer agrees.
forwardZeroCollision :
  R.ConsumerRelevantCollision arithmeticMultiplicity S.orientationOfMultiplicity
forwardZeroCollision =
  R.consumer-relevant-collision
    (S.positiveMultiplicity 0) S.zeroMultiplicity refl (λ ())

inverseZeroCollision :
  R.ConsumerRelevantCollision arithmeticMultiplicity S.orientationOfMultiplicity
inverseZeroCollision =
  R.consumer-relevant-collision
    (S.negativeMultiplicity 0) S.zeroMultiplicity refl (λ ())

arithmeticCannotRecoverOrientation :
  R.ConsumerSufficient arithmeticMultiplicity S.orientationOfMultiplicity → ⊥
arithmeticCannotRecoverOrientation =
  R.coarseCollisionBlocksSufficiency forwardZeroCollision
