module DASHI.Mathematics.NumberTheory.EisensteinSignedFutureReductionExact where

open import DASHI.Core.Prelude
open import DASHI.Algebra.Trit using (Trit; neg; zer; pos)
import DASHI.Codec.TriadicMaskSignFactorization as Mask
import DASHI.Core.ConsumerRelativeReductionKernelExact as Reduction
import DASHI.Mathematics.NumberTheory.EisensteinSignedDigitConsumerExact as Digit

-- Exact all-horizon reduction for the existing depth-two finite rotation.
-- Arbitrary-depth arithmetic and the reachable image of the triple code
-- are separate from this product presentation.
Obs : Set
Obs = Nat × Nat

Code : Set
Code = Obs × (Obs × Obs)

encode : Digit.DigitPair → Code
encode x = Digit.support x ,
           (Digit.support (Digit.rotate x) ,
            Digit.support (Digit.rotate (Digit.rotate x)))

shift : Code → Code
shift (a , (b , c)) = b , (c , a)

commutes : (x : Digit.DigitPair) → encode (Digit.rotate x) ≡ shift (encode x)
commutes x rewrite Digit.rotateCubed x = refl

data Rotation : Set where
  turn : Rotation

rotationReduction : Reduction.ConsumerRelativeReduction Digit.DigitPair Rotation Obs
rotationReduction =
  Reduction.consumerRelativeReduction
    Code encode (λ _ → Digit.rotate) (λ _ → shift)
    Digit.support (λ { (a , _) → a })
    (λ _ x → commutes x) (λ _ → refl)

allRotationFuturesPreserved :
  (actions : List Rotation) (x : Digit.DigitPair) →
  Digit.support (Reduction.run (Reduction.fineStep rotationReduction) actions x)
  ≡ Reduction.reducedObserve rotationReduction
      (Reduction.run (Reduction.reducedStep rotationReduction) actions (encode x))
allRotationFuturesPreserved =
  Reduction.consumerFuturePreserved rotationReduction

-- A marked +1 digit probe observes zero precisely on the negative digit.
-- Its pair with current support recovers the full digit, not just a sign bit.
supportDigit : Trit → Nat
supportDigit x = Mask.isActive (Mask.encodeTrit x)

advanceDigit : Trit → Trit
advanceDigit neg = zer
advanceDigit zer = pos
advanceDigit pos = neg

probe : Trit → Nat × Nat
probe x = supportDigit x , supportDigit (advanceDigit x)

recover : Nat × Nat → Trit
recover (zero , _) = zer
recover (suc _ , zero) = neg
recover (suc _ , suc _) = pos

probeRoundTrip : (x : Trit) → recover (probe x) ≡ x
probeRoundTrip neg = refl
probeRoundTrip zer = refl
probeRoundTrip pos = refl

probeInjective : {x y : Trit} → probe x ≡ probe y → x ≡ y
probeInjective {x} {y} eq =
  trans (sym (probeRoundTrip x)) (trans (cong recover eq) (probeRoundTrip y))

-- Actual addition by lambda^i changes digit i by advanceDigit, preserving
-- every lower digit. The integral quotient proof of this claim is in the
-- roadmap; no arbitrary-depth native proof or kernel acceptance is asserted.
