module DASHI.Mathematics.NumberTheory.EisensteinSignedDigitConsumerExact where

open import DASHI.Core.Prelude
open import DASHI.Algebra.Trit using (Trit; neg; zer; pos)
import DASHI.Codec.TriadicMaskSignFactorization as Mask
import DASHI.Core.ConsumerDescentMinimalObserverExact as Descent
import DASHI.Core.ConsumerFibreRepairExact as Repair

-- Depth-two balanced digit chart for omega=1-lambda.
-- The arithmetic identification with the integral quotient at every depth
-- is a separate source obligation; the finite action below is explicit.
DigitPair : Set
DigitPair = Trit × Trit

subtract3 : Trit → Trit → Trit
subtract3 neg neg = zer
subtract3 neg zer = neg
subtract3 neg pos = pos
subtract3 zer neg = pos
subtract3 zer zer = zer
subtract3 zer pos = neg
subtract3 pos neg = neg
subtract3 pos zer = pos
subtract3 pos pos = zer

rotate : DigitPair → DigitPair
rotate (a , b) = a , subtract3 b a

rotateCubed : (x : DigitPair) → rotate (rotate (rotate x)) ≡ x
rotateCubed (neg , neg) = refl
rotateCubed (neg , zer) = refl
rotateCubed (neg , pos) = refl
rotateCubed (zer , neg) = refl
rotateCubed (zer , zer) = refl
rotateCubed (zer , pos) = refl
rotateCubed (pos , neg) = refl
rotateCubed (pos , zer) = refl
rotateCubed (pos , pos) = refl

support : DigitPair → Nat × Nat
support (a , b) = Mask.isActive (Mask.encodeTrit a) , Mask.isActive (Mask.encodeTrit b)

nextSupport : DigitPair → Nat × Nat
nextSupport x = support (rotate x)

differentNextSupport : nextSupport (pos , pos) ≡ nextSupport (pos , neg) → ⊥
differentNextSupport ()

binarySupportCollision : Descent.ConsumerNonDescentWitness support nextSupport
binarySupportCollision =
  Descent.consumerNonDescentWitness (pos , pos) (pos , neg) refl differentNextSupport

binaryCannotPredictNextSupport :
  Descent.ConsumerSufficient support nextSupport → ⊥
binaryCannotPredictNextSupport =
  Descent.nonDescentWitnessBlocksSufficiency binarySupportCollision

-- Any repaired observer must distinguish these two signed states.
repairMustSeparate :
  {R : Set} {r : DigitPair → R} →
  Repair.RefinementRepairs support r nextSupport →
  r (pos , pos) ≡ r (pos , neg) → ⊥
repairMustSeparate repaired same =
  Repair.refinementRepairSeparatesWitness binarySupportCollision repaired same
