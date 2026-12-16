module DASHI.Unified.CubicKummerDiscriminantBocksteinExact where

-- Portfolio97: source-preserving exact finite reduction of the integral
-- A2 identity G = U (tau-I), and the ordinary-vs-crossed reflection guard.
-- Original integral Kummer owner: CubicKummerIntegralResidualExact.
-- Original charged dual: CubicKummerChargedDualExact.
-- No new C3 carrier, no postulates, and no asserted original full
-- rational-lattice equivalence from this finite Agda module.
-- The integral Smith / weight / Bockstein proof and exact executable
-- regression are in Docs/proofs/Portfolio97IntegralDiscriminant20261215.md.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (_,_)
import DASHI.Algebra.TriadicDepthOneCharacters as P
import DASHI.Unified.CubicKummerIntegralResidualExact as K
import DASHI.Unified.CubicKummerChargedDualExact as C
open P using (C3Phase; phase0; phase1; phase2)

add : C3Phase → C3Phase → C3Phase
add = P.multiplyPhase

neg : C3Phase → C3Phase
neg = P.conjugatePhase

-- The original (q,h)=(x+y,x) chart. Integer matrix columns:
-- Delta = tau-I = [-1,-1;1,-2]
-- U = [-1,1;0,-1] with determinant one.
-- G = [2,-1;-1,2] = U Delta.
deltaReduced : K.Carrier → K.Carrier
deltaReduced (q , h) = phase0 , neg q

changeU : K.Carrier → K.Carrier
changeU (q , h) = neg h , add q h

changeUInverse : K.Carrier → K.Carrier
changeUInverse (q , h) = add q h , neg q

gramReduced : K.Carrier → K.Carrier
gramReduced (q , h) = q , neg q

-- For root coordinates (x,y)=(h,q-h), the integral Gram
-- covector G(x,y) has discriminant coordinate a-b mod 3.
discriminantCoordinate : K.Carrier → C3Phase
discriminantCoordinate (q , h) = neg (add q h)

-- H^1(C3,V) has the original q=x+y residue, from coker(tau-I).
cohomologyCoordinate : K.Carrier → C3Phase
cohomologyCoordinate = K.observe

-- Reflection on H^1 cocycles is not naive reflection on V.
-- The cocycle generator transforms by J=-sigma*tau^-1.
-- J=[1,-1;0,-1], and Delta*sigma=J*Delta exactly over Z.
-- In the original (q,h) mod3 chart, J(q,h)=(q,-q-h).
twistedReflection : K.Carrier → K.Carrier
twistedReflection (q , h) = q , neg (add q h)

-- Same original generator, source-preserving mod-3 fixed vector.
originalHidden : K.Carrier
originalHidden = phase0 , phase1

gramLosesOriginalHidden : gramReduced originalHidden ≡
  (phase0 , phase0)
gramLosesOriginalHidden = refl

chargedDualReadsOriginalHidden :
  C.chargePair originalHidden C.basisQ ≡ phase1
chargedDualReadsOriginalHidden = refl

changeUAfterInverse : (v : K.Carrier) → changeU (changeUInverse v) ≡ v
changeUAfterInverse (phase0 , phase0) = refl
changeUAfterInverse (phase0 , phase1) = refl
changeUAfterInverse (phase0 , phase2) = refl
changeUAfterInverse (phase1 , phase0) = refl
changeUAfterInverse (phase1 , phase1) = refl
changeUAfterInverse (phase1 , phase2) = refl
changeUAfterInverse (phase2 , phase0) = refl
changeUAfterInverse (phase2 , phase1) = refl
changeUAfterInverse (phase2 , phase2) = refl

inverseAfterChangeU : (v : K.Carrier) → changeUInverse (changeU v) ≡ v
inverseAfterChangeU (phase0 , phase0) = refl
inverseAfterChangeU (phase0 , phase1) = refl
inverseAfterChangeU (phase0 , phase2) = refl
inverseAfterChangeU (phase1 , phase0) = refl
inverseAfterChangeU (phase1 , phase1) = refl
inverseAfterChangeU (phase1 , phase2) = refl
inverseAfterChangeU (phase2 , phase0) = refl
inverseAfterChangeU (phase2 , phase1) = refl
inverseAfterChangeU (phase2 , phase2) = refl

gramEqualsChangeDelta : (v : K.Carrier) → changeU (deltaReduced v) ≡ gramReduced v
gramEqualsChangeDelta (phase0 , phase0) = refl
gramEqualsChangeDelta (phase0 , phase1) = refl
gramEqualsChangeDelta (phase0 , phase2) = refl
gramEqualsChangeDelta (phase1 , phase0) = refl
gramEqualsChangeDelta (phase1 , phase1) = refl
gramEqualsChangeDelta (phase1 , phase2) = refl
gramEqualsChangeDelta (phase2 , phase0) = refl
gramEqualsChangeDelta (phase2 , phase1) = refl
gramEqualsChangeDelta (phase2 , phase2) = refl

discriminantChange : (v : K.Carrier) → discriminantCoordinate (changeU v) ≡ neg (cohomologyCoordinate v)
discriminantChange (phase0 , phase0) = refl
discriminantChange (phase0 , phase1) = refl
discriminantChange (phase0 , phase2) = refl
discriminantChange (phase1 , phase0) = refl
discriminantChange (phase1 , phase1) = refl
discriminantChange (phase1 , phase2) = refl
discriminantChange (phase2 , phase0) = refl
discriminantChange (phase2 , phase1) = refl
discriminantChange (phase2 , phase2) = refl

deltaImageHasZeroQ : (v : K.Carrier) → cohomologyCoordinate (deltaReduced v) ≡ phase0
deltaImageHasZeroQ (phase0 , phase0) = refl
deltaImageHasZeroQ (phase0 , phase1) = refl
deltaImageHasZeroQ (phase0 , phase2) = refl
deltaImageHasZeroQ (phase1 , phase0) = refl
deltaImageHasZeroQ (phase1 , phase1) = refl
deltaImageHasZeroQ (phase1 , phase2) = refl
deltaImageHasZeroQ (phase2 , phase0) = refl
deltaImageHasZeroQ (phase2 , phase1) = refl
deltaImageHasZeroQ (phase2 , phase2) = refl

gramImageHasZeroDiscriminant : (v : K.Carrier) → discriminantCoordinate (gramReduced v) ≡ phase0
gramImageHasZeroDiscriminant (phase0 , phase0) = refl
gramImageHasZeroDiscriminant (phase0 , phase1) = refl
gramImageHasZeroDiscriminant (phase0 , phase2) = refl
gramImageHasZeroDiscriminant (phase1 , phase0) = refl
gramImageHasZeroDiscriminant (phase1 , phase1) = refl
gramImageHasZeroDiscriminant (phase1 , phase2) = refl
gramImageHasZeroDiscriminant (phase2 , phase0) = refl
gramImageHasZeroDiscriminant (phase2 , phase1) = refl
gramImageHasZeroDiscriminant (phase2 , phase2) = refl

twistedReflectionInvolutive : (v : K.Carrier) → twistedReflection (twistedReflection v) ≡ v
twistedReflectionInvolutive (phase0 , phase0) = refl
twistedReflectionInvolutive (phase0 , phase1) = refl
twistedReflectionInvolutive (phase0 , phase2) = refl
twistedReflectionInvolutive (phase1 , phase0) = refl
twistedReflectionInvolutive (phase1 , phase1) = refl
twistedReflectionInvolutive (phase1 , phase2) = refl
twistedReflectionInvolutive (phase2 , phase0) = refl
twistedReflectionInvolutive (phase2 , phase1) = refl
twistedReflectionInvolutive (phase2 , phase2) = refl

twistedReflectionPreservesCohomology : (v : K.Carrier) → cohomologyCoordinate (twistedReflection v) ≡ cohomologyCoordinate v
twistedReflectionPreservesCohomology (phase0 , phase0) = refl
twistedReflectionPreservesCohomology (phase0 , phase1) = refl
twistedReflectionPreservesCohomology (phase0 , phase2) = refl
twistedReflectionPreservesCohomology (phase1 , phase0) = refl
twistedReflectionPreservesCohomology (phase1 , phase1) = refl
twistedReflectionPreservesCohomology (phase1 , phase2) = refl
twistedReflectionPreservesCohomology (phase2 , phase0) = refl
twistedReflectionPreservesCohomology (phase2 , phase1) = refl
twistedReflectionPreservesCohomology (phase2 , phase2) = refl

naiveReflectionNegatesCohomology : (v : K.Carrier) → cohomologyCoordinate (K.reflect v) ≡ neg (cohomologyCoordinate v)
naiveReflectionNegatesCohomology (phase0 , phase0) = refl
naiveReflectionNegatesCohomology (phase0 , phase1) = refl
naiveReflectionNegatesCohomology (phase0 , phase2) = refl
naiveReflectionNegatesCohomology (phase1 , phase0) = refl
naiveReflectionNegatesCohomology (phase1 , phase1) = refl
naiveReflectionNegatesCohomology (phase1 , phase2) = refl
naiveReflectionNegatesCohomology (phase2 , phase0) = refl
naiveReflectionNegatesCohomology (phase2 , phase1) = refl
naiveReflectionNegatesCohomology (phase2 , phase2) = refl

deltaReflectionTransport : (v : K.Carrier) → deltaReduced (K.reflect v) ≡ twistedReflection (deltaReduced v)
deltaReflectionTransport (phase0 , phase0) = refl
deltaReflectionTransport (phase0 , phase1) = refl
deltaReflectionTransport (phase0 , phase2) = refl
deltaReflectionTransport (phase1 , phase0) = refl
deltaReflectionTransport (phase1 , phase1) = refl
deltaReflectionTransport (phase1 , phase2) = refl
deltaReflectionTransport (phase2 , phase0) = refl
deltaReflectionTransport (phase2 , phase1) = refl
deltaReflectionTransport (phase2 , phase2) = refl

deltaRotationTransport : (v : K.Carrier) → deltaReduced (K.rotate v) ≡ K.rotate (deltaReduced v)
deltaRotationTransport (phase0 , phase0) = refl
deltaRotationTransport (phase0 , phase1) = refl
deltaRotationTransport (phase0 , phase2) = refl
deltaRotationTransport (phase1 , phase0) = refl
deltaRotationTransport (phase1 , phase1) = refl
deltaRotationTransport (phase1 , phase2) = refl
deltaRotationTransport (phase2 , phase0) = refl
deltaRotationTransport (phase2 , phase1) = refl
deltaRotationTransport (phase2 , phase2) = refl

hiddenFixedUnderRotation : K.rotate originalHidden ≡ originalHidden
hiddenFixedUnderRotation = refl


------------------------------------------------------------------------
-- Closed original INTEGRAL matrix identities, not only reduced trits.
-- The integer constructors and arithmetic are original stdlib values.
-- No new abstract matrix law or postulates.
------------------------------------------------------------------------
open import Data.Integer using (ℤ; +_; _+_; _-_; _*_)

data IntMatrix2 : Set where
  intMatrix2 : ℤ → ℤ → ℤ → ℤ → IntMatrix2

minusOne minusTwo minusThree : ℤ
minusOne = (+ 0) - (+ 1)
minusTwo = (+ 0) - (+ 2)
minusThree = (+ 0) - (+ 3)

matMul : IntMatrix2 → IntMatrix2 → IntMatrix2
matMul (intMatrix2 a b c d) (intMatrix2 e f g h) =
  intMatrix2 (a * e + b * g) (a * f + b * h)
             (c * e + d * g) (c * f + d * h)

matDet : IntMatrix2 → ℤ
matDet (intMatrix2 a b c d) = a * d - b * c

originalT originalS originalDelta originalG changeUIntegral crossedJ : IntMatrix2
originalT = intMatrix2 (+ 0) minusOne (+ 1) minusOne
originalS = intMatrix2 (+ 1) (+ 0) (+ 1) minusOne
originalDelta = intMatrix2 minusOne minusOne (+ 1) minusTwo
originalG = intMatrix2 (+ 2) minusOne minusOne (+ 2)
changeUIntegral = intMatrix2 minusOne (+ 1) (+ 0) minusOne
crossedJ = intMatrix2 (+ 1) minusOne (+ 0) minusOne

originalGramIsUnimodularDifference :
  matMul changeUIntegral originalDelta ≡ originalG
originalGramIsUnimodularDifference = refl

originalCrossedReflectionIntegral :
  matMul originalDelta originalS ≡ matMul crossedJ originalDelta
originalCrossedReflectionIntegral = refl

originalRotationCommutesWithDifference :
  matMul originalDelta originalT ≡ matMul originalT originalDelta
originalRotationCommutesWithDifference = refl

originalGramDiscriminantThree : matDet originalG ≡ (+ 3)
originalGramDiscriminantThree = refl

originalDifferenceIndexThree : matDet originalDelta ≡ (+ 3)
originalDifferenceIndexThree = refl

originalChangeUUnimodular : matDet changeUIntegral ≡ (+ 1)
originalChangeUUnimodular = refl

data IntVector2 : Set where
  intVector2 : ℤ → ℤ → IntVector2

applyInt : IntMatrix2 → IntVector2 → IntVector2
applyInt (intMatrix2 a b c d) (intVector2 x y) =
  intVector2 (a * x + b * y) (c * x + d * y)

originalHiddenNumerator : IntVector2
originalHiddenNumerator = intVector2 (+ 1) (+ 2)

originalDeltaHiddenBockstein :
  applyInt originalDelta originalHiddenNumerator ≡
    intVector2 minusThree minusThree
originalDeltaHiddenBockstein = refl

originalGramHiddenCovector :
  applyInt originalG originalHiddenNumerator ≡
    intVector2 (+ 0) (+ 3)
originalGramHiddenCovector = refl

originalBocksteinCovector :
  applyInt changeUIntegral (intVector2 minusOne minusOne) ≡
    intVector2 (+ 0) (+ 1)
originalBocksteinCovector = refl
