module DASHI.Music.AcousticSourceCollisionExact where

-- JMD/DASHI. Linear superposition, Fourier and musical prior art retained.
-- Two exact Fourier/pressure basis coefficients: fundamental and third partial.
-- The third partial is just-tuned G, not asserted exactly equal to 12-TET G.
-- Original consumer non-descent and typed binary chord support reused.
open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Integer using (ℤ; +_; -[1+_]; _+_)
open import Data.Product using (_×_; _,_)
open import Data.Empty using (⊥)
import Data.Vec.Base as V
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Music.ChordFiniteCatalogueExact as C

data Scene : Set where
  pureC cancelledCG : Scene

cSource : Scene → ℤ × ℤ
cSource pureC = (+ 1) , (+ 0)
cSource cancelledCG = (+ 1) , (+ 1)

gSource : Scene → ℤ × ℤ
gSource pureC = (+ 0) , (+ 0)
gSource cancelledCG = (+ 0) , (-[1+ 0 ])

mix : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ
mix (a , b) (c , d) = (a + c) , (b + d)

observe : Scene → ℤ × ℤ
observe x = mix (cSource x) (gSource x)

support : Scene → C.Mask
support pureC =
  true V.∷ false V.∷ false V.∷ false V.∷ false V.∷ false V.∷
  false V.∷ false V.∷ false V.∷ false V.∷ false V.∷ false V.∷ V.[]
support cancelledCG =
  true V.∷ false V.∷ false V.∷ false V.∷ false V.∷ false V.∷
  false V.∷ true V.∷ false V.∷ false V.∷ false V.∷ false V.∷ V.[]

samePressure : observe pureC ≡ observe cancelledCG
samePressure = refl

differentSupport : support pureC ≡ support cancelledCG → ⊥
differentSupport ()

collision : D.ConsumerNonDescentWitness observe support
collision = D.consumerNonDescentWitness pureC cancelledCG samePressure differentSupport

notSufficient : D.ConsumerSufficient observe support → ⊥
notSufficient = D.nonDescentWitnessBlocksSufficiency collision

notFactors : D.FactorsThrough observe support → ⊥
notFactors = D.nonDescentWitnessBlocksFactorization collision
