module DASHI.Crypto.ShorFiniteVectorBornNonnegativeExact where

-- Missing owner of the existing ShorFiniteVectorBornNonnegativeRegression.
-- Constructive finite sums on the original amplitude table and division
-- authority. No sampler, success-bound or circuit-cost claim.
open import DASHI.Core.Prelude
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (allFin)
import DASHI.Algebra.Quantum.ShorCyclicPhaseAmplitudeQFTExact as Phase
import DASHI.Algebra.Quantum.ShorFiniteVectorAmplitudeRegisterExact as Vector
import DASHI.Crypto.ShorFiniteVectorBornWeightsExact as W
import DASHI.Crypto.ShorFiniteVectorBornProbabilityExact as Born

record FiniteBornNonnegativeAuthority
    {Q : Nat} {Coefficient Weight : Set}
    {A : Phase.CyclicPhaseCoefficientAuthority Coefficient Q}
    {weights : W.CoefficientBornWeightAuthority A Weight}
    (D : Born.FiniteBornDivisionAuthority weights) : Set₁ where
  field
    Nonnegative : Weight → Set
    zeroNonnegative : Nonnegative (W.zeroWeight weights)
    addNonnegative : ∀ {a b} → Nonnegative a → Nonnegative b →
      Nonnegative (W.addWeight weights a b)
    coefficientNonnegative : ∀ c → Nonnegative (W.normSquared weights c)
    quotientNonnegative : ∀ {a b} → Nonnegative a →
      Born.admissibleDenominatorWeight D b →
      Nonnegative (Born.divideWeight D a b)

open FiniteBornNonnegativeAuthority public

sumNonnegative :
  ∀ {Q : Nat} {Coefficient Weight I : Set}
    {A : Phase.CyclicPhaseCoefficientAuthority Coefficient Q}
    {weights : W.CoefficientBornWeightAuthority A Weight}
    (D : Born.FiniteBornDivisionAuthority weights)
    (O : FiniteBornNonnegativeAuthority D)
    (term : I → Weight) (xs : List I) →
    (∀ i → Nonnegative O (term i)) →
    Nonnegative O (W.sumWeights weights term xs)
sumNonnegative D O term [] h = zeroNonnegative O
sumNonnegative D O term (i ∷ is) h =
  addNonnegative O (h i) (sumNonnegative D O term is h)

exponentWeightNonnegative :
  ∀ {Q N Coefficient Weight}
    {A : Phase.CyclicPhaseCoefficientAuthority Coefficient Q}
    {weights : W.CoefficientBornWeightAuthority A Weight}
    (D : Born.FiniteBornDivisionAuthority weights)
    (O : FiniteBornNonnegativeAuthority D)
    (state : Vector.VectorAmplitudeState Q N A) (outcome : Fin Q) →
    Nonnegative O (W.exponentWeight weights state outcome)
exponentWeightNonnegative {N = N} {weights = weights} D O state outcome =
  sumNonnegative D O
    (λ t → W.normSquared weights
      (Vector.tableLookup (Vector.amplitudeTable state) outcome t))
    (allFin (suc N))
    (λ t → coefficientNonnegative O
      (Vector.tableLookup (Vector.amplitudeTable state) outcome t))

totalNonnegative :
  ∀ {Q N Coefficient Weight}
    {A : Phase.CyclicPhaseCoefficientAuthority Coefficient Q}
    {weights : W.CoefficientBornWeightAuthority A Weight}
    (D : Born.FiniteBornDivisionAuthority weights)
    (O : FiniteBornNonnegativeAuthority D)
    (state : Vector.VectorAmplitudeState Q N A) →
    Nonnegative O (W.totalVectorWeight weights state)
totalNonnegative {Q = Q} {weights = weights} D O state =
  sumNonnegative D O (W.exponentWeight weights state) (allFin Q)
    (exponentWeightNonnegative D O state)

exponentProbabilityNonnegative :
  ∀ {Q N Coefficient Weight}
    {A : Phase.CyclicPhaseCoefficientAuthority Coefficient Q}
    {weights : W.CoefficientBornWeightAuthority A Weight}
    (D : Born.FiniteBornDivisionAuthority weights)
    (O : FiniteBornNonnegativeAuthority D)
    (state : Vector.VectorAmplitudeState Q N A)
    (positiveTotal : Born.PositiveTotalWeight D state)
    (outcome : Fin Q) →
    Nonnegative O (Born.exponentProbability D state positiveTotal outcome)
exponentProbabilityNonnegative D O state positiveTotal outcome =
  quotientNonnegative O (exponentWeightNonnegative D O state outcome) positiveTotal
