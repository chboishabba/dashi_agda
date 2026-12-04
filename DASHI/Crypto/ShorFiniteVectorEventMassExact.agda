module DASHI.Crypto.ShorFiniteVectorEventMassExact where

-- Q4 continuation on the EXISTING amplitude state and Born weight owner.
-- Classical finite additivity of disjoint events; no new sampler, factoring
-- producer, or assertion that a selected event has large probability.
open import DASHI.Core.Prelude
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (allFin)
import DASHI.Algebra.Quantum.ShorCyclicPhaseAmplitudeQFTExact as Phase
import DASHI.Algebra.Quantum.ShorFiniteVectorAmplitudeRegisterExact as Vector
import DASHI.Crypto.ShorFiniteVectorBornWeightsExact as W
import DASHI.Crypto.ShorFiniteVectorBornProbabilityExact as Born
import DASHI.Crypto.ShorFiniteVectorBornNormalizationExact as Norm

module Partition {Q : Nat} {Coefficient Weight : Set}
  {A : Phase.CyclicPhaseCoefficientAuthority Coefficient Q}
  (weights : W.CoefficientBornWeightAuthority A Weight) where

  infixl 6 _⊕_
  _⊕_ : Weight → Weight → Weight
  _⊕_ = W.addWeight weights

  z : Weight
  z = W.zeroWeight weights

  record AddLaws : Set where
    field
      zeroLeft : ∀ a → z ⊕ a ≡ a
      associative : ∀ a b c → (a ⊕ b) ⊕ c ≡ a ⊕ (b ⊕ c)
      commutative : ∀ a b → a ⊕ b ≡ b ⊕ a
  open AddLaws

  select : ∀ {I : Set} → (I → Bool) → List I → List I
  select event [] = []
  select event (i ∷ is) with event i
  ... | true = i ∷ select event is
  ... | false = select event is

  complement : ∀ {I : Set} → (I → Bool) → I → Bool
  complement event i with event i
  ... | true = false
  ... | false = true

  sum : ∀ {I : Set} → (I → Weight) → List I → Weight
  sum = W.sumWeights weights

  -- Local exchange, preserving every occurrence (including repeated
  -- values). The allFin instantiation below counts each exponent once.
  exchange : (L : AddLaws) → ∀ a b c →
    a ⊕ (b ⊕ c) ≡ b ⊕ (a ⊕ c)
  exchange L a b c =
    trans (sym (associative L a b c))
      (trans (cong (λ x → x ⊕ c) (commutative L a b))
        (associative L b a c))

  partition : (L : AddLaws) → ∀ {I : Set}
    (event : I → Bool) (term : I → Weight) (is : List I) →
    sum term is ≡
      sum term (select event is) ⊕ sum term (select (complement event) is)
  partition L event term [] = sym (zeroLeft L z)
  partition L event term (i ∷ is) with event i | partition L event term is
  ... | true | ih =
    trans (cong (λ x → term i ⊕ x) ih)
      (sym (associative L (term i) (sum term (select event is))
        (sum term (select (complement event) is))))
  ... | false | ih =
    trans (cong (λ x → term i ⊕ x) ih)
      (exchange L (term i) (sum term (select event is))
        (sum term (select (complement event) is)))

  eventWeight : ∀ {N} → Vector.VectorAmplitudeState Q N A →
    (Fin Q → Bool) → Weight
  eventWeight state event =
    sum (W.exponentWeight weights state) (select event (allFin Q))

  weightPartition : ∀ {N} (L : AddLaws)
    (state : Vector.VectorAmplitudeState Q N A) event →
    W.totalVectorWeight weights state ≡
      eventWeight state event ⊕ eventWeight state (complement event)
  weightPartition L state event =
    partition L event (W.exponentWeight weights state) (allFin Q)

  module Probability (D : Born.FiniteBornDivisionAuthority weights)
    (L : AddLaws) (normal : Norm.FiniteBornNormalizationAlgebra D) where

    eventProbability : ∀ {N} (state : Vector.VectorAmplitudeState Q N A) →
      Born.PositiveTotalWeight D state → (Fin Q → Bool) → Weight
    eventProbability state positive event =
      sum (Born.exponentProbability D state positive) (select event (allFin Q))

    eventRatio : ∀ {N} (state : Vector.VectorAmplitudeState Q N A)
      (positive : Born.PositiveTotalWeight D state) event →
      eventProbability state positive event ≡
      Born.divideWeight D (eventWeight state event) (W.totalVectorWeight weights state)
    eventRatio state positive event =
      Norm.sumQuotients D normal (W.exponentWeight weights state)
        (select event (allFin Q)) positive

    probabilityPartition : ∀ {N} (state : Vector.VectorAmplitudeState Q N A)
      (positive : Born.PositiveTotalWeight D state) event →
      eventProbability state positive event ⊕
        eventProbability state positive (complement event) ≡ Norm.oneWeight normal
    probabilityPartition state positive event =
      trans (sym (partition L event (Born.exponentProbability D state positive) (allFin Q)))
        (Norm.sumExponentProbabilitiesIsOne D normal state positive)

-- Event labels are supplied. To interpret the event as the actual
-- successful outcome of a given machine requires a separate same-state
-- outcome/sample coupling and both directions of event correctness.
-- Nonnegativity, ordering of weights, lower bound on successful mass,
-- implementation of a sampler and repetition/cost laws remain distinct.
