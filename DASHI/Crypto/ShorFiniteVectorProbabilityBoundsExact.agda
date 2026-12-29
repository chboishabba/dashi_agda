module DASHI.Crypto.ShorFiniteVectorProbabilityBoundsExact where

-- Original finite Born carrier. Ordered event bounds are derived from
-- nonnegativity and the existing complementary-event theorem, not
-- stipulated as a new normalized law. Raw observation is the canonical
-- FourierSample of the same exponent index.
open import DASHI.Core.Prelude
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (allFin)
import DASHI.Algebra.Quantum.QuantumFourierTransformFinite as QFT
import DASHI.Algebra.Quantum.ShorCyclicPhaseAmplitudeQFTExact as Phase
import DASHI.Algebra.Quantum.ShorFiniteVectorAmplitudeRegisterExact as Vector
import DASHI.Crypto.ShorFiniteVectorBornWeightsExact as W
import DASHI.Crypto.ShorFiniteVectorBornProbabilityExact as Born
import DASHI.Crypto.ShorFiniteVectorBornNormalizationExact as Norm
import DASHI.Crypto.ShorFiniteVectorBornNonnegativeExact as NN
import DASHI.Crypto.ShorFiniteVectorEventMassExact as E
import DASHI.Crypto.ShorFiniteVectorFourierObservationExact as Raw

module Bounds {Q : Nat} {Coefficient Weight : Set}
  {A : Phase.CyclicPhaseCoefficientAuthority Coefficient Q}
  {weights : W.CoefficientBornWeightAuthority A Weight}
  (D : Born.FiniteBornDivisionAuthority weights)
  (O : NN.FiniteBornNonnegativeAuthority D)
  (L : E.Partition.AddLaws weights)
  (normal : Norm.FiniteBornNormalizationAlgebra D) where

  module P = E.Partition weights
  module B = P.Probability D L normal

  eventNonnegative : ∀ {N} (state : Vector.VectorAmplitudeState Q N A)
    (positive : Born.PositiveTotalWeight D state) (event : Fin Q → Bool) →
    NN.Nonnegative O (B.eventProbability state positive event)
  eventNonnegative state positive event =
    NN.sumNonnegative D O (Born.exponentProbability D state positive)
      (P.select event (allFin Q))
      (NN.exponentProbabilityNonnegative D O state positive)

  record OrderedAddition : Set₁ where
    field
      Le : Weight → Weight → Set
      zeroLower : ∀ {x} → NN.Nonnegative O x → Le (W.zeroWeight weights) x
      addRight : ∀ x y → NN.Nonnegative O y → Le x (W.addWeight weights x y)

  eventBounds : ∀ {N} (order : OrderedAddition)
    (state : Vector.VectorAmplitudeState Q N A)
    (positive : Born.PositiveTotalWeight D state) (event : Fin Q → Bool) →
    OrderedAddition.Le order (W.zeroWeight weights)
      (B.eventProbability state positive event) ×
    OrderedAddition.Le order (B.eventProbability state positive event)
      (Norm.oneWeight normal)
  eventBounds order state positive event =
    OrderedAddition.zeroLower order (eventNonnegative state positive event) ,
    subst (OrderedAddition.Le order (B.eventProbability state positive event))
      (B.probabilityPartition state positive event)
      (OrderedAddition.addRight order
        (B.eventProbability state positive event)
        (B.eventProbability state positive (P.complement event))
        (eventNonnegative state positive (P.complement event)))

  rawEventProbability : ∀ {N} (state : Vector.VectorAmplitudeState Q N A) →
    Born.PositiveTotalWeight D state → (QFT.FourierSample → Bool) → Weight
  rawEventProbability state positive event =
    B.eventProbability state positive (λ k → event (Raw.canonicalFourierSample Q k))

  rawEventBounds : ∀ {N} (order : OrderedAddition)
    (state : Vector.VectorAmplitudeState Q N A)
    (positive : Born.PositiveTotalWeight D state) (event : QFT.FourierSample → Bool) →
    OrderedAddition.Le order (W.zeroWeight weights)
      (rawEventProbability state positive event) ×
    OrderedAddition.Le order (rawEventProbability state positive event)
      (Norm.oneWeight normal)
  rawEventBounds order state positive event =
    eventBounds order state positive (λ k → event (Raw.canonicalFourierSample Q k))

  sumCong : ∀ {I : Set} (f g : I → Weight) (xs : List I) →
    (∀ i → f i ≡ g i) →
    W.sumWeights weights f xs ≡ W.sumWeights weights g xs
  sumCong f g [] h = refl
  sumCong f g (i ∷ is) h =
    cong₂ (W.addWeight weights) (h i) (sumCong f g is h)

  -- An independently supplied measured row law must agree on every atom.
  -- Then every event in the actual raw observation coordinates agrees.
  -- This is verification of the law, not a way to sample it.
  measuredRawEventExact : ∀ {N} (state : Vector.VectorAmplitudeState Q N A)
    (positive : Born.PositiveTotalWeight D state)
    (measured : Fin Q → Weight)
    (atoms : ∀ k → measured k ≡ Born.exponentProbability D state positive k)
    (event : QFT.FourierSample → Bool) →
    W.sumWeights weights measured
      (P.select (λ k → event (Raw.canonicalFourierSample Q k)) (allFin Q)) ≡
    rawEventProbability state positive event
  measuredRawEventExact state positive measured atoms event =
    sumCong measured (Born.exponentProbability D state positive)
      (P.select (λ k → event (Raw.canonicalFourierSample Q k)) (allFin Q)) atoms

  -- The deterministic classicalTag is not an additional Born coordinate.
  tagWeightInvariant : ∀ {N} (table : Vector.AmplitudeTable Coefficient Q N)
    (tag tag' k : Fin Q) →
    W.exponentWeight weights (Vector.vectorAmplitudeState tag table) k ≡
    W.exponentWeight weights (Vector.vectorAmplitudeState tag' table) k
  tagWeightInvariant table tag tag' k = refl

  -- A completely zero row contributes zero weight. No converse is
  -- assumed without a faithful norm-square and zero-sum law.
  zeroSum : ∀ {I : Set} (xs : List I) →
    W.sumWeights weights (λ _ → W.zeroWeight weights) xs ≡ W.zeroWeight weights
  zeroSum [] = refl
  zeroSum (_ ∷ xs) =
    trans (cong (W.addWeight weights (W.zeroWeight weights)) (zeroSum xs))
      (P.AddLaws.zeroLeft L (W.zeroWeight weights))

  zeroRowWeight : ∀ {N} (state : Vector.VectorAmplitudeState Q N A) (k : Fin Q) →
    (∀ t → Vector.tableLookup (Vector.amplitudeTable state) k t ≡ Phase.zeroCoefficient A) →
    W.exponentWeight weights state k ≡ W.zeroWeight weights
  zeroRowWeight {N = N} state k rowZero =
    trans (sumCong
      (λ t → W.normSquared weights (Vector.tableLookup (Vector.amplitudeTable state) k t))
      (λ _ → W.zeroWeight weights) (allFin (suc N))
      (λ t → trans (cong (W.normSquared weights) (rowZero t))
        (W.zeroCoefficientWeight weights))) (zeroSum (allFin (suc N)))

  zeroRowProbability : ∀ {N} (state : Vector.VectorAmplitudeState Q N A)
    (positive : Born.PositiveTotalWeight D state) (k : Fin Q) →
    (∀ t → Vector.tableLookup (Vector.amplitudeTable state) k t ≡ Phase.zeroCoefficient A) →
    Born.exponentProbability D state positive k ≡ W.zeroWeight weights
  zeroRowProbability state positive k rowZero =
    trans (cong (λ w → Born.divideWeight D w (W.totalVectorWeight weights state))
      (zeroRowWeight state k rowZero)) (Norm.zeroQuotient normal positive)
