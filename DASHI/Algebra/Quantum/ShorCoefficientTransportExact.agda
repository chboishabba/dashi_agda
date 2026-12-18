module DASHI.Algebra.Quantum.ShorCoefficientTransportExact where

-- Cross-carrier composition on the original finite Vec tables. The
-- scalar embedding is an explicit assumption, not a cross-kernel cast.
-- Source: ShorCyclicCharacterResolutionExact and its table extensionality.
open import DASHI.Core.Prelude
import Data.Fin.Base as Fin
open import Data.List.Base using (allFin)
import DASHI.Foundations.Base369Nat as B369
import DASHI.Algebra.Quantum.ShorCyclicPhaseAmplitudeQFTExact as P
import DASHI.Algebra.Quantum.ShorFiniteVectorAmplitudeRegisterExact as V
import DASHI.Algebra.Quantum.ShorCyclicCharacterResolutionExact as R
import DASHI.Crypto.ShorFiniteVectorBornWeightsExact as W
import DASHI.Crypto.ShorFiniteVectorBornProbabilityExact as Prob
import DASHI.Crypto.ShorFiniteVectorBornNormalizationExact as Norm
import DASHI.Crypto.ShorFiniteVectorBornNonnegativeExact as NN

module Transport {C D Q} (A : P.CyclicPhaseCoefficientAuthority C Q)
  (B : P.CyclicPhaseCoefficientAuthority D Q)
  (embed : C → D)
  (zeroExact : embed (P.zeroCoefficient A) ≡ P.zeroCoefficient B)
  (addExact : ∀ x y → embed (P.addCoefficient A x y) ≡
    P.addCoefficient B (embed x) (embed y))
  (mulExact : ∀ x y → embed (P.multiplyCoefficient A x y) ≡
    P.multiplyCoefficient B (embed x) (embed y))
  (alphaExact : embed (P.normalisation A) ≡ P.normalisation B)
  (phaseExact : ∀ i j → embed (P.phase A i j) ≡ P.phase B i j)
  (inverseExact : ∀ i j → embed (P.inversePhase A i j) ≡ P.inversePhase B i j) where

  sumExact : ∀ (f : Fin.Fin Q → C) xs →
    embed (V.sumCoefficients A f xs) ≡ V.sumCoefficients B (λ i → embed (f i)) xs
  sumExact f [] = zeroExact
  sumExact f (i ∷ is) =
    trans (addExact (f i) (V.sumCoefficients A f is))
      (cong (P.addCoefficient B (embed (f i))) (sumExact f is))

  termExact : ∀ a b c a' b' → embed a ≡ a' → embed b ≡ b' →
    embed (P.multiplyCoefficient A a (P.multiplyCoefficient A b c)) ≡
    P.multiplyCoefficient B a' (P.multiplyCoefficient B b' (embed c))
  termExact a b c a' b' ha hb =
    trans (mulExact a (P.multiplyCoefficient A b c))
      (cong₂ (P.multiplyCoefficient B) ha
        (trans (mulExact b c) (cong (λ x → P.multiplyCoefficient B x (embed c)) hb)))

  forward : ∀ f i → embed (R.scalarForward A f i) ≡
    R.scalarForward B (λ j → embed (f j)) i
  forward f i =
    trans (sumExact _ (allFin Q))
      (R.sumCongruence B _ _ (λ j →
        termExact _ _ (f j) _ _ alphaExact (phaseExact i j)) (allFin Q))

  inverse : ∀ f i → embed (R.scalarInverse A f i) ≡
    R.scalarInverse B (λ j → embed (f j)) i
  inverse f i =
    trans (sumExact _ (allFin Q))
      (R.sumCongruence B _ _ (λ j →
        termExact _ _ (f j) _ _ alphaExact (inverseExact i j)) (allFin Q))

  forwardCong : ∀ f g → (∀ i → f i ≡ g i) → ∀ k →
    R.scalarForward B f k ≡ R.scalarForward B g k
  forwardCong f g eq k = R.sumCongruence B _ _
    (λ i → cong (λ x → P.multiplyCoefficient B (P.normalisation B)
      (P.multiplyCoefficient B (P.phase B k i) x)) (eq i)) (allFin Q)

  inverseCong : ∀ f g → (∀ i → f i ≡ g i) → ∀ k →
    R.scalarInverse B f k ≡ R.scalarInverse B g k
  inverseCong f g eq k = R.sumCongruence B _ _
    (λ i → cong (λ x → P.multiplyCoefficient B (P.normalisation B)
      (P.multiplyCoefficient B (P.inversePhase B k i) x)) (eq i)) (allFin Q)

  mapTable : ∀ {N} → V.AmplitudeTable C Q N → V.AmplitudeTable D Q N
  mapTable t = V.tabulateTable (λ i j → embed (V.tableLookup t i j))

  lookupMap : ∀ {N} (t : V.AmplitudeTable C Q N) i j →
    V.tableLookup (mapTable t) i j ≡ embed (V.tableLookup t i j)
  lookupMap t = V.lookupTabulateTable (λ i j → embed (V.tableLookup t i j))

  mapForward : ∀ {N} (t : V.AmplitudeTable C Q N) →
    mapTable (V.vectorForwardTable A t) ≡ V.vectorForwardTable B (mapTable t)
  mapForward t = V.tableExtensionality _ _ λ i j →
    trans (lookupMap (V.vectorForwardTable A t) i j)
      (trans (cong embed (R.vectorForwardLookup A t i j))
        (trans (forward (λ k → V.tableLookup t k j) i)
          (trans (forwardCong _ _ (λ k → sym (lookupMap t k j)) i)
            (sym (R.vectorForwardLookup B (mapTable t) i j)))))

  mapInverse : ∀ {N} (t : V.AmplitudeTable C Q N) →
    mapTable (V.vectorInverseTable A t) ≡ V.vectorInverseTable B (mapTable t)
  mapInverse t = V.tableExtensionality _ _ λ i j →
    trans (lookupMap (V.vectorInverseTable A t) i j)
      (trans (cong embed (R.vectorInverseLookup A t i j))
        (trans (inverse (λ k → V.tableLookup t k j) i)
          (trans (inverseCong _ _ (λ k → sym (lookupMap t k j)) i)
            (sym (R.vectorInverseLookup B (mapTable t) i j)))))

  mapOracle : ∀ {N} (qNZ : B369.NonZero Q) (nNZ : B369.NonZero N) base
    (t : V.AmplitudeTable C Q N) →
    mapTable (V.vectorOracleTable qNZ nNZ base A t) ≡
      V.vectorOracleTable qNZ nNZ base B (mapTable t)
  mapOracle qNZ nNZ base t = V.tableExtensionality _ _ λ i j →
    trans (lookupMap (V.vectorOracleTable qNZ nNZ base A t) i j)
      (trans (cong embed (V.vectorOracleTableLookup qNZ nNZ base A t i j))
        (trans (sym (lookupMap t i (V.oracleTargetIndex qNZ nNZ base i j)))
          (sym (V.vectorOracleTableLookup qNZ nNZ base B (mapTable t) i j))))

  mapPrefix : ∀ {N} (qNZ : B369.NonZero Q) (nNZ : B369.NonZero N) base
    (t : V.AmplitudeTable C Q N) →
    mapTable (V.vectorForwardTable A (V.vectorOracleTable qNZ nNZ base A t)) ≡
      V.vectorForwardTable B (V.vectorOracleTable qNZ nNZ base B (mapTable t))
  mapPrefix qNZ nNZ base t =
    trans (mapForward (V.vectorOracleTable qNZ nNZ base A t))
      (cong (V.vectorForwardTable B) (mapOracle qNZ nNZ base t))

  -- A nonfaithful evaluation transports forward execution but cannot
  -- reflect native equality or nonzero support in the reverse direction.
  module Faithful (injective : ∀ {x y} → embed x ≡ embed y → x ≡ y) where
    reflectSupport : ∀ x → (x ≡ P.zeroCoefficient A → ⊥) →
      embed x ≡ P.zeroCoefficient B → ⊥
    reflectSupport x nz eq = nz (injective (trans eq (sym zeroExact)))

    resolution : R.CyclicCharacterResolutionAuthority B →
      R.CyclicCharacterResolutionAuthority A
    resolution target = record
      { inverseAfterForwardAt = λ f i → injective
          (trans (inverse (R.scalarForward A f) i)
            (trans (inverseCong _ _ (forward f) i)
              (R.inverseAfterForwardAt target (λ j → embed (f j)) i)))
      ; forwardAfterInverseAt = λ f i → injective
          (trans (forward (R.scalarInverse A f) i)
            (trans (forwardCong _ _ (inverse f) i)
              (R.forwardAfterInverseAt target (λ j → embed (f j)) i)))
      }

    vectorInversion : R.CyclicCharacterResolutionAuthority B →
      V.VectorCyclicPhaseInversionAuthority A
    vectorInversion target = R.vectorInversionFromCharacterResolution A (resolution target)


  -- Pull back the ACTUAL target weight operations. Equality of physical
  -- weights along forward evaluation does not need scalar injectivity.
  mapState : ∀ {N} → V.VectorAmplitudeState Q N A → V.VectorAmplitudeState Q N B
  mapState state = V.vectorAmplitudeState (V.classicalTag state)
    (mapTable (V.amplitudeTable state))

  module Born {Weight : Set} (target : W.CoefficientBornWeightAuthority B Weight)
    (division : Prob.FiniteBornDivisionAuthority target)
    (normal : Norm.FiniteBornNormalizationAlgebra division)
    (nonnegative : NN.FiniteBornNonnegativeAuthority division) where

    weights : W.CoefficientBornWeightAuthority A Weight
    weights = W.coefficientBornWeightAuthority
      (W.zeroWeight target) (W.addWeight target)
      (λ x → W.normSquared target (embed x))
      (trans (cong (W.normSquared target) zeroExact) (W.zeroCoefficientWeight target))

    sourceDivision : Prob.FiniteBornDivisionAuthority weights
    sourceDivision = Prob.finiteBornDivisionAuthority
      (Prob.divideWeight division) (Prob.admissibleDenominatorWeight division)

    sourceNormal : Norm.FiniteBornNormalizationAlgebra sourceDivision
    sourceNormal = record
      { oneWeight = Norm.oneWeight normal
      ; zeroQuotient = Norm.zeroQuotient normal
      ; addQuotient = Norm.addQuotient normal
      ; selfQuotient = Norm.selfQuotient normal
      }

    sourceNonnegative : NN.FiniteBornNonnegativeAuthority sourceDivision
    sourceNonnegative = record
      { Nonnegative = NN.Nonnegative nonnegative
      ; zeroNonnegative = NN.zeroNonnegative nonnegative
      ; addNonnegative = NN.addNonnegative nonnegative
      ; coefficientNonnegative = λ x → NN.coefficientNonnegative nonnegative (embed x)
      ; quotientNonnegative = NN.quotientNonnegative nonnegative
      }

    foldExact : ∀ {J : Set} (f g : J → Weight) xs →
      (∀ i → f i ≡ g i) →
      W.sumWeights weights f xs ≡ W.sumWeights target g xs
    foldExact f g [] eq = refl
    foldExact f g (i ∷ is) eq =
      cong₂ (W.addWeight target) (eq i) (foldExact f g is eq)

    rowExact : ∀ {N} (state : V.VectorAmplitudeState Q N A) i →
      W.exponentWeight weights state i ≡ W.exponentWeight target (mapState state) i
    rowExact {N} state i = foldExact _ _ (allFin (suc N))
      (λ j → cong (W.normSquared target) (sym (lookupMap (V.amplitudeTable state) i j)))

    totalExact : ∀ {N} (state : V.VectorAmplitudeState Q N A) →
      W.totalVectorWeight weights state ≡ W.totalVectorWeight target (mapState state)
    totalExact state = foldExact _ _ (allFin Q) (rowExact state)

    positiveTransport : ∀ {N} (state : V.VectorAmplitudeState Q N A) →
      Prob.PositiveTotalWeight sourceDivision state →
      Prob.PositiveTotalWeight division (mapState state)
    positiveTransport state = subst (Prob.admissibleDenominatorWeight division)
      (totalExact state)

    probabilityExact : ∀ {N} (state : V.VectorAmplitudeState Q N A)
      (positive : Prob.PositiveTotalWeight sourceDivision state) i →
      Prob.exponentProbability sourceDivision state positive i ≡
        Prob.exponentProbability division (mapState state) (positiveTransport state positive) i
    probabilityExact state positive i = cong₂ (Prob.divideWeight division)
      (rowExact state i) (totalExact state)

    normalized : ∀ {N} (state : V.VectorAmplitudeState Q N A)
      (positive : Prob.PositiveTotalWeight sourceDivision state) →
      Norm.sumExponentProbabilities sourceDivision state positive ≡ Norm.oneWeight sourceNormal
    normalized = Norm.sumExponentProbabilitiesIsOne sourceDivision sourceNormal
