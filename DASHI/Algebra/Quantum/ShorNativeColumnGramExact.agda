module DASHI.Algebra.Quantum.ShorNativeColumnGramExact where

-- The original normalized character transform on the original Vec table.
-- Reuse Cut40 matrix action, scalar inversion and NS/YM finite Fubini.
-- No new probability or circuit model.
open import DASHI.Core.Prelude
import Data.Fin.Base as Fin
open import Data.List.Base using (allFin)
import DASHI.Algebra.Quantum.ShorCyclicPhaseAmplitudeQFTExact as P
import DASHI.Algebra.Quantum.ShorNormalizedCharacterMatrixExact as M
import DASHI.Algebra.Quantum.ShorCyclicCharacterResolutionExact as R
import DASHI.Algebra.Quantum.ShorFiniteVectorAmplitudeRegisterExact as V
import DASHI.Physics.Closure.R2P227729BilinearCyclotomicPadCutExact as B
import DASHI.Crypto.ShorFiniteVectorBornWeightsExact as W

module Gram {C Q} (A : P.CyclicPhaseCoefficientAuthority C Q)
  (laws : B.FiniteSumAlgebra (M.ops A))
  (oneLeft : ∀ x → P.multiplyCoefficient A (P.oneCoefficient A) x ≡ x)
  (I : R.CyclicCharacterResolutionAuthority A)
  (star : C → C)
  (starZero : star (P.zeroCoefficient A) ≡ P.zeroCoefficient A)
  (starAdd : ∀ a b → star (P.addCoefficient A a b) ≡
    P.addCoefficient A (star a) (star b))
  (starMul : ∀ a b → star (P.multiplyCoefficient A a b) ≡
    P.multiplyCoefficient A (star a) (star b)) where

  module K = M.Algebra A laws oneLeft
  infixl 6 _⊕_
  infixl 7 _⊗_
  _⊕_ = P.addCoefficient A
  _⊗_ = P.multiplyCoefficient A
  assoc = B.FiniteSumAlgebra.sumMulAssociative laws
  comm = B.FiniteSumAlgebra.sumMulCommutative laws
  z = P.zeroCoefficient A
  indices = allFin Q

  starSum : ∀ {J : Set} (xs : List J) (f : J → C) →
    star (K.sum xs f) ≡ K.sum xs (λ j → star (f j))
  starSum [] f = starZero
  starSum (j ∷ js) f =
    trans (starAdd (f j) (K.sum js f))
      (cong (star (f j) ⊕_) (starSum js f))

  dot : (Fin.Fin Q → C) → (Fin.Fin Q → C) → C
  dot f g = K.sum indices (λ k → star (f k) ⊗ g k)

  dotCong : ∀ f g f' g' → (∀ k → f k ≡ f' k) →
    (∀ k → g k ≡ g' k) → dot f g ≡ dot f' g'
  dotCong f g f' g' hf hg = K.sumCong indices _ _
    (λ k → cong₂ _⊗_ (cong star (hf k)) (hg k))

  module Adjoint (entry : ∀ i k → star (K.forward k i) ≡ K.inverse i k) where

    term : ∀ i k a b → star (K.forward k i ⊗ a) ⊗ b ≡
      star a ⊗ (K.inverse i k ⊗ b)
    term i k a b =
      trans (cong (_⊗ b) (starMul (K.forward k i) a))
        (trans (cong (_⊗ b) (comm (star (K.forward k i)) (star a)))
          (trans (assoc (star a) (star (K.forward k i)) b)
            (cong (λ x → star a ⊗ (x ⊗ b)) (entry i k))))

    expand : ∀ f g k →
      star (K.applyMatrix K.forward f k) ⊗ g k ≡
      K.sum indices (λ i → star (K.forward k i ⊗ f i) ⊗ g k)
    expand f g k =
      trans (cong (_⊗ g k) (starSum indices (λ i → K.forward k i ⊗ f i)))
        (sym (B.sumAllScaleRight (M.ops A) laws indices
          (λ i → star (K.forward k i ⊗ f i)) (g k)))

    contract : ∀ f g i →
      K.sum indices (λ k → star (K.forward k i ⊗ f i) ⊗ g k)
        ≡ star (f i) ⊗ K.applyMatrix K.inverse g i
    contract f g i =
      trans (K.sumCong indices _ _ (λ k → term i k (f i) (g k)))
        (B.sumAllScaleLeft (M.ops A) laws (star (f i)) indices
          (λ k → K.inverse i k ⊗ g k))

    matrixAdjoint : ∀ f g →
      dot (K.applyMatrix K.forward f) g ≡ dot f (K.applyMatrix K.inverse g)
    matrixAdjoint f g =
      trans (K.sumCong indices _ _ (expand f g))
        (trans (B.sumAllSwap (M.ops A) laws indices indices
          (λ k i → star (K.forward k i ⊗ f i) ⊗ g k))
          (K.sumCong indices _ _ (contract f g)))

    scalarAdjoint : ∀ f g → dot (R.scalarForward A f) g ≡ dot f (R.scalarInverse A g)
    scalarAdjoint f g =
      trans (dotCong _ _ _ _ (K.forwardExact f) (λ _ → refl))
        (trans (matrixAdjoint f g)
          (dotCong _ _ _ _ (λ _ → refl) (λ k → sym (K.inverseExact g k))))

    scalarGram : ∀ f g → dot (R.scalarForward A f) (R.scalarForward A g) ≡ dot f g
    scalarGram f g =
      trans (scalarAdjoint f (R.scalarForward A g))
        (dotCong _ _ _ _ (λ _ → refl) (R.inverseAfterForwardAt I g))

    columnGram : ∀ {N} (t : V.AmplitudeTable C Q N)
      (i j : Fin.Fin (suc N)) →
      dot (λ k → V.tableLookup (V.vectorForwardTable A t) k i)
          (λ k → V.tableLookup (V.vectorForwardTable A t) k j) ≡
      dot (λ k → V.tableLookup t k i) (λ k → V.tableLookup t k j)
    columnGram t i j =
      trans (dotCong _ _ _ _ (λ k → R.vectorForwardLookup A t k i)
        (λ k → R.vectorForwardLookup A t k j))
        (scalarGram (λ k → V.tableLookup t k i) (λ k → V.tableLookup t k j))

    -- Transfer the scalar Gram identity to the original finite Born
    -- weight owner; Weight need not be identified with the complex carrier.
    module Born {Weight : Set} (weights : W.CoefficientBornWeightAuthority A Weight)
      (readWeight : C → Weight)
      (readZero : readWeight z ≡ W.zeroWeight weights)
      (readAdd : ∀ a b → readWeight (a ⊕ b) ≡
        W.addWeight weights (readWeight a) (readWeight b))
      (readNorm : ∀ c → readWeight (star c ⊗ c) ≡ W.normSquared weights c) where

      sumRead : ∀ {J : Set} (xs : List J) (f : J → C) →
        readWeight (K.sum xs f) ≡ W.sumWeights weights (λ j → readWeight (f j)) xs
      sumRead [] f = readZero
      sumRead (j ∷ js) f =
        trans (readAdd (f j) (K.sum js f))
          (cong (W.addWeight weights (readWeight (f j))) (sumRead js f))

      weightCong : ∀ {J : Set} (xs : List J) (f g : J → Weight) →
        (∀ j → f j ≡ g j) → W.sumWeights weights f xs ≡ W.sumWeights weights g xs
      weightCong [] f g eq = refl
      weightCong (j ∷ js) f g eq =
        cong₂ (W.addWeight weights) (eq j) (weightCong js f g eq)

      rowRead : ∀ {N} (s : V.VectorAmplitudeState Q N A) k →
        readWeight (K.sum (allFin (suc N))
          (λ j → star (V.tableLookup (V.amplitudeTable s) k j) ⊗
            V.tableLookup (V.amplitudeTable s) k j)) ≡ W.exponentWeight weights s k
      rowRead {N} s k =
        trans (sumRead (allFin (suc N)) _)
          (weightCong (allFin (suc N)) _ _ (λ j → readNorm (V.tableLookup (V.amplitudeTable s) k j)))

      totalRead : ∀ {N} (s : V.VectorAmplitudeState Q N A) →
        readWeight (K.sum indices (λ k → K.sum (allFin (suc N))
          (λ j → star (V.tableLookup (V.amplitudeTable s) k j) ⊗
            V.tableLookup (V.amplitudeTable s) k j))) ≡ W.totalVectorWeight weights s
      totalRead s =
        trans (sumRead indices _) (weightCong indices _ _ (rowRead s))

      columns : ∀ {N} (t : V.AmplitudeTable C Q N) → C
      columns {N} t = K.sum (allFin (suc N)) (λ j →
        dot (λ k → V.tableLookup t k j) (λ k → V.tableLookup t k j))

      totalColumns : ∀ {N} (s : V.VectorAmplitudeState Q N A) →
        W.totalVectorWeight weights s ≡ readWeight (columns (V.amplitudeTable s))
      totalColumns {N} s = trans (sym (totalRead s))
        (cong readWeight (B.sumAllSwap (M.ops A) laws indices (allFin (suc N))
          (λ k j → star (V.tableLookup (V.amplitudeTable s) k j) ⊗
            V.tableLookup (V.amplitudeTable s) k j)))

      totalPreserved : ∀ {N} (s : V.VectorAmplitudeState Q N A) →
        W.totalVectorWeight weights (V.vectorForwardState A s) ≡ W.totalVectorWeight weights s
      totalPreserved {N} (V.vectorAmplitudeState tag t) =
        trans (totalColumns (V.vectorForwardState A (V.vectorAmplitudeState tag t)))
          (trans (cong readWeight (K.sumCong (allFin (suc N)) _ _ (λ j → columnGram t j j)))
            (sym (totalColumns (V.vectorAmplitudeState tag t))))
