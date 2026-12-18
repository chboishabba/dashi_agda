module DASHI.Algebra.Quantum.ShorNormalizedCharacterMatrixExact where

-- Reuse the coefficient-polymorphic Fubini and scale laws from the
-- original NS finite Fourier owner. This module does not assume that
-- a source theorem in Lean is an Agda equality.
open import DASHI.Core.Prelude
import Data.Fin.Base as Fin
open import Data.List.Base using (allFin; map)
import DASHI.Physics.Closure.R2P227729BilinearCyclotomicPadCutExact as B
import DASHI.Algebra.Quantum.ShorCyclicPhaseAmplitudeQFTExact as P
import DASHI.Algebra.Quantum.ShorFiniteVectorAmplitudeRegisterExact as V
import DASHI.Algebra.Quantum.ShorCyclicCharacterResolutionExact as R

ops : ∀ {C Q} → P.CyclicPhaseCoefficientAuthority C Q → B.CoefficientOps C
ops A = record
  { zero = P.zeroCoefficient A
  ; add = P.addCoefficient A
  ; multiply = P.multiplyCoefficient A
  }

module Algebra {C Q} (A : P.CyclicPhaseCoefficientAuthority C Q)
    (laws : B.FiniteSumAlgebra (ops A))
    (oneLeft : ∀ x → P.multiplyCoefficient A (P.oneCoefficient A) x ≡ x) where
  infixl 6 _⊕_
  infixl 7 _⊗_
  _⊕_ = P.addCoefficient A
  _⊗_ = P.multiplyCoefficient A
  z = P.zeroCoefficient A
  u = P.oneCoefficient A
  assoc = B.FiniteSumAlgebra.sumMulAssociative laws
  indices = allFin Q

  sum : ∀ {I : Set} → List I → (I → C) → C
  sum = B.sumAll (ops A)

  sumCong : ∀ {I : Set} xs (f g : I → C) →
    (∀ i → f i ≡ g i) → sum xs f ≡ sum xs g
  sumCong = B.sumAllCong (ops A)

  foldAgrees : ∀ f xs → V.sumCoefficients A f xs ≡ sum xs f
  foldAgrees f [] = refl
  foldAgrees f (x ∷ xs) = cong (f x ⊕_) (foldAgrees f xs)

  sumMap : ∀ {I J : Set} (f : I → J) xs g →
    sum (map f xs) g ≡ sum xs (λ x → g (f x))
  sumMap f [] g = refl
  sumMap f (x ∷ xs) g = cong (g (f x) ⊕_) (sumMap f xs g)

  -- Finite diagonal selection on the actual allFin enumeration.
  select : ∀ {n} → Fin.Fin n → Fin.Fin n → C → C
  select Fin.zero Fin.zero v = v
  select Fin.zero (Fin.suc j) v = z
  select (Fin.suc i) Fin.zero v = z
  select (Fin.suc i) (Fin.suc j) v = select i j v

  selectSum : ∀ {n} (i : Fin.Fin n) (v : Fin.Fin n → C) →
    sum (allFin n) (λ j → select i j (v j)) ≡ v i
  selectSum {suc n} Fin.zero v =
    trans (cong (v Fin.zero ⊕_)
      (trans (sumMap Fin.suc (allFin n) (λ j → select Fin.zero j (v j)))
        (B.sumAllZero (ops A) laws (allFin n))))
      (trans (B.FiniteSumAlgebra.sumAddComm laws (v Fin.zero) z)
        (B.FiniteSumAlgebra.sumAddZeroLeft laws (v Fin.zero)))
  selectSum {suc n} (Fin.suc i) v =
    trans (cong (z ⊕_)
      (trans (sumMap Fin.suc (allFin n) (λ j → select (Fin.suc i) j (v j)))
        (selectSum i (λ j → v (Fin.suc j)))))
      (B.FiniteSumAlgebra.sumAddZeroLeft laws (v (Fin.suc i)))

  selectMul : ∀ {n} (i j : Fin.Fin n) v →
    select i j u ⊗ v ≡ select i j v
  selectMul Fin.zero Fin.zero v = oneLeft v
  selectMul Fin.zero (Fin.suc j) v = B.FiniteSumAlgebra.sumMulZeroLeft laws v
  selectMul (Fin.suc i) Fin.zero v = B.FiniteSumAlgebra.sumMulZeroLeft laws v
  selectMul (Fin.suc i) (Fin.suc j) v = selectMul i j v

  Matrix : Set
  Matrix = Fin.Fin Q → Fin.Fin Q → C

  applyMatrix : Matrix → (Fin.Fin Q → C) → Fin.Fin Q → C
  applyMatrix M v i = sum indices (λ j → M i j ⊗ v j)

  product : Matrix → Matrix → Matrix
  product M N i j = sum indices (λ k → M i k ⊗ N k j)

  forward inverse : Matrix
  forward i j = P.normalisation A ⊗ P.phase A i j
  inverse i j = P.normalisation A ⊗ P.inversePhase A i j

  forwardExact : ∀ v i → R.scalarForward A v i ≡ applyMatrix forward v i
  forwardExact v i =
    trans (foldAgrees _ indices)
      (sumCong indices _ _ (λ j →
        sym (assoc (P.normalisation A) (P.phase A i j) (v j))))

  inverseExact : ∀ v i → R.scalarInverse A v i ≡ applyMatrix inverse v i
  inverseExact v i =
    trans (foldAgrees _ indices)
      (sumCong indices _ _ (λ j →
        sym (assoc (P.normalisation A) (P.inversePhase A i j) (v j))))

  composition : ∀ M N v i →
    applyMatrix M (applyMatrix N v) i ≡ applyMatrix (product M N) v i
  composition M N v i =
    trans (sumCong indices _ _ (λ k →
      sym (B.sumAllScaleLeft (ops A) laws (M i k) indices
        (λ j → N k j ⊗ v j))))
      (trans (B.sumAllSwap (ops A) laws indices indices
        (λ k j → M i k ⊗ (N k j ⊗ v j)))
        (sumCong indices _ _ (λ j →
          trans (sumCong indices _ _ (λ k → sym (assoc (M i k) (N k j) (v j))))
            (B.sumAllScaleRight (ops A) laws indices
              (λ k → M i k ⊗ N k j) (v j)))))

  identityAction : ∀ M (h : ∀ i j → M i j ≡ select i j u) v i →
    applyMatrix M v i ≡ v i
  identityAction M h v i =
    trans (sumCong indices _ _ (λ j →
      trans (cong (_⊗ v j) (h i j)) (selectMul i j (v j))))
      (selectSum i v)

  -- Exactly the two normalized matrix identities suffice. The
  -- original scalar-to-vector compiler remains the sole vector owner.
  resolution :
    (left : ∀ i j → product inverse forward i j ≡ select i j u) →
    (right : ∀ i j → product forward inverse i j ≡ select i j u) →
    R.CyclicCharacterResolutionAuthority A
  resolution left right = record
    { inverseAfterForwardAt = λ v i →
        trans (inverseExact (R.scalarForward A v) i)
          (trans (sumCong indices _ _ (λ k →
            cong (inverse i k ⊗_) (forwardExact v k)))
            (trans (composition inverse forward v i)
              (identityAction (product inverse forward) left v i)))
    ; forwardAfterInverseAt = λ v i →
        trans (forwardExact (R.scalarInverse A v) i)
          (trans (sumCong indices _ _ (λ k →
            cong (forward i k ⊗_) (inverseExact v k)))
            (trans (composition forward inverse v i)
              (identityAction (product forward inverse) right v i)))
    }
