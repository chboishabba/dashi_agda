module DASHI.Algebra.Quantum.ShorCyclicCharacterCancellationExact where

-- Source genealogy: ShorNormalizedCharacterMatrixExact (Cut 40),
-- NS R2P227729BilinearCyclotomicPadCutExact (finite sum and shuffle),
-- CMP119CosmologyE1ComponentPermutationExact (reindexing by a cycle).
-- Derive cancellation by closing the actual allFin sum, not by assuming
-- an orthogonality or inversion theorem. A concrete scalar realization
-- of the remaining root and inverse-difference witnesses is separate.

open import DASHI.Core.Prelude
import Data.Fin.Base as Fin
import Data.Fin.Properties as FinP
open import Data.List.Base using (allFin)
open import Relation.Nullary using (yes; no)
import DASHI.Physics.Closure.R2P227729BilinearCyclotomicPadCutExact as B
import DASHI.Algebra.Quantum.ShorCyclicPhaseAmplitudeQFTExact as P
import DASHI.Algebra.Quantum.ShorNormalizedCharacterMatrixExact as M
import DASHI.Algebra.Quantum.ShorCyclicCharacterResolutionExact as R
import DASHI.Algebra.Quantum.ShorFiniteVectorAmplitudeRegisterExact as V

module Algebra {C Q} (A : P.CyclicPhaseCoefficientAuthority C Q)
    (laws : B.FiniteSumAlgebra (M.ops A))
    (oneLeft : ∀ x → P.multiplyCoefficient A (P.oneCoefficient A) x ≡ x)
    (addCancel : ∀ a b c →
      P.addCoefficient A a b ≡ P.addCoefficient A a c → b ≡ c) where
  module K = M.Algebra A laws oneLeft
  infixl 6 _⊕_
  infixl 7 _⊗_
  _⊕_ = P.addCoefficient A
  _⊗_ = P.multiplyCoefficient A
  z = P.zeroCoefficient A
  u = P.oneCoefficient A
  alpha = P.normalisation A
  assoc = B.FiniteSumAlgebra.sumAddAssoc laws
  comm = B.FiniteSumAlgebra.sumAddComm laws
  mulAssoc = B.FiniteSumAlgebra.sumMulAssociative laws
  zeroLeft = B.FiniteSumAlgebra.sumAddZeroLeft laws
  zeroRight : ∀ a → a ⊕ z ≡ a
  zeroRight a = trans (comm a z) (zeroLeft a)

  -- Enumerate the SAME allFin as the literal Fourier source.
  prefix : Nat → (Nat → C) → C
  prefix n f = K.sum (allFin n) (λ i → f (Fin.toℕ i))

  front : ∀ n f → prefix (suc n) f ≡ f zero ⊕ prefix n (λ k → f (suc k))
  front n f = cong (f zero ⊕_)
    (K.sumMap Fin.suc (allFin n) (λ i → f (Fin.toℕ i)))

  end : ∀ n f → prefix (suc n) f ≡ prefix n f ⊕ f n
  end zero f = trans (zeroRight (f zero)) (sym (zeroLeft (f zero)))
  end (suc n) f =
    trans (front (suc n) f)
      (trans (cong (f zero ⊕_) (end n (λ k → f (suc k))))
        (trans (sym (assoc (f zero) (prefix n (λ k → f (suc k))) (f (suc n))))
          (cong (_⊕ f (suc n)) (sym (front n f)))))

  -- Closing the cycle makes shifted and original finite sums equal.
  slide : ∀ n f → f n ≡ f zero →
    prefix n (λ k → f (suc k)) ≡ prefix n f
  slide n f closed = addCancel (f zero) _ _
    (trans (sym (front n f))
      (trans (end n f)
        (trans (cong (prefix n f ⊕_) closed) (comm (prefix n f) (f zero)))))

  power : C → Nat → C
  power r zero = u
  power r (suc n) = r ⊗ power r n

  fixedSum : ∀ n r → power r n ≡ u →
    r ⊗ prefix n (power r) ≡ prefix n (power r)
  fixedSum n r closed =
    trans (sym (B.sumAllScaleLeft (M.ops A) laws r (allFin n)
      (λ i → power r (Fin.toℕ i))))
      (slide n (power r) closed)

  -- w is the inverse of r-1, expressed without adding a subtraction
  -- operation to the existing coefficient interface.
  fixedZero : ∀ r w x → w ⊗ r ≡ w ⊕ u → r ⊗ x ≡ x → x ≡ z
  fixedZero r w x differenceInverse fixed = addCancel (w ⊗ x) x z
    (trans (cong (w ⊗ x ⊕_) (sym (oneLeft x)))
      (trans (sym (B.FiniteSumAlgebra.sumMulDistributesRight laws w u x))
        (trans (cong (_⊗ x) (sym differenceInverse))
          (trans (mulAssoc w r x)
            (trans (cong (w ⊗_) fixed) (sym (zeroRight (w ⊗ x))))))))

  cycleZero : ∀ n r w → power r n ≡ u → w ⊗ r ≡ w ⊕ u →
    prefix n (power r) ≡ z
  cycleZero n r w closed inverse =
    fixedZero r w (prefix n (power r)) inverse (fixedSum n r closed)

  record ClosedCharacter (p : Fin.Fin Q → C) : Set where
    field
      ratio differenceInverse : C
      cycleCloses : power ratio Q ≡ u
      inverseDifference : differenceInverse ⊗ ratio ≡ differenceInverse ⊕ u
      actualCharacter : ∀ k → p k ≡ power ratio (Fin.toℕ k)

  characterZero : ∀ p → ClosedCharacter p → K.sum K.indices p ≡ z
  characterZero p h =
    trans (K.sumCong K.indices p _ (ClosedCharacter.actualCharacter h))
      (cycleZero Q (ClosedCharacter.ratio h) (ClosedCharacter.differenceInverse h)
        (ClosedCharacter.cycleCloses h) (ClosedCharacter.inverseDifference h))

  -- Raw phase products in the two ORIGINAL matrix orders.
  leftPair rightPair : Fin.Fin Q → Fin.Fin Q → Fin.Fin Q → C
  leftPair i j k = P.inversePhase A i k ⊗ P.phase A k j
  rightPair i j k = P.phase A i k ⊗ P.inversePhase A k j

  record PairGeometry (p : Fin.Fin Q → Fin.Fin Q → Fin.Fin Q → C) : Set where
    field
      diagonal : ∀ i k → p i i k ≡ u
      offDiagonal : ∀ i j → (i ≡ j → ⊥) → ClosedCharacter (p i j)

  scale : C
  scale = alpha ⊗ alpha

  -- The raw pair sum is scaled by alpha^2, using the original
  -- coefficient shuffle and finite distributivity, not a new DFT.
  productScale : ∀ (f g : Fin.Fin Q → C) →
    K.sum K.indices (λ k → (alpha ⊗ f k) ⊗ (alpha ⊗ g k))
      ≡ scale ⊗ K.sum K.indices (λ k → f k ⊗ g k)
  productScale f g =
    trans (K.sumCong K.indices _ _ (λ k →
      B.productShuffle4 (M.ops A) laws alpha (f k) alpha (g k)))
      (B.sumAllScaleLeft (M.ops A) laws scale K.indices (λ k → f k ⊗ g k))

  selectSame : ∀ {n} (i : Fin.Fin n) → K.select i i u ≡ u
  selectSame Fin.zero = refl
  selectSame (Fin.suc i) = selectSame i

  selectApart : ∀ {n} (i j : Fin.Fin n) → (i ≡ j → ⊥) → K.select i j u ≡ z
  selectApart Fin.zero Fin.zero neq = ⊥-elim (neq refl)
  selectApart Fin.zero (Fin.suc j) neq = refl
  selectApart (Fin.suc i) Fin.zero neq = refl
  selectApart (Fin.suc i) (Fin.suc j) neq =
    selectApart i j (λ eq → neq (cong Fin.suc eq))

  normalizedPair : ∀ p → PairGeometry p →
    scale ⊗ K.sum K.indices (λ _ → u) ≡ u →
    ∀ i j → scale ⊗ K.sum K.indices (p i j) ≡ K.select i j u
  normalizedPair p geo norm i j with FinP._≟_ i j
  ... | yes refl =
    trans (cong (scale ⊗_) (K.sumCong K.indices _ _
      (PairGeometry.diagonal geo i)))
      (trans norm (sym (selectSame i)))
  ... | no neq =
    trans (cong (scale ⊗_) (characterZero (p i j)
      (PairGeometry.offDiagonal geo i j neq)))
      (trans (B.FiniteSumAlgebra.sumMulZeroRight laws scale) (sym (selectApart i j neq)))

  resolution : PairGeometry leftPair → PairGeometry rightPair →
    scale ⊗ K.sum K.indices (λ _ → u) ≡ u →
    R.CyclicCharacterResolutionAuthority A
  resolution left right norm = K.resolution
    (λ i j → trans (productScale (P.inversePhase A i) (λ k → P.phase A k j))
      (normalizedPair leftPair left norm i j))
    (λ i j → trans (productScale (P.phase A i) (λ k → P.inversePhase A k j))
      (normalizedPair rightPair right norm i j))

  vectorInversion : PairGeometry leftPair → PairGeometry rightPair →
    scale ⊗ K.sum K.indices (λ _ → u) ≡ u →
    V.VectorCyclicPhaseInversionAuthority A
  vectorInversion left right norm =
    R.vectorInversionFromCharacterResolution A (resolution left right norm)
