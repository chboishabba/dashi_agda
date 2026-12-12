module DASHI.Algebra.Quantum.ShorDyadicCharacterGeometryExact where

-- Literal Fin Q characters from the actual rational dyadic tower.
-- No matrix identity, primitive-root predicate or character-difference
-- inverse is assumed. Normalization remains a separate scalar weld.
open import DASHI.Core.Prelude
import Data.Fin.Base as Fin
import Data.Fin.Properties as FinP
import DASHI.Algebra.Quantum.ShorDyadicCyclotomicTowerExact as D
import DASHI.Algebra.Quantum.ShorCyclicPhaseAmplitudeQFTExact as P
import DASHI.Algebra.Quantum.ShorNormalizedCharacterMatrixExact as M
import DASHI.Algebra.Quantum.ShorCyclicCharacterCancellationExact as C41
import DASHI.Algebra.Quantum.ShorQuadraticNormalizationExact as QN
import DASHI.Physics.Closure.R2P227729BilinearCyclotomicPadCutExact as B

module Characters (n : Nat) where
  Q = D.order n
  F = D.frame (D.stage n)
  open D.Frame F
  module T = D.Calc F
  r = D.dyadicRoot n
  infixl 6 _⊕_
  infixl 7 _⊗_
  _⊕_ = P.addCoefficient A
  _⊗_ = P.multiplyCoefficient A
  z = P.zeroCoefficient A
  u = P.oneCoefficient A
  pow = T.pow
  assoc = B.FiniteSumAlgebra.sumMulAssociative laws
  comm = B.FiniteSumAlgebra.sumMulCommutative laws

  phase : Fin.Fin Q → Fin.Fin Q → C
  phase i j = pow r (Fin.toℕ j * Fin.toℕ i)

  inverse : Fin.Fin Q → Fin.Fin Q → C
  inverse i j = pow r ((Q ∸ Fin.toℕ i) * Fin.toℕ j)

  raw : P.CyclicPhaseCoefficientAuthority C Q
  raw = P.cyclicPhaseCoefficientAuthority z u _⊕_ _⊗_ u phase inverse

  module K = C41.Algebra raw laws oneLeft cancel

  powOne : ∀ k → pow u k ≡ u
  powOne zero = refl
  powOne (suc k) = trans (oneLeft (pow u k)) (powOne k)

  period : ∀ k → pow r (Q + k) ≡ pow r k
  period k = trans (T.powAdd r Q k)
    (trans (cong (_⊗ pow r k) (D.dyadicFullPower n)) (oneLeft (pow r k)))

  closes : ∀ d → pow (pow r d) Q ≡ u
  closes d = trans (T.powCommute r d Q)
    (trans (cong (λ x → pow x d) (D.dyadicFullPower n)) (powOne d))

  phaseSym : ∀ i j → phase i j ≡ phase j i
  phaseSym i j = cong (pow r) (*-comm (Fin.toℕ j) (Fin.toℕ i))

  inverseProduct : ∀ i k → inverse i k ⊗ phase i k ≡ u
  inverseProduct i k =
    let x = Fin.toℕ i
        y = Fin.toℕ k
    in trans (sym (T.powAdd r ((Q ∸ x) * y) (y * x)))
      (trans (cong (pow r) (trans (cong (((Q ∸ x) * y) +_) (*-comm y x))
        (trans (sym (*-distribʳ-+ y (Q ∸ x) x))
          (cong (_* y) (m∸n+n≡m (FinP.toℕ≤n i))))))
        (trans (cong (pow r) (*-comm Q y))
          (trans (sym (T.powOfPow r Q y))
            (trans (cong (λ a → pow a y) (D.dyadicFullPower n)) (powOne y)))))

  inverseUnique : ∀ a b c → a ⊗ c ≡ u → b ⊗ c ≡ u → a ≡ b
  inverseUnique a b c ha hb =
    trans (sym (T.oneRight a))
      (trans (cong (a ⊗_) (sym hb))
        (trans (sym (assoc a b c))
          (trans (cong (_⊗ c) (comm a b))
            (trans (assoc b a c)
              (trans (cong (b ⊗_) ha) (T.oneRight b))))))

  inverseSym : ∀ i j → inverse i j ≡ inverse j i
  inverseSym i j = inverseUnique _ _ (phase i j) (inverseProduct i j)
    (trans (cong (inverse j i ⊗_) (phaseSym i j)) (inverseProduct j i))

  rho : Fin.Fin Q → Fin.Fin Q → C
  rho i j = pow r ((Q ∸ Fin.toℕ i) + Fin.toℕ j)

  leftPower : ∀ i j k → K.leftPair i j k ≡ pow (rho i j) (Fin.toℕ k)
  leftPower i j k =
    let x = Fin.toℕ i
        y = Fin.toℕ j
        v = Fin.toℕ k
    in trans (sym (T.powAdd r ((Q ∸ x) * v) (y * v)))
      (trans (cong (pow r) (sym (*-distribʳ-+ v (Q ∸ x) y)))
        (trans (cong (pow r) (*-comm ((Q ∸ x) + y) v))
          (sym (T.powOfPow r ((Q ∸ x) + y) v))))

  diagonalRho : ∀ i → rho i i ≡ u
  diagonalRho i = trans (cong (pow r) (m∸n+n≡m (FinP.toℕ≤n i)))
    (D.dyadicFullPower n)

  leftDiagonal : ∀ i k → K.leftPair i i k ≡ u
  leftDiagonal i k = trans (leftPower i i k)
    (trans (cong (λ a → pow a (Fin.toℕ k)) (diagonalRho i)) (powOne (Fin.toℕ k)))

  -- Explicit residue in (0,Q), retaining equality of the actual ratio.
  NontrivialRatio : Fin.Fin Q → Fin.Fin Q → Set
  NontrivialRatio i j = Σ Nat λ d →
    (d ≡ zero → ⊥) × (d < Q) × (rho i j ≡ pow r d)

  ratioApart : ∀ i j → (i ≡ j → ⊥) → NontrivialRatio i j
  ratioApart i j apart with ≤-total (Fin.toℕ i) (Fin.toℕ j)
  ... | inj₁ le =
    let x = Fin.toℕ i
        y = Fin.toℕ j
        d = y ∸ x
        lt = ≤∧≢⇒< le (λ eq → apart (FinP.toℕ-injective eq))
        addr = trans (cong ((Q ∸ x) +_) (sym (m∸n+n≡m le)))
          (trans (cong ((Q ∸ x) +_) (+-comm d x))
            (trans (sym (+-assoc (Q ∸ x) x d))
              (cong (_+ d) (m∸n+n≡m (FinP.toℕ≤n i)))))
    in d , n>0⇒n≢0 (m<n⇒0<n∸m lt) ,
      ≤-<-trans (m∸n≤m y x) (FinP.toℕ<n j) ,
      trans (cong (pow r) addr) (period d)
  ... | inj₂ le =
    let x = Fin.toℕ i
        y = Fin.toℕ j
        d = (Q ∸ x) + y
        lt = ≤∧≢⇒< le (λ eq → apart (FinP.toℕ-injective (sym eq)))
    in d , n>0⇒n≢0 (<-≤-trans (m<n⇒0<n∸m (FinP.toℕ<n i)) (m≤m+n (Q ∸ x) y)) ,
      subst (d <_) (m∸n+n≡m (FinP.toℕ≤n i)) (+-monoʳ-< (Q ∸ x) lt) , refl

  leftClosed : ∀ i j → (i ≡ j → ⊥) → K.ClosedCharacter (K.leftPair i j)
  leftClosed i j apart with ratioApart i j apart
  ... | d , nz , bound , eq with D.characterDifference n d nz bound
  ...   | w , inv = record
    { ratio = pow r d
    ; differenceInverse = w
    ; cycleCloses = closes d
    ; inverseDifference = inv
    ; actualCharacter = λ k → trans (leftPower i j k)
        (cong (λ a → pow a (Fin.toℕ k)) eq)
    }

  left : K.PairGeometry K.leftPair
  left = record { diagonal = leftDiagonal ; offDiagonal = leftClosed }

  rightToLeft : ∀ i j k → K.rightPair i j k ≡ K.leftPair j i k
  rightToLeft i j k =
    trans (cong₂ _⊗_ (phaseSym i k) (inverseSym k j))
      (comm (phase k i) (inverse j k))

  right : K.PairGeometry K.rightPair
  right = record
    { diagonal = λ i k → trans (rightToLeft i i k) (leftDiagonal i k)
    ; offDiagonal = λ i j apart →
        transportClosed i j (leftClosed j i (λ eq → apart (sym eq)))
    }
    where
      transportClosed : ∀ i j → K.ClosedCharacter (K.leftPair j i) →
        K.ClosedCharacter (K.rightPair i j)
      transportClosed i j h = record
        { ratio = K.ClosedCharacter.ratio h
        ; differenceInverse = K.ClosedCharacter.differenceInverse h
        ; cycleCloses = K.ClosedCharacter.cycleCloses h
        ; inverseDifference = K.ClosedCharacter.inverseDifference h
        ; actualCharacter = λ k → trans (rightToLeft i j k)
            (K.ClosedCharacter.actualCharacter h k)
        }

  module Normalize (beta : C)
    (norm : beta ⊗ K.K.sum (K.K.indices) (λ _ → u) ≡ u) where
    module E = QN.Extension raw laws oneLeft cancel beta
    resolution = E.resolution left right norm
    vectorInversion = E.vectorInversion left right norm


  -- The original normalization extension now has a concrete beta witness
  -- at every dyadic depth. No user-supplied root or matrix premise remains.
  beta = D.beta (D.stage n)

  normalizedScale : beta ⊗ K.K.sum K.K.indices (λ _ → u) ≡ u
  normalizedScale =
    trans (cong (beta ⊗_) (T.countSum Q)) (D.scaleLaw (D.stage n))

  module Concrete = Normalize beta normalizedScale
