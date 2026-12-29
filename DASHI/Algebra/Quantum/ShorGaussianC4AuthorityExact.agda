module DASHI.Algebra.Quantum.ShorGaussianC4AuthorityExact where

-- Concrete Q(i) instance for Q=4 using the EXISTING Gaussian carrier
-- and C4 character, not a new arbitrary-size coefficient construction.
open import DASHI.Core.Prelude
import Data.Fin.Base as Fin
open import Data.Rational.Base using (0ℚ; normalize)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
import DASHI.Physics.Closure.R2P2C4GaussianFourierCharacterExact as G
import DASHI.Physics.Closure.R2P227729FourGridRetainedQuadraticParetoExact as Four
import DASHI.Physics.Closure.R2P227729BilinearCyclotomicPadCutExact as B
import DASHI.Algebra.Quantum.ShorCyclicPhaseAmplitudeQFTExact as P
import DASHI.Algebra.Quantum.ShorCyclicCharacterResolutionExact as R
import DASHI.Algebra.Quantum.ShorNormalizedCharacterMatrixExact as M
import DASHI.Algebra.Quantum.ShorFiniteVectorAmplitudeRegisterExact as V

toFour : Fin.Fin 4 → Four.FourGridMode
toFour Fin.zero = Four.fourZero
toFour (Fin.suc Fin.zero) = Four.fourPlusOne
toFour (Fin.suc (Fin.suc Fin.zero)) = Four.fourOuterTwo
toFour (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = Four.fourMinusOne

fromFour : Four.FourGridMode → Fin.Fin 4
fromFour Four.fourZero = Fin.zero
fromFour Four.fourPlusOne = Fin.suc Fin.zero
fromFour Four.fourOuterTwo = Fin.suc (Fin.suc Fin.zero)
fromFour Four.fourMinusOne = Fin.suc (Fin.suc (Fin.suc Fin.zero))

finSection : ∀ i → fromFour (toFour i) ≡ i
finSection Fin.zero = refl
finSection (Fin.suc Fin.zero) = refl
finSection (Fin.suc (Fin.suc Fin.zero)) = refl
finSection (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl

fourSection : ∀ i → toFour (fromFour i) ≡ i
fourSection Four.fourZero = refl
fourSection Four.fourPlusOne = refl
fourSection Four.fourOuterTwo = refl
fourSection Four.fourMinusOne = refl

half : G.Gaussian4
half = G.gauss (normalize 1 2) 0ℚ

character : Fin.Fin 4 → Fin.Fin 4 → G.Gaussian4
character k x = G.character4 (toFour k) (toFour x)

authority : P.CyclicPhaseCoefficientAuthority G.Gaussian4 4
authority = P.cyclicPhaseCoefficientAuthority
  G.zeroG G.oneG G._+G_ G._*G_ half character
  (λ x k → G.conjG (character k x))

laws : B.FiniteSumAlgebra (M.ops authority)
laws = record
  { sumAddAssoc = G.scalarAddAssociative
  ; sumAddComm = G.scalarAddCommutative
  ; sumAddZeroLeft = G.scalarAddZeroLeft
  ; sumMulDistributesLeft = G.scalarMulDistributesLeft
  ; sumMulDistributesRight = G.scalarMulDistributesRight
  ; sumMulZeroLeft = G.scalarMulZeroLeft
  ; sumMulAssociative = G.scalarMulAssociative
  ; sumMulCommutative = G.scalarMulCommutative
  ; sumMulZeroRight = G.scalarMulZeroRight
  }

module A = M.Algebra authority laws G.scalarMulOneLeft

-- All 32 scalar matrix entries are closed identities on the original
-- Gaussian carrier. The arbitrary-vector theorem follows from the
-- generic finite-sum proof, not by enumerating coefficient vectors.
left : ∀ i j → A.product A.inverse A.forward i j ≡ A.select i j G.oneG
left Fin.zero Fin.zero = G.gauss-ext solve-∀ solve-∀
left Fin.zero (Fin.suc Fin.zero) = G.gauss-ext solve-∀ solve-∀
left Fin.zero (Fin.suc (Fin.suc Fin.zero)) = G.gauss-ext solve-∀ solve-∀
left Fin.zero (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = G.gauss-ext solve-∀ solve-∀
left (Fin.suc Fin.zero) Fin.zero = G.gauss-ext solve-∀ solve-∀
left (Fin.suc Fin.zero) (Fin.suc Fin.zero) = G.gauss-ext solve-∀ solve-∀
left (Fin.suc Fin.zero) (Fin.suc (Fin.suc Fin.zero)) = G.gauss-ext solve-∀ solve-∀
left (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = G.gauss-ext solve-∀ solve-∀
left (Fin.suc (Fin.suc Fin.zero)) Fin.zero = G.gauss-ext solve-∀ solve-∀
left (Fin.suc (Fin.suc Fin.zero)) (Fin.suc Fin.zero) = G.gauss-ext solve-∀ solve-∀
left (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc Fin.zero)) = G.gauss-ext solve-∀ solve-∀
left (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = G.gauss-ext solve-∀ solve-∀
left (Fin.suc (Fin.suc (Fin.suc Fin.zero))) Fin.zero = G.gauss-ext solve-∀ solve-∀
left (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc Fin.zero) = G.gauss-ext solve-∀ solve-∀
left (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc Fin.zero)) = G.gauss-ext solve-∀ solve-∀
left (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = G.gauss-ext solve-∀ solve-∀

right : ∀ i j → A.product A.forward A.inverse i j ≡ A.select i j G.oneG
right Fin.zero Fin.zero = G.gauss-ext solve-∀ solve-∀
right Fin.zero (Fin.suc Fin.zero) = G.gauss-ext solve-∀ solve-∀
right Fin.zero (Fin.suc (Fin.suc Fin.zero)) = G.gauss-ext solve-∀ solve-∀
right Fin.zero (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = G.gauss-ext solve-∀ solve-∀
right (Fin.suc Fin.zero) Fin.zero = G.gauss-ext solve-∀ solve-∀
right (Fin.suc Fin.zero) (Fin.suc Fin.zero) = G.gauss-ext solve-∀ solve-∀
right (Fin.suc Fin.zero) (Fin.suc (Fin.suc Fin.zero)) = G.gauss-ext solve-∀ solve-∀
right (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = G.gauss-ext solve-∀ solve-∀
right (Fin.suc (Fin.suc Fin.zero)) Fin.zero = G.gauss-ext solve-∀ solve-∀
right (Fin.suc (Fin.suc Fin.zero)) (Fin.suc Fin.zero) = G.gauss-ext solve-∀ solve-∀
right (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc Fin.zero)) = G.gauss-ext solve-∀ solve-∀
right (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = G.gauss-ext solve-∀ solve-∀
right (Fin.suc (Fin.suc (Fin.suc Fin.zero))) Fin.zero = G.gauss-ext solve-∀ solve-∀
right (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc Fin.zero) = G.gauss-ext solve-∀ solve-∀
right (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc Fin.zero)) = G.gauss-ext solve-∀ solve-∀
right (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = G.gauss-ext solve-∀ solve-∀

resolution : R.CyclicCharacterResolutionAuthority authority
resolution = A.resolution left right

vectorInversion : V.VectorCyclicPhaseInversionAuthority authority
vectorInversion = R.vectorInversionFromCharacterResolution authority resolution

zeroCharacter : ∀ k → character k Fin.zero ≡ G.oneG
zeroCharacter Fin.zero = refl
zeroCharacter (Fin.suc Fin.zero) = refl
zeroCharacter (Fin.suc (Fin.suc Fin.zero)) = refl
zeroCharacter (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl

-- The coefficient normalisation is nonzero on this concrete carrier.
halfNonzero : half ≡ G.zeroG → ⊥
halfNonzero ()
