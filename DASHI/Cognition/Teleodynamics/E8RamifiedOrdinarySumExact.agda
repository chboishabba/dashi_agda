module DASHI.Cognition.Teleodynamics.E8RamifiedOrdinarySumExact where

-- JMD/DASHI. Classical finite sum reindexing. The actual rank-partition
-- fold is identified with the ordinary ascending Fin sum at every depth.
-- Source-written, not kernel checked.

open import DASHI.Core.Prelude using (Nat; zero; suc; _≡_; refl; cong; cong₂; sym; trans)
import Data.Nat.Base as N
open import Data.Fin.Base as Fin using (Fin; combine; inject+; raise)
  renaming (zero to fzero; suc to fsuc)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_; _/_)
open import Data.Integer.Base using (+_)
import Data.Rational.Tactic.RingSolver as Q
import DASHI.Algebra.BalancedTernaryRankReconstructionExact as B
import DASHI.Cognition.Teleodynamics.E8RamifiedFiniteRankExact as E
import DASHI.Cognition.Teleodynamics.E8RamifiedDepthAverageExact as F
import DASHI.Cognition.Teleodynamics.E8RamifiedAnchorBasisExact as A

sumFin : (n : Nat) → (Fin n → ℚ) → ℚ
sumFin zero f = 0ℚ
sumFin (suc n) f = f fzero + sumFin n (λ i → f (fsuc i))

zeroLeft : (a : ℚ) → 0ℚ + a ≡ a
zeroLeft = Q.solve-∀

zeroRight : (a : ℚ) → a + 0ℚ ≡ a
zeroRight = Q.solve-∀

assoc : (a b c : ℚ) → a + (b + c) ≡ (a + b) + c
assoc = Q.solve-∀

threeInterchange : (a b c x y z : ℚ) →
  ((a + b) + c) + ((x + y) + z) ≡
  ((a + x) + (b + y)) + (c + z)
threeInterchange = Q.solve-∀

threeZero : (0ℚ + 0ℚ) + 0ℚ ≡ 0ℚ
threeZero = refl

sumCong : (n : Nat) (f g : Fin n → ℚ) →
  (∀ i → f i ≡ g i) → sumFin n f ≡ sumFin n g
sumCong zero f g p = refl
sumCong (suc n) f g p =
  cong₂ _+_ (p fzero) (sumCong n _ _ (λ i → p (fsuc i)))

-- Contiguous blocks: these embeddings are the ones used by Fin.combine.
sumSplit : (m n : Nat) (f : Fin (m N.+ n) → ℚ) →
  sumFin (m N.+ n) f ≡
  sumFin m (λ i → f (inject+ n i)) + sumFin n (λ j → f (raise m j))
sumSplit zero n f = sym (zeroLeft (sumFin n f))
sumSplit (suc m) n f =
  trans (cong (f fzero +_) (sumSplit m n (λ i → f (fsuc i))))
    (assoc (f fzero) (sumFin m (λ i → f (fsuc (inject+ n i))))
      (sumFin n (λ j → f (raise (suc m) j))))

sumProduct : (m n : Nat) (f : Fin (m N.* n) → ℚ) →
  sumFin (m N.* n) f ≡
  sumFin m (λ i → sumFin n (λ j → f (combine i j)))
sumProduct zero n f = refl
sumProduct (suc m) n f =
  trans (sumSplit n (m N.* n) f)
    (cong (sumFin n (λ j → f (combine fzero j)) +_)
      (sumProduct m n (λ k → f (raise n k))))

sumThree : (m : Nat) (f g h : Fin m → ℚ) →
  sumFin m (λ i → (f i + g i) + h i) ≡
  (sumFin m f + sumFin m g) + sumFin m h
sumThree zero f g h = sym threeZero
sumThree (suc m) f g h =
  trans (cong (((f fzero + g fzero) + h fzero) +_)
    (sumThree m (λ i → f (fsuc i)) (λ i → g (fsuc i)) (λ i → h (fsuc i))))
    (threeInterchange (f fzero) (g fzero) (h fzero)
      (sumFin m (λ i → f (fsuc i))) (sumFin m (λ i → g (fsuc i)))
      (sumFin m (λ i → h (fsuc i))))

threeLeaf : (a b c : ℚ) → a + (b + (c + 0ℚ)) ≡ (a + b) + c
threeLeaf = Q.solve-∀

sumRadix3 : (m : Nat) (f : Fin (m N.* 3) → ℚ) →
  sumFin (m N.* 3) f ≡
  (sumFin m (λ i → f (combine i E.dNeg)) +
   sumFin m (λ i → f (combine i E.dZer))) +
   sumFin m (λ i → f (combine i E.dPos))
sumRadix3 m f =
  trans (sumProduct m 3 f)
    (trans (sumCong m _ _ (λ i →
      threeLeaf (f (combine i E.dNeg)) (f (combine i E.dZer)) (f (combine i E.dPos))))
      (sumThree m (λ i → f (combine i E.dNeg))
                  (λ i → f (combine i E.dZer))
                  (λ i → f (combine i E.dPos))))

rankSumOrdinary : (n : Nat) (f : E.Flat n) →
  E.sumRank n f ≡ sumFin (B.pow3Right n) f
rankSumOrdinary zero f = sym (zeroRight (f fzero))
rankSumOrdinary (suc n) f =
  trans (cong₂ _+_
    (cong₂ _+_ (rankSumOrdinary n (λ i → f (combine i E.dNeg)))
                (rankSumOrdinary n (λ i → f (combine i E.dZer))))
    (rankSumOrdinary n (λ i → f (combine i E.dPos))))
    (sym (sumRadix3 (B.pow3Right n) f))

innerOrdinary : ∀ {n} (f g : F.Field n) →
  F.inner f g ≡ E.weight n * sumFin (B.pow3Right n) (E.dot f g)
innerOrdinary {n} f g = trans (E.innerFlat f g)
  (cong (E.weight n *_) (rankSumOrdinary n (E.dot f g)))

meanOrdinary : ∀ {n} (f : F.Field n) →
  A.totalMean f ≡ E.weight n * sumFin (B.pow3Right n) (E.flatten f)
meanOrdinary {n} f = trans (E.meanFlat f)
  (cong (E.weight n *_) (rankSumOrdinary n (E.flatten f)))

energyOrdinary : ∀ {n} (f : F.Field n) →
  F.energy f ≡ E.weight n * sumFin (B.pow3Right n) (E.dot f f)
energyOrdinary f = innerOrdinary f f

fibreInnerOrdinary : (f g : F.Field 4) →
  F.inner f g ≡ (+ 1 / 81) * sumFin 81 (E.dot f g)
fibreInnerOrdinary f g = trans (E.fibreInner f g)
  (cong ((+ 1 / 81) *_) (rankSumOrdinary 4 (E.dot f g)))

fibreMeanOrdinary : (f : F.Field 4) →
  A.totalMean f ≡ (+ 1 / 81) * sumFin 81 (E.flatten f)
fibreMeanOrdinary f = trans (E.fibreMean f)
  (cong ((+ 1 / 81) *_) (rankSumOrdinary 4 (E.flatten f)))
