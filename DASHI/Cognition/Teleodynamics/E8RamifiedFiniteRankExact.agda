module DASHI.Cognition.Teleodynamics.E8RamifiedFiniteRankExact where

-- JMD/DASHI. Actual recursive rational Field to existing balanced
-- ternary finite rank. The rank is LST-first, not a lexicographic
-- flattening and not an additive isomorphism of the E8 lattice.
-- Source-written; kernel acceptance pending.

open import DASHI.Core.Prelude using (Nat; zero; suc; _≡_; refl; cong; cong₂; sym; trans)
open import Data.Vec.Base using ([]; _∷_)
open import Data.Fin.Base as Fin using (Fin; combine) renaming (zero to fzero; suc to fsuc)
import Data.Fin.Properties as FinP
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; _/_)
open import Data.Integer.Base using (+_)
import Data.Rational.Tactic.RingSolver as Q
import DASHI.Algebra.Trit as Trit
import DASHI.Algebra.BalancedTernaryFiniteCarrierExact as C
import DASHI.Algebra.BalancedTernaryRankReconstructionExact as B
import DASHI.Cognition.Teleodynamics.E8RamifiedDepthAverageExact as F
import DASHI.Cognition.Teleodynamics.E8RamifiedReferenceReadbackExact as R
import DASHI.Cognition.Teleodynamics.E8RamifiedAnchorBasisExact as A

Flat : Nat → Set
Flat n = Fin (B.pow3Right n) → ℚ

flatten : ∀ {n} → F.Field n → Flat n
flatten {n} f i = R.at f (B.unrankWord n i)

build : ∀ {n} → (R.Address n → ℚ) → F.Field n
build {zero} f = F.scalar (f [])
build {suc n} f = F.branch
  (build (λ xs → f (Trit.neg ∷ xs)))
  (build (λ xs → f (Trit.zer ∷ xs)))
  (build (λ xs → f (Trit.pos ∷ xs)))

atBuild : ∀ {n} (f : R.Address n → ℚ) (xs : R.Address n) →
  R.at (build f) xs ≡ f xs
atBuild f [] = refl
atBuild f (Trit.neg ∷ xs) = atBuild (λ ys → f (Trit.neg ∷ ys)) xs
atBuild f (Trit.zer ∷ xs) = atBuild (λ ys → f (Trit.zer ∷ ys)) xs
atBuild f (Trit.pos ∷ xs) = atBuild (λ ys → f (Trit.pos ∷ ys)) xs

inflate : ∀ {n} → Flat n → F.Field n
inflate f = build (λ xs → f (B.rankWord xs))

inflateFlatten : ∀ {n} (f : F.Field n) → inflate (flatten f) ≡ f
inflateFlatten {n} f = R.fieldExt (inflate (flatten f)) f λ xs →
  trans (atBuild (λ ys → flatten f (B.rankWord ys)) xs)
    (cong (R.at f) (B.unrankRankWord xs))

flattenInflate : ∀ {n} (f : Flat n) (i : Fin (B.pow3Right n)) →
  flatten (inflate f) i ≡ f i
flattenInflate {n} f i =
  trans (atBuild (λ xs → f (B.rankWord xs)) (B.unrankWord n i))
    (cong f (B.rankUnrankWord n i))

flattenAtRank : ∀ {n} (f : F.Field n) (xs : R.Address n) →
  flatten f (B.rankWord xs) ≡ R.at f xs
flattenAtRank f xs = cong (R.at f) (B.unrankRankWord xs)

-- Rank blocks are interleaved (3*i+d) rather than contiguous.
flatNeg flatZer flatPos : ∀ {n} (a b c : F.Field n) (i : Fin (B.pow3Right n)) →
  ℚ
flatNeg a b c i = flatten (F.branch a b c) (combine i fzero)
flatZer a b c i = flatten (F.branch a b c) (combine i (fsuc fzero))
flatPos a b c i = flatten (F.branch a b c) (combine i (fsuc (fsuc fzero)))

flatNegExact : ∀ {n} (a b c : F.Field n) (i : Fin (B.pow3Right n)) →
  flatNeg a b c i ≡ flatten a i
flatNegExact a b c i rewrite FinP.remQuot-combine i (fzero {2}) = refl

flatZerExact : ∀ {n} (a b c : F.Field n) (i : Fin (B.pow3Right n)) →
  flatZer a b c i ≡ flatten b i
flatZerExact a b c i rewrite FinP.remQuot-combine i (fsuc (fzero {1})) = refl

flatPosExact : ∀ {n} (a b c : F.Field n) (i : Fin (B.pow3Right n)) →
  flatPos a b c i ≡ flatten c i
flatPosExact a b c i rewrite FinP.remQuot-combine i (fsuc (fsuc (fzero {0}))) = refl

-- A finite sum over every rank, grouped by the existing remQuot partition.
-- Each rank occurs exactly once by combine-remQuot and remQuot-combine.
sumRank : (n : Nat) → Flat n → ℚ
sumRank zero f = f fzero
sumRank (suc n) f =
  sumRank n (λ i → f (combine i fzero)) +
  sumRank n (λ i → f (combine i (fsuc fzero))) +
  sumRank n (λ i → f (combine i (fsuc (fsuc fzero))))

sumRankCong : (n : Nat) (f g : Flat n) →
  (∀ i → f i ≡ g i) → sumRank n f ≡ sumRank n g
sumRankCong zero f g p = p fzero
sumRankCong (suc n) f g p =
  cong₂ _+_
    (cong₂ _+_
      (sumRankCong n _ _ (λ i → p (combine i fzero)))
      (sumRankCong n _ _ (λ i → p (combine i (fsuc fzero)))))
    (sumRankCong n _ _ (λ i → p (combine i (fsuc (fsuc fzero)))))

weight : Nat → ℚ
weight zero = + 1 / 1
weight (suc n) = F.qThird * weight n

weightedSum : (n : Nat) → Flat n → ℚ
weightedSum n f = weight n * sumRank n f

unitMul : (x : ℚ) → weight zero * x ≡ x
unitMul = Q.solve-∀

meanWeighted : (w x y z : ℚ) →
  F.mean (w * x) (w * y) (w * z) ≡
  (F.qThird * w) * (x + y + z)
meanWeighted = Q.solve-∀

dot : ∀ {n} → F.Field n → F.Field n → Flat n
dot f g i = flatten f i * flatten g i

sumDotNeg : ∀ {n} (a b c d e f : F.Field n) →
  sumRank n (λ i → dot (F.branch a b c) (F.branch d e f) (combine i fzero))
  ≡ sumRank n (dot a d)
sumDotNeg {n} a b c d e f = sumRankCong n _ _ λ i →
  cong₂ _*_ (flatNegExact a b c i) (flatNegExact d e f i)

sumDotZer : ∀ {n} (a b c d e f : F.Field n) →
  sumRank n (λ i → dot (F.branch a b c) (F.branch d e f) (combine i (fsuc fzero)))
  ≡ sumRank n (dot b e)
sumDotZer {n} a b c d e f = sumRankCong n _ _ λ i →
  cong₂ _*_ (flatZerExact a b c i) (flatZerExact d e f i)

sumDotPos : ∀ {n} (a b c d e f : F.Field n) →
  sumRank n (λ i → dot (F.branch a b c) (F.branch d e f) (combine i (fsuc (fsuc fzero))))
  ≡ sumRank n (dot c f)
sumDotPos {n} a b c d e f = sumRankCong n _ _ λ i →
  cong₂ _*_ (flatPosExact a b c i) (flatPosExact d e f i)

innerFlat : ∀ {n} (f g : F.Field n) →
  F.inner f g ≡ weightedSum n (dot f g)
innerFlat (F.scalar a) (F.scalar b) = sym (unitMul (a * b))
innerFlat {suc n} (F.branch a b c) (F.branch d e f)
  rewrite innerFlat a d | innerFlat b e | innerFlat c f
        | sumDotNeg a b c d e f | sumDotZer a b c d e f | sumDotPos a b c d e f =
  meanWeighted (weight n) (sumRank n (dot a d)) (sumRank n (dot b e)) (sumRank n (dot c f))

energyFlat : ∀ {n} (f : F.Field n) →
  F.energy f ≡ weightedSum n (dot f f)
energyFlat f = innerFlat f f

meanFlat : ∀ {n} (f : F.Field n) →
  A.totalMean f ≡ weightedSum n (flatten f)
meanFlat (F.scalar a) = sym (unitMul a)
meanFlat {suc n} (F.branch a b c)
  rewrite meanFlat a | meanFlat b | meanFlat c
        | sumRankCong n (flatNeg a b c) (flatten a) (flatNegExact a b c)
        | sumRankCong n (flatZer a b c) (flatten b) (flatZerExact a b c)
        | sumRankCong n (flatPos a b c) (flatten c) (flatPosExact a b c) =
  meanWeighted (weight n) (sumRank n (flatten a)) (sumRank n (flatten b)) (sumRank n (flatten c))

-- These reduce on the literal original four-trit fibre.
fibreCardinality : B.pow3Right 4 ≡ 81
fibreCardinality = refl

fibreWeight : weight 4 ≡ + 1 / 81
fibreWeight = refl

anchorRank : B.rankWord (A.anchor 4) ≡
  combine (combine (combine (combine fzero (fsuc fzero)) (fsuc fzero)) (fsuc fzero)) (fsuc fzero)
anchorRank = refl

-- The actual anchor readback is transported, not a substitute anchor at rank zero.
referenceFlat : (f : F.Field 4) (xs : R.Address 4) →
  A.read f xs ≡
  (flatten f (B.rankWord xs) - flatten f (B.rankWord (A.anchor 4)))
referenceFlat f xs =
  trans (A.readExact f xs)
    (cong₂ _-_ (sym (flattenAtRank f xs))
      (sym (flattenAtRank f (A.anchor 4))))
