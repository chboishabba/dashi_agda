module DASHI.Cognition.Teleodynamics.E8RamifiedAnchorBasisExact where

-- JMD/DASHI. Classical polarization and finite linear reconstruction.
-- Actual original Field, normalized average and point reference owner.
-- Per-fibre signed contrasts, not two separately charged point queries.
-- Source-written; kernel acceptance pending.

open import DASHI.Core.Prelude using (Nat; zero; suc; _≡_; refl; cong; sym; trans)
open import Data.Vec.Base using (Vec; []; _∷_)
open import DASHI.Algebra.Trit using (Trit; neg; zer; pos)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_)
import Data.Rational.Tactic.RingSolver as Q
import DASHI.Cognition.Teleodynamics.E8RamifiedDepthAverageExact as F
import DASHI.Cognition.Teleodynamics.E8RamifiedReferenceReadbackExact as R

totalMean : ∀ {n} → F.Field n → ℚ
totalMean (F.scalar a) = a
totalMean (F.branch a b c) = F.mean (totalMean a) (totalMean b) (totalMean c)

totalMeanLast : ∀ {n} (f : F.Field (suc n)) →
  totalMean (F.meanLast f) ≡ totalMean f
totalMeanLast {zero} (F.branch (F.scalar a) (F.scalar b) (F.scalar c)) = refl
totalMeanLast {suc n} (F.branch a b c)
  rewrite totalMeanLast a | totalMeanLast b | totalMeanLast c = refl

mulSub : (a b c : ℚ) → a * (b - c) ≡ a * b - a * c
mulSub = Q.solve-∀

innerSub : ∀ {n} (f g h : F.Field n) →
  F.inner f (F.zip _-_ g h) ≡ F.inner f g - F.inner f h
innerSub (F.scalar a) (F.scalar b) (F.scalar c) = mulSub a b c
innerSub (F.branch a b c) (F.branch d e f) (F.branch g h i)
  rewrite innerSub a d g | innerSub b e h | innerSub c f i =
    F.meanDifference (F.inner a d) (F.inner b e) (F.inner c f)
                     (F.inner a g) (F.inner b h) (F.inner c i)

anchor : (n : Nat) → Vec Trit n
anchor zero = []
anchor (suc n) = zer ∷ anchor n

reference : ∀ {n} → Vec Trit n → F.Field n
reference {n} x = F.zip _-_ (R.reference x R.unit) (R.reference (anchor n) R.unit)

read : ∀ {n} → F.Field n → Vec Trit n → ℚ
read f x = R.contrast f (reference x)

readExact : ∀ {n} (f : F.Field n) (x : Vec Trit n) →
  read f x ≡ R.at f x - R.at f (anchor n)
readExact {n} f x
  rewrite R.contrastExact f (reference x)
        | innerSub f (R.reference x R.unit) (R.reference (anchor n) R.unit)
        | R.referenceInner f x R.unit | R.referenceInner f (anchor n) R.unit
        | R.unitScale (R.at f x) | R.unitScale (R.at f (anchor n)) = refl

meanDiffConstant : ∀ {n} (f g : F.Field n) c →
  (∀ x → R.at f x - R.at g x ≡ c) →
  totalMean f - totalMean g ≡ c
meanDiffConstant (F.scalar a) (F.scalar b) c p = p []
meanDiffConstant (F.branch a b d) (F.branch e f g) c p =
  trans (sym (F.meanDifference (totalMean a) (totalMean b) (totalMean d)
                              (totalMean e) (totalMean f) (totalMean g)))
    (meanFinish (totalMean a - totalMean e) (totalMean b - totalMean f)
      (totalMean d - totalMean g)
      (meanDiffConstant a e c (λ x → p (neg ∷ x)))
      (meanDiffConstant b f c (λ x → p (zer ∷ x)))
      (meanDiffConstant d g c (λ x → p (pos ∷ x))))
  where
  meanFinish : (u v w : ℚ) → u ≡ c → v ≡ c → w ≡ c → F.mean u v w ≡ c
  meanFinish .c .c .c refl refl refl = F.meanConstant c

-- Rearrange equal anchor-relative coordinates into a constant difference.
rearrange : (a b c d : ℚ) → a - c ≡ (a - b) - (c - d) + (b - d)
rearrange = Q.solve-∀

sameResidual : (a b : ℚ) → a - a + b ≡ b
sameResidual = Q.solve-∀

differenceZero : (a b : ℚ) → a ≡ b + (a - b)
differenceZero a b = sym (F.scalarReopen a b)

zeroRight : (a : ℚ) → a + 0ℚ ≡ a
zeroRight = Q.solve-∀

anchorSeparate : ∀ {n} (f g : F.Field n) →
  totalMean f ≡ totalMean g →
  (∀ x → read f x ≡ read g x) → f ≡ g
anchorSeparate {n} f g meanSame same = R.fieldExt f g point
  where
  delta : ℚ
  delta = R.at f (anchor n) - R.at g (anchor n)

  relative : ∀ x → R.at f x - R.at f (anchor n) ≡ R.at g x - R.at g (anchor n)
  relative x = trans (sym (readExact f x)) (trans (same x) (readExact g x))

  constant : ∀ x → R.at f x - R.at g x ≡ delta
  constant x =
    trans (rearrange (R.at f x) (R.at f (anchor n)) (R.at g x) (R.at g (anchor n)))
      (trans (cong (λ v → v - (R.at g x - R.at g (anchor n)) + delta) (relative x))
        (sameResidual (R.at g x - R.at g (anchor n)) delta))

  deltaZero : delta ≡ 0ℚ
  deltaZero = trans (sym (meanDiffConstant f g delta constant))
    (trans (cong (λ v → v - totalMean g) meanSame) (F.selfDifference (totalMean g)))

  point : ∀ x → R.at f x ≡ R.at g x
  point x = trans (differenceZero (R.at f x) (R.at g x))
    (trans (cong (λ v → R.at g x + v) (trans (constant x) deltaZero))
      (zeroRight (R.at g x)))

slice : ∀ {n} → Vec Trit n → F.Field (suc (suc (suc (suc n)))) → F.Field 4
slice [] f = f
slice (neg ∷ xs) (F.branch a b c) = slice xs a
slice (zer ∷ xs) (F.branch a b c) = slice xs b
slice (pos ∷ xs) (F.branch a b c) = slice xs c

avg4 : ∀ {n} → F.Field (suc (suc (suc (suc n)))) → F.Field n
avg4 f = F.meanLast (F.meanLast (F.meanLast (F.meanLast f)))

meanSlice : ∀ {n} (f : F.Field (suc (suc (suc (suc n))))) (x : Vec Trit n) →
  R.at (avg4 f) x ≡ totalMean (slice x f)
meanSlice {zero} f [] =
  trans (totalMeanLast (F.meanLast (F.meanLast (F.meanLast f))))
    (trans (totalMeanLast (F.meanLast (F.meanLast f)))
      (trans (totalMeanLast (F.meanLast f)) (totalMeanLast f)))
meanSlice {suc n} (F.branch a b c) (neg ∷ xs) = meanSlice a xs
meanSlice {suc n} (F.branch a b c) (zer ∷ xs) = meanSlice b xs
meanSlice {suc n} (F.branch a b c) (pos ∷ xs) = meanSlice c xs

sliceExt : ∀ {n} (f g : F.Field (suc (suc (suc (suc n))))) →
  (∀ x → slice x f ≡ slice x g) → f ≡ g
sliceExt {zero} f g p = p []
sliceExt {suc n} (F.branch a b c) (F.branch d e f) p
  rewrite sliceExt a d (λ x → p (neg ∷ x))
        | sliceExt b e (λ x → p (zer ∷ x))
        | sliceExt c f (λ x → p (pos ∷ x)) = refl

fullFibreSeparation : ∀ {n} (f g : F.Field (suc (suc (suc (suc n))))) →
  avg4 f ≡ avg4 g →
  (∀ x y → read (slice x f) y ≡ read (slice x g) y) → f ≡ g
fullFibreSeparation f g coarse same = sliceExt f g λ x →
  anchorSeparate (slice x f) (slice x g)
    (trans (sym (meanSlice f x)) (trans (cong (λ v → R.at v x) coarse) (meanSlice g x)))
    (same x)

ramifiedSeparation : ∀ {n} (f g : F.WaveLevel (suc n)) →
  F.average {n} f ≡ F.average {n} g →
  (∀ x y → read (slice x f) y ≡ read (slice x g) y) → f ≡ g
ramifiedSeparation = fullFibreSeparation
