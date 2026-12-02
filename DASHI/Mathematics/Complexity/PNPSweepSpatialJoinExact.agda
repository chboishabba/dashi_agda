module DASHI.Mathematics.Complexity.PNPSweepSpatialJoinExact where

-- Two adjacent intervals; a pass carries an ordinary finite control state
-- and updates both local memories in the declared chronological order.
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans)

record Pass (Q L R : Set) : Set where
  field
    rightward : Bool
    incoming : Q
    leftStep : Q → L → Q × L
    rightStep : Q → R → Q × R
open Pass

step : ∀ {Q L R} → Pass Q L R → L → R → (Q × Q) × (L × R)
step p l r with rightward p
... | true =
  let ml = leftStep p (incoming p) l
      or = rightStep p (proj₁ ml) r
  in ((proj₁ ml , proj₁ or) , (proj₂ ml , proj₂ or))
... | false =
  let mr = rightStep p (incoming p) r
      ol = leftStep p (proj₁ mr) l
  in ((proj₁ mr , proj₁ ol) , (proj₂ ol , proj₂ mr))

-- The input/output equations on the original two intervals determine
-- the internal crossing and both resulting memories.
joinRight : ∀ {Q L R} (p : Pass Q L R) l r m o l′ r′ →
  rightward p ≡ true →
  leftStep p (incoming p) l ≡ (m , l′) →
  rightStep p m r ≡ (o , r′) →
  step p l r ≡ ((m , o) , (l′ , r′))
joinRight p l r m o l′ r′ d h k rewrite d | h | k = refl

joinLeft : ∀ {Q L R} (p : Pass Q L R) l r m o l′ r′ →
  rightward p ≡ false →
  rightStep p (incoming p) r ≡ (m , r′) →
  leftStep p m l ≡ (o , l′) →
  step p l r ≡ ((m , o) , (l′ , r′))
joinLeft p l r m o l′ r′ d h k rewrite d | h | k = refl

trace : ∀ {Q L R} → List (Pass Q L R) → L → R → List (Q × Q)
trace [] l r = []
trace (p ∷ ps) l r =
  proj₁ (step p l r) ∷
  trace ps (proj₁ (proj₂ (step p l r))) (proj₂ (proj₂ (step p l r)))

data Fits {Q L R : Set} : List (Pass Q L R) → L → R → List (Q × Q) → Set where
  done : ∀ {l r} → Fits [] l r []
  next : ∀ {p ps l r m o l′ r′ cs} →
    step p l r ≡ ((m , o) , (l′ , r′)) →
    Fits ps l′ r′ cs →
    Fits (p ∷ ps) l r ((m , o) ∷ cs)

traceExact : ∀ {Q L R} {ps : List (Pass Q L R)} {l r cs} →
  Fits ps l r cs → trace ps l r ≡ cs
traceExact done = refl
traceExact (next e rest) rewrite e = cong (_ ∷_) (traceExact rest)

unique : ∀ {Q L R} {ps : List (Pass Q L R)} {l r cs ds} →
  Fits ps l r cs → Fits ps l r ds → cs ≡ ds
unique f g = trans (sym (traceExact f)) (traceExact g)
