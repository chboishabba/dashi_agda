module DASHI.Biology.SpectralMemoryGroupTranslationExact where

open import DASHI.Core.Prelude using (_≡_; refl; cong₂; _×_; _,_; ⊥)

-- Classical C3 product-group algebra, not original DASHI mathematics.
-- DASHI finite realization for Johl Brown's rotational weight-code proposal.
-- Runtime sibling dashiBRAIN #7; attribution owner SpectralMemoryAttributionExact.

data Trit : Set where
  t0 t1 t2 : Trit

next : Trit → Trit
next t0 = t1
next t1 = t2
next t2 = t0

shift : Trit → Trit → Trit
shift t0 x = x
shift t1 x = next x
shift t2 x = next (next x)

three : {A : Set} → (A → A) → A → A
three f x = f (f (f x))

shiftCube : (a x : Trit) → three (shift a) x ≡ x
shiftCube t0 x = refl
shiftCube t1 t0 = refl
shiftCube t1 t1 = refl
shiftCube t1 t2 = refl
shiftCube t2 t0 = refl
shiftCube t2 t1 = refl
shiftCube t2 t2 = refl

Site : Set
Site = Trit × Trit

translate : Site → Site → Site
translate (a , b) (x , y) = shift a x , shift b y

productTranslationCube : (s x : Site) → three (translate s) x ≡ x
productTranslationCube (a , b) (x , y) =
  cong₂ _,_ (shiftCube a x) (shiftCube b y)

-- A nine-cycle on the same carrier uses a carry between coordinates.
cyclicNext : Site → Site
cyclicNext (a , t0) = a , t1
cyclicNext (a , t1) = a , t2
cyclicNext (a , t2) = next a , t0

cyclicThreeMovesOrigin : three cyclicNext (t0 , t0) ≡ (t1 , t0)
cyclicThreeMovesOrigin = refl

cyclicThreeNotIdentity : three cyclicNext (t0 , t0) ≡ (t0 , t0) → ⊥
cyclicThreeNotIdentity ()

cyclicNotAProductTranslation :
  (s : Site) → ((x : Site) → cyclicNext x ≡ translate s x) → ⊥
cyclicNotAProductTranslation (t0 , t0) eq with eq (t0 , t0)
... | ()
cyclicNotAProductTranslation (t0 , t1) eq with eq (t0 , t2)
... | ()
cyclicNotAProductTranslation (t0 , t2) eq with eq (t0 , t0)
... | ()
cyclicNotAProductTranslation (t1 , b) eq with eq (t0 , t0)
... | ()
cyclicNotAProductTranslation (t2 , b) eq with eq (t0 , t0)
... | ()
