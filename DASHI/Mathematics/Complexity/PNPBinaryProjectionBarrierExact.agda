{-# OPTIONS --safe #-}
module DASHI.Mathematics.Complexity.PNPBinaryProjectionBarrierExact where

open import DASHI.Core.Prelude using
  (Bool; true; false; List; []; _∷_; Σ; _,_; _×_; ⊥; _≡_; refl; sym; trans)

-- Classical bijunctive majority closure (Schaefer, STOC 1978).
-- DASHI specialization: exclude an exact binary projection onto original
-- cover coordinates when three admitted covers have empty majority.
-- The executable cyclic incidence family is a separate concrete owner.

majority : Bool → Bool → Bool → Bool
majority false false c = false
majority false true c = c
majority true false c = c
majority true true c = true

negate : Bool → Bool
negate false = true
negate true = false

majority13 : (b : Bool) → majority true b true ≡ true
majority13 false = refl
majority13 true = refl

majority23 : (a : Bool) → majority a true true ≡ true
majority23 false = refl
majority23 true = refl

negateMajority : (a b c : Bool) →
  negate (majority a b c) ≡ majority (negate a) (negate b) (negate c)
negateMajority false false c = refl
negateMajority false true c = refl
negateMajority true false c = refl
negateMajority true true c = refl

data Or : Bool → Bool → Set where
  left : ∀ {b} → Or true b
  right : ∀ {a} → Or a true

majorityOr : ∀ {a b c d e f} →
  Or a d → Or b e → Or c f →
  Or (majority a b c) (majority d e f)
majorityOr left left p = left
majorityOr {b = b} left right left rewrite majority13 b = left
majorityOr {d = d} left right right rewrite majority23 d = right
majorityOr {a = a} right left left rewrite majority23 a = left
majorityOr {e = e} right left right rewrite majority13 e = right
majorityOr right right p = right

data Literal (V : Set) : Set where
  pos neg : V → Literal V

Assignment : Set → Set
Assignment V = V → Bool

Clause : Set → Set
Clause V = Literal V × Literal V

eval : ∀ {V} → Literal V → Assignment V → Bool
eval (pos v) w = w v
eval (neg v) w = negate (w v)

combine : ∀ {V} → Assignment V → Assignment V → Assignment V → Assignment V
combine x y z v = majority (x v) (y v) (z v)

evalMajority : ∀ {V} (l : Literal V) (x y z : Assignment V) →
  eval l (combine x y z) ≡ majority (eval l x) (eval l y) (eval l z)
evalMajority (pos v) x y z = refl
evalMajority (neg v) x y z = negateMajority (x v) (y v) (z v)

Satisfies : ∀ {V} → Clause V → Assignment V → Set
Satisfies (a , b) w = Or (eval a w) (eval b w)

clauseMajority : ∀ {V} (c : Clause V) (x y z : Assignment V) →
  Satisfies c x → Satisfies c y → Satisfies c z →
  Satisfies c (combine x y z)
clauseMajority (a , b) x y z p q r
  rewrite evalMajority a x y z | evalMajority b x y z =
  majorityOr p q r

data Sat {V : Set} (w : Assignment V) : List (Clause V) → Set where
  nil : Sat w []
  cons : ∀ {c F} → Satisfies c w → Sat w F → Sat w (c ∷ F)

formulaMajority : ∀ {V} {F : List (Clause V)} {x y z : Assignment V} →
  Sat x F → Sat y F → Sat z F → Sat (combine x y z) F
formulaMajority nil nil nil = nil
formulaMajority {x = x} {y = y} {z = z}
  (cons {c = c} p ps) (cons q qs) (cons r rs) =
  cons (clauseMajority c x y z p q r) (formulaMajority ps qs rs)

falseNotTrue : false ≡ true → ⊥
falseNotTrue ()

-- V may contain any auxiliary Boolean coordinates. Only the distinguished
-- original coordinates need to have empty majority. The output assumption
-- requires that every projected admitted cover selects an original column.
-- The majority of the three complete lifts violates that assumption.
noEmptyProjection : ∀ {V} (Original : V → Set)
  (F : List (Clause V)) (x y z : Assignment V) →
  Sat x F → Sat y F → Sat z F →
  ((v : V) → Original v → combine x y z v ≡ false) →
  ((w : Assignment V) → Sat w F →
    Σ V (λ v → Original v × (w v ≡ true))) →
  ⊥
noEmptyProjection Original F x y z px py pz empty nonempty
  with nonempty (combine x y z) (formulaMajority px py pz)
... | v , (original , chosen) =
  falseNotTrue (trans (sym (empty v original)) chosen)
