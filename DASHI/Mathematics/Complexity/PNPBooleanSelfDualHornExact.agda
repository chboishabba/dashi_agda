{-# OPTIONS --safe #-}
module DASHI.Mathematics.Complexity.PNPBooleanSelfDualHornExact where

-- Johl Brown / DASHI source-specific palette obstruction.
-- Classical Boolean polymorphism / Schaefer characterization credited.
-- Proves the majority closure itself, not the external CSP characterization.
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Bool.Base using (Bool; false; true; not; _∧_; _∨_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (subst; sym)

Bits : Nat → Set
Bits n = Vec Bool n

complement : ∀ {n} → Bits n → Bits n
complement [] = []
complement (x ∷ xs) = not x ∷ complement xs

meet join : ∀ {n} → Bits n → Bits n → Bits n
meet [] [] = []
meet (x ∷ xs) (y ∷ ys) = (x ∧ y) ∷ meet xs ys
join [] [] = []
join (x ∷ xs) (y ∷ ys) = (x ∨ y) ∷ join xs ys

majority : ∀ {n} → Bits n → Bits n → Bits n → Bits n
majority x y z = join (meet x y) (join (meet y z) (meet z x))

SelfDual : ∀ {n} → (Bits n → Set) → Set
SelfDual R = ∀ {x} → R x → R (complement x)

MeetClosed : ∀ {n} → (Bits n → Set) → Set
MeetClosed R = ∀ {x y} → R x → R y → R (meet x y)

JoinClosed : ∀ {n} → (Bits n → Set) → Set
JoinClosed R = ∀ {x y} → R x → R y → R (join x y)

MajorityClosed : ∀ {n} → (Bits n → Set) → Set
MajorityClosed R = ∀ {x y z} → R x → R y → R z → R (majority x y z)

deMorganBit : ∀ x y → not (not x ∧ not y) ≡ (x ∨ y)
deMorganBit false false = refl
deMorganBit false true = refl
deMorganBit true false = refl
deMorganBit true true = refl

deMorgan : ∀ {n} (x y : Bits n) →
  complement (meet (complement x) (complement y)) ≡ join x y
deMorgan [] [] = refl
deMorgan (x ∷ xs) (y ∷ ys)
  rewrite deMorganBit x y | deMorgan xs ys = refl

dualMeetJoin : ∀ {n} {R : Bits n → Set} →
  SelfDual R → MeetClosed R → JoinClosed R
dualMeetJoin {R = R} dual closed {x} {y} hx hy =
  subst R (deMorgan x y) (dual (closed (dual hx) (dual hy)))

dualMeetMajority : ∀ {n} {R : Bits n → Set} →
  SelfDual R → MeetClosed R → MajorityClosed R
dualMeetMajority dual closed hx hy hz =
  dualMeetJoin dual closed (closed hx hy)
    (dualMeetJoin dual closed (closed hy hz) (closed hz hx))

flipBit : Bool → Bool → Bool
flipBit false x = x
flipBit true x = not x

flipBits : ∀ {n} → Bits n → Bits n → Bits n
flipBits [] [] = []
flipBits (f ∷ fs) (x ∷ xs) = flipBit f x ∷ flipBits fs xs

flipNotBit : ∀ f x → flipBit f (not x) ≡ not (flipBit f x)
flipNotBit false x = refl
flipNotBit true false = refl
flipNotBit true true = refl

flipNot : ∀ {n} (f x : Bits n) →
  flipBits f (complement x) ≡ complement (flipBits f x)
flipNot [] [] = refl
flipNot (f ∷ fs) (x ∷ xs)
  rewrite flipNotBit f x | flipNot fs xs = refl

flipTwiceBit : ∀ f x → flipBit f (flipBit f x) ≡ x
flipTwiceBit false x = refl
flipTwiceBit true false = refl
flipTwiceBit true true = refl

flipTwice : ∀ {n} (f x : Bits n) → flipBits f (flipBits f x) ≡ x
flipTwice [] [] = refl
flipTwice (f ∷ fs) (x ∷ xs)
  rewrite flipTwiceBit f x | flipTwice fs xs = refl

majorityBit : Bool → Bool → Bool → Bool
majorityBit x y z = (x ∧ y) ∨ ((y ∧ z) ∨ (z ∧ x))

flipMajorityBit : ∀ f x y z →
  flipBit f (majorityBit x y z) ≡
  majorityBit (flipBit f x) (flipBit f y) (flipBit f z)
flipMajorityBit false x y z = refl
flipMajorityBit true false false false = refl
flipMajorityBit true false false true = refl
flipMajorityBit true false true false = refl
flipMajorityBit true false true true = refl
flipMajorityBit true true false false = refl
flipMajorityBit true true false true = refl
flipMajorityBit true true true false = refl
flipMajorityBit true true true true = refl

flipMajority : ∀ {n} (f x y z : Bits n) →
  flipBits f (majority x y z) ≡
  majority (flipBits f x) (flipBits f y) (flipBits f z)
flipMajority [] [] [] [] = refl
flipMajority (f ∷ fs) (x ∷ xs) (y ∷ ys) (z ∷ zs)
  rewrite flipMajorityBit f x y z | flipMajority fs xs ys zs = refl

Oriented : ∀ {n} → (Bits n → Set) → Bits n → Bits n → Set
Oriented R f x = R (flipBits f x)

orientedDual : ∀ {n} {R : Bits n → Set} (f : Bits n) →
  SelfDual R → SelfDual (Oriented R f)
orientedDual {R = R} f dual {x} hx =
  subst R (sym (flipNot f x)) (dual hx)

roundtripMajority : ∀ {n} (f x y z : Bits n) →
  flipBits f (majority (flipBits f x) (flipBits f y) (flipBits f z)) ≡
  majority x y z
roundtripMajority f x y z
  rewrite flipMajority f (flipBits f x) (flipBits f y) (flipBits f z)
        | flipTwice f x | flipTwice f y | flipTwice f z = refl

-- The actual obstruction: no coordinate orientation can make a self-dual
-- relation meet-closed without the original relation being majority-closed.
selfDualRenamedMeetMajority : ∀ {n} {R : Bits n → Set} (f : Bits n) →
  SelfDual R → MeetClosed (Oriented R f) → MajorityClosed R
selfDualRenamedMeetMajority {R = R} f dual closed {x} {y} {z} hx hy hz =
  subst R (roundtripMajority f x y z)
    (dualMeetMajority (orientedDual f dual) closed
      (subst R (sym (flipTwice f x)) hx)
      (subst R (sym (flipTwice f y)) hy)
      (subst R (sym (flipTwice f z)) hz))
