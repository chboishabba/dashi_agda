module DASHI.Mathematics.Complexity.PNPSignedMod6FrontierExact where

-- Classical C6 Fourier algebra. Source-written; kernel acceptance pending.
-- Distinct carrier from the C3 rational character owner; no field structure
-- on Z/6 and no assumption of a low-degree ACC representation.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; -_)
open import Data.Integer.Tactic.RingSolver using (solve)
open import Data.List.Base using ([]; _∷_)

record Pair : Set where
  constructor pair
  field re im : ℤ
open Pair public

pairEq : ∀ {a b c d} → a ≡ c → b ≡ d → pair a b ≡ pair c d
pairEq refl refl = refl

zeroPair onePair : Pair
zeroPair = pair (+ 0) (+ 0)
onePair = pair (+ 1) (+ 0)

add mul : Pair → Pair → Pair
add (pair a b) (pair c d) = pair (a + c) (b + d)
mul (pair a b) (pair c d) = pair (a * c - b * d) (a * d + b * c + b * d)

scale : ℤ → Pair → Pair
scale a (pair b c) = pair (a * b) (a * c)

mulAssoc : ∀ a b c → mul (mul a b) c ≡ mul a (mul b c)
mulAssoc (pair a b) (pair c d) (pair e f) =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))

mulComm : ∀ a b → mul a b ≡ mul b a
mulComm (pair a b) (pair c d) =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ []))

mulAdd : ∀ a b c → mul a (add b c) ≡ add (mul a b) (mul a c)
mulAdd (pair a b) (pair c d) (pair e f) =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))

mulOne : ∀ a → mul onePair a ≡ a
mulOne (pair a b) = pairEq (solve (a ∷ b ∷ [])) (solve (a ∷ b ∷ []))

data R : Set where
  r0 r1 r2 r3 r4 r5 : R

plus times : R → R → R
plus r0 r0 = r0
plus r0 r1 = r1
plus r0 r2 = r2
plus r0 r3 = r3
plus r0 r4 = r4
plus r0 r5 = r5
plus r1 r0 = r1
plus r1 r1 = r2
plus r1 r2 = r3
plus r1 r3 = r4
plus r1 r4 = r5
plus r1 r5 = r0
plus r2 r0 = r2
plus r2 r1 = r3
plus r2 r2 = r4
plus r2 r3 = r5
plus r2 r4 = r0
plus r2 r5 = r1
plus r3 r0 = r3
plus r3 r1 = r4
plus r3 r2 = r5
plus r3 r3 = r0
plus r3 r4 = r1
plus r3 r5 = r2
plus r4 r0 = r4
plus r4 r1 = r5
plus r4 r2 = r0
plus r4 r3 = r1
plus r4 r4 = r2
plus r4 r5 = r3
plus r5 r0 = r5
plus r5 r1 = r0
plus r5 r2 = r1
plus r5 r3 = r2
plus r5 r4 = r3
plus r5 r5 = r4

times r0 r0 = r0
times r0 r1 = r0
times r0 r2 = r0
times r0 r3 = r0
times r0 r4 = r0
times r0 r5 = r0
times r1 r0 = r0
times r1 r1 = r1
times r1 r2 = r2
times r1 r3 = r3
times r1 r4 = r4
times r1 r5 = r5
times r2 r0 = r0
times r2 r1 = r2
times r2 r2 = r4
times r2 r3 = r0
times r2 r4 = r2
times r2 r5 = r4
times r3 r0 = r0
times r3 r1 = r3
times r3 r2 = r0
times r3 r3 = r3
times r3 r4 = r0
times r3 r5 = r3
times r4 r0 = r0
times r4 r1 = r4
times r4 r2 = r2
times r4 r3 = r0
times r4 r4 = r4
times r4 r5 = r2
times r5 r0 = r0
times r5 r1 = r5
times r5 r2 = r4
times r5 r3 = r3
times r5 r4 = r2
times r5 r5 = r1

neg : R → R
neg r0 = r0
neg r1 = r5
neg r2 = r4
neg r3 = r3
neg r4 = r2
neg r5 = r1

phase : R → Pair
phase r0 = pair (+ 1) (+ 0)
phase r1 = pair (+ 0) (+ 1)
phase r2 = pair (- (+ 1)) (+ 1)
phase r3 = pair (- (+ 1)) (+ 0)
phase r4 = pair (+ 0) (- (+ 1))
phase r5 = pair (+ 1) (- (+ 1))

phaseAdd : ∀ a b → mul (phase a) (phase b) ≡ phase (plus a b)
phaseAdd r0 r0 = refl
phaseAdd r0 r1 = refl
phaseAdd r0 r2 = refl
phaseAdd r0 r3 = refl
phaseAdd r0 r4 = refl
phaseAdd r0 r5 = refl
phaseAdd r1 r0 = refl
phaseAdd r1 r1 = refl
phaseAdd r1 r2 = refl
phaseAdd r1 r3 = refl
phaseAdd r1 r4 = refl
phaseAdd r1 r5 = refl
phaseAdd r2 r0 = refl
phaseAdd r2 r1 = refl
phaseAdd r2 r2 = refl
phaseAdd r2 r3 = refl
phaseAdd r2 r4 = refl
phaseAdd r2 r5 = refl
phaseAdd r3 r0 = refl
phaseAdd r3 r1 = refl
phaseAdd r3 r2 = refl
phaseAdd r3 r3 = refl
phaseAdd r3 r4 = refl
phaseAdd r3 r5 = refl
phaseAdd r4 r0 = refl
phaseAdd r4 r1 = refl
phaseAdd r4 r2 = refl
phaseAdd r4 r3 = refl
phaseAdd r4 r4 = refl
phaseAdd r4 r5 = refl
phaseAdd r5 r0 = refl
phaseAdd r5 r1 = refl
phaseAdd r5 r2 = refl
phaseAdd r5 r3 = refl
phaseAdd r5 r4 = refl
phaseAdd r5 r5 = refl

record Hist : Set where
  constructor hist
  field h0 h1 h2 h3 h4 h5 : ℤ
open Hist public

at : Hist → R → ℤ
at h r0 = h0 h
at h r1 = h1 h
at h r2 = h2 h
at h r3 = h3 h
at h r4 = h4 h
at h r5 = h5 h

character : Hist → R → Pair
character h j = add (scale (at h r0) (phase (times j r0))) (add (scale (at h r1) (phase (times j r1))) (add (scale (at h r2) (phase (times j r2))) (add (scale (at h r3) (phase (times j r3))) (add (scale (at h r4) (phase (times j r4))) (add (scale (at h r5) (phase (times j r5))) (zeroPair))))))

back : Hist → R → Pair
back h r = add (mul (phase (neg (times r0 r))) (character h r0)) (add (mul (phase (neg (times r1 r))) (character h r1)) (add (mul (phase (neg (times r2 r))) (character h r2)) (add (mul (phase (neg (times r3 r))) (character h r3)) (add (mul (phase (neg (times r4 r))) (character h r4)) (add (mul (phase (neg (times r5 r))) (character h r5)) (zeroPair))))))

-- Unnormalized exact inverse, no division by a nonunit in Z/6.
inverseExact : ∀ h r → back h r ≡ pair ((+ 6) * at h r) (+ 0)
inverseExact (hist a b c d e f) r0 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
inverseExact (hist a b c d e f) r1 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
inverseExact (hist a b c d e f) r2 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
inverseExact (hist a b c d e f) r3 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
inverseExact (hist a b c d e f) r4 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
inverseExact (hist a b c d e f) r5 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))

rotate : Hist → R → Hist
rotate (hist a b c d e f) r0 = hist a b c d e f
rotate (hist a b c d e f) r1 = hist f a b c d e
rotate (hist a b c d e f) r2 = hist e f a b c d
rotate (hist a b c d e f) r3 = hist d e f a b c
rotate (hist a b c d e f) r4 = hist c d e f a b
rotate (hist a b c d e f) r5 = hist b c d e f a

-- One retired contribution shifts mass and multiplies its character.
retirementExact : ∀ h d j →
  character (rotate h d) j ≡ mul (phase (times j d)) (character h j)
retirementExact (hist a b c d e f) r0 r0 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
retirementExact (hist a b c d e f) r0 r1 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
retirementExact (hist a b c d e f) r0 r2 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
retirementExact (hist a b c d e f) r0 r3 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
retirementExact (hist a b c d e f) r0 r4 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
retirementExact (hist a b c d e f) r0 r5 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
retirementExact (hist a b c d e f) r1 r0 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
retirementExact (hist a b c d e f) r1 r1 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
retirementExact (hist a b c d e f) r1 r2 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
retirementExact (hist a b c d e f) r1 r3 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
retirementExact (hist a b c d e f) r1 r4 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
retirementExact (hist a b c d e f) r1 r5 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
retirementExact (hist a b c d e f) r2 r0 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
retirementExact (hist a b c d e f) r2 r1 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
retirementExact (hist a b c d e f) r2 r2 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
retirementExact (hist a b c d e f) r2 r3 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
retirementExact (hist a b c d e f) r2 r4 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
retirementExact (hist a b c d e f) r2 r5 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
retirementExact (hist a b c d e f) r3 r0 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
retirementExact (hist a b c d e f) r3 r1 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
retirementExact (hist a b c d e f) r3 r2 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
retirementExact (hist a b c d e f) r3 r3 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
retirementExact (hist a b c d e f) r3 r4 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
retirementExact (hist a b c d e f) r3 r5 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
retirementExact (hist a b c d e f) r4 r0 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
retirementExact (hist a b c d e f) r4 r1 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
retirementExact (hist a b c d e f) r4 r2 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
retirementExact (hist a b c d e f) r4 r3 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
retirementExact (hist a b c d e f) r4 r4 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
retirementExact (hist a b c d e f) r4 r5 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
retirementExact (hist a b c d e f) r5 r0 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
retirementExact (hist a b c d e f) r5 r1 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
retirementExact (hist a b c d e f) r5 r2 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
retirementExact (hist a b c d e f) r5 r3 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
retirementExact (hist a b c d e f) r5 r4 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
retirementExact (hist a b c d e f) r5 r5 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))

merge : Hist → Hist → Hist
merge (hist a b c d e f) (hist g h i j k l) =
  hist (a + g) (b + h) (c + i) (d + j) (e + k) (f + l)

mergeExact : ∀ h k j →
  character (merge h k) j ≡ add (character h j) (character k j)
mergeExact (hist a b c d e f) (hist g h i j k l) r0 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ i ∷ j ∷ k ∷ l ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ i ∷ j ∷ k ∷ l ∷ []))
mergeExact (hist a b c d e f) (hist g h i j k l) r1 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ i ∷ j ∷ k ∷ l ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ i ∷ j ∷ k ∷ l ∷ []))
mergeExact (hist a b c d e f) (hist g h i j k l) r2 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ i ∷ j ∷ k ∷ l ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ i ∷ j ∷ k ∷ l ∷ []))
mergeExact (hist a b c d e f) (hist g h i j k l) r3 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ i ∷ j ∷ k ∷ l ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ i ∷ j ∷ k ∷ l ∷ []))
mergeExact (hist a b c d e f) (hist g h i j k l) r4 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ i ∷ j ∷ k ∷ l ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ i ∷ j ∷ k ∷ l ∷ []))
mergeExact (hist a b c d e f) (hist g h i j k l) r5 =
  pairEq (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ i ∷ j ∷ k ∷ l ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ i ∷ j ∷ k ∷ l ∷ []))
