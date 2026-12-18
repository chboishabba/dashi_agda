module DASHI.Moonshine.MathieuSignedReflectionNineDefectExact where

-- Constructive C2 block transport. Original signed fine-sheet and X6
-- source orbit census is independently executed; full native enumeration
-- remains pending. No S3 or Monster intertwiner is asserted.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Data.Product using (_×_; _,_)
open import Data.Integer using (ℤ; _+_; _-_; _*_; +_)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂)
import DASHI.Moonshine.MathieuDecimalPointed729BidiExact as Source
import DASHI.Moonshine.Monster3BFiniteHeisenbergGeneratorsExact as G
import DASHI.Moonshine.Monster3BFiniteHeisenbergCentralExtensionExact as H
import DASHI.Moonshine.Monster3BPointed720729AffineProjectorCutExact as Plane
open import DASHI.Algebra.Trit using (Trit; zer; pos; neg)

Pair : Set
Pair = ℤ × ℤ

swap : Pair → Pair
swap (a , b) = b , a

signedFixed : Pair → Pair
signedFixed (a , b) = a , (+ 0 - + 1) * b

forward : Pair → Pair
forward (a , b) = a + b , a + (+ 0 - + 1) * b

-- Twice the rational inverse. Do not hide the factor 2.
backTwice : Pair → Pair
backTwice = forward

double : Pair → Pair
double (a , b) = (+ 2) * a , (+ 2) * b

plusMinus : ∀ a b → (a + b) + (a + (+ 0 - + 1) * b) ≡ (+ 2) * a
plusMinus a b = solve 2 (λ a b → (a :+ b) :+ (a :+ con (+ 0 - + 1) :* b)
  := con (+ 2) :* a) refl a b

minusPlus : ∀ a b → (a + b) + (+ 0 - + 1) * (a + (+ 0 - + 1) * b) ≡ (+ 2) * b
minusPlus a b = solve 2 (λ a b →
  (a :+ b) :+ con (+ 0 - + 1) :* (a :+ con (+ 0 - + 1) :* b)
  := con (+ 2) :* b) refl a b

forwardBack : ∀ v → forward (backTwice v) ≡ double v
forwardBack (a , b) = cong₂ _,_ (plusMinus a b) (minusPlus a b)

backForward : ∀ v → backTwice (forward v) ≡ double v
backForward = forwardBack

forwardIntertwines : ∀ v → forward (signedFixed v) ≡ swap (forward v)
forwardIntertwines (a , b) = cong₂ _,_
  (solve 2 (λ a b → a :+ con (+ 0 - + 1) :* b := a :+ con (+ 0 - + 1) :* b) refl a b)
  (solve 2 (λ a b → a :+ con (+ 0 - + 1) :* (con (+ 0 - + 1) :* b) := a :+ b) refl a b)

backIntertwines : ∀ v → backTwice (swap v) ≡ signedFixed (backTwice v)
backIntertwines (a , b) = cong₂ _,_
  (solve 2 (λ a b → b :+ a := a :+ b) refl a b)
  (solve 2 (λ a b → b :+ con (+ 0 - + 1) :* a
    := con (+ 0 - + 1) :* (a :+ con (+ 0 - + 1) :* b)) refl a b)

-- Actual X6 involution, not an invented D4 lift.
negInvol : ∀ t → G.negate3 (G.negate3 t) ≡ t
negInvol zer = refl
negInvol pos = refl
negInvol neg = refl

x6Invol : ∀ x → H.negX6 (H.negX6 x) ≡ x
x6Invol (G.x6 a b c d e f)
  rewrite negInvol a | negInvol b | negInvol c | negInvol d | negInvol e | negInvol f = refl

planePreserved : ∀ x → Plane.chosenNinePlane x → Plane.chosenNinePlane (H.negX6 x)
planePreserved x ((a , b) , (c , d))
  rewrite a | b | c | d = ((refl , refl) , (refl , refl))

planeReflectedBack : ∀ x → Plane.chosenNinePlane (H.negX6 x) → Plane.chosenNinePlane x
planeReflectedBack x p with planePreserved (H.negX6 x) p
... | q rewrite x6Invol x = q

-- These consume original character multiplicities. The paired-block
-- counts below are independent finite census targets, not kernel census.
import Data.Nat.Base as N
plusCompleted : N._+_ Source.trivialA1 5 ≡ 360
plusCompleted = refl
minusCompleted : N._+_ Source.signA1 4 ≡ 360
minusCompleted = refl
pairedBlocks : N._+_ (N._+_ 348 4) 8 ≡ 360
pairedBlocks = refl
