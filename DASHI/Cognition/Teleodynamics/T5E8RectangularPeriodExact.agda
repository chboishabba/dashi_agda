module DASHI.Cognition.Teleodynamics.T5E8RectangularPeriodExact where

-- Johl Brown / DASHI: exact rectangular image witnesses at EVERY depth
-- on the original Fourier Smith pair and actual E8 refinement chart.
-- Classical Smith normal form / Eisenstein ramification prior art.
-- Source-written, not kernel checked. No independent ternary group law.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.Integer using (ℤ; +_; -[1+_]; _+_; _*_)
open import Data.Product using (_×_; _,_; Σ)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; con; _:+_; _:*_; _:=_)
import DASHI.Analysis.GeometricFourierPackedAlgebraExact as A
import DASHI.Analysis.GeometricFourierRamifiedDigitInductionExact as R
import DASHI.Cognition.Teleodynamics.T5E8RamifiedHistoryExact as H

three : ℤ
three = + 3

evenDepth : Nat → Nat
evenDepth zero = zero
evenDepth (suc n) = suc (suc (evenDepth n))

pow3 : Nat → ℤ
pow3 zero = + 1
pow3 (suc n) = three * pow3 n

rect : ℤ → ℤ → R.Pair → R.Pair
rect a b (x , y) = (a * x) , (b * y)

-- L²=3W, W=[[-1,1],[-3,2]], det W=1.
W Winv U Uinv : R.Pair → R.Pair
W (x , y) = A.sub y x , ((-[1+ 2 ]) * x + (+ 2) * y)
Winv (x , y) = ((+ 2) * x + A.minusOne * y) ,
                 (three * x + A.minusOne * y)
U (x , y) = y , A.sub y x
Uinv (x , y) = A.sub x y , x

wLeft : ∀ p → Winv (W p) ≡ p
wLeft (x , y) = cong₂ _,_
  (solve 2 (λ x y → con (+ 2) :* (y :+ con A.minusOne :* x) :+
    con A.minusOne :* (con (-[1+ 2 ]) :* x :+ con (+ 2) :* y) := x) refl x y)
  (solve 2 (λ x y → con three :* (y :+ con A.minusOne :* x) :+
    con A.minusOne :* (con (-[1+ 2 ]) :* x :+ con (+ 2) :* y) := y) refl x y)

wRight : ∀ p → W (Winv p) ≡ p
wRight (x , y) = cong₂ _,_
  (solve 2 (λ x y → (con three :* x :+ con A.minusOne :* y) :+
    con A.minusOne :* (con (+ 2) :* x :+ con A.minusOne :* y) := x) refl x y)
  (solve 2 (λ x y → con (-[1+ 2 ]) :* (con (+ 2) :* x :+ con A.minusOne :* y) :+
    con (+ 2) :* (con three :* x :+ con A.minusOne :* y) := y) refl x y)

uLeft : ∀ p → Uinv (U p) ≡ p
uLeft (x , y) = cong₂ _,_
  (solve 2 (λ x y → y :+ con A.minusOne :* (y :+ con A.minusOne :* x) := x) refl x y) refl

uRight : ∀ p → U (Uinv p) ≡ p
uRight (x , y) = cong₂ _,_ refl
  (solve 2 (λ x y → x :+ con A.minusOne :* (x :+ con A.minusOne :* y) := y) refl x y)

-- Direct transport from actual R.lam, not a determinant-only assertion.
evenStep : ∀ s p →
  R.lam (R.lam (rect s s p)) ≡ rect (three * s) (three * s) (W p)
evenStep s (x , y) = cong₂ _,_
  (solve 3 (λ s x y → con three :* (s :* y :+ con A.minusOne :* (s :* x))
    := (con three :* s) :* (y :+ con A.minusOne :* x)) refl s x y)
  (solve 3 (λ s x y → con three :*
     (con three :* (s :* y :+ con A.minusOne :* (s :* x)) :+ con A.minusOne :* (s :* y))
    := (con three :* s) :* (con (-[1+ 2 ]) :* x :+ con (+ 2) :* y)) refl s x y)

oddStep : ∀ s p → R.lam (rect s s p) ≡ rect s (three * s) (U p)
oddStep s (x , y) = cong₂ _,_ refl
  (solve 3 (λ s x y → con three :* (s :* y :+ con A.minusOne :* (s :* x))
    := (con three :* s) :* (y :+ con A.minusOne :* x)) refl s x y)

evenForward evenBackward : Nat → R.Pair → R.Pair
evenForward zero p = p
evenForward (suc n) p = W (evenForward n p)
evenBackward zero p = p
evenBackward (suc n) p = evenBackward n (Winv p)

evenLeft : ∀ n p → evenBackward n (evenForward n p) ≡ p
evenLeft zero p = refl
evenLeft (suc n) p = trans (cong (evenBackward n) (wLeft (evenForward n p))) (evenLeft n p)

evenRight : ∀ n p → evenForward n (evenBackward n p) ≡ p
evenRight zero p = refl
evenRight (suc n) p = trans (cong W (evenRight n (Winv p))) (wRight p)

oddForward oddBackward : Nat → R.Pair → R.Pair
oddForward n p = U (evenForward n p)
oddBackward n p = evenBackward n (Uinv p)

oddLeft : ∀ n p → oddBackward n (oddForward n p) ≡ p
oddLeft n p = trans (cong (evenBackward n) (uLeft (evenForward n p))) (evenLeft n p)

oddRight : ∀ n p → oddForward n (oddBackward n p) ≡ p
oddRight n p = trans (cong U (evenRight n (Uinv p))) (uRight p)

unitRect : ∀ p → rect (+ 1) (+ 1) p ≡ p
unitRect (x , y) = cong₂ _,_
  (solve 1 (λ x → con (+ 1) :* x := x) refl x)
  (solve 1 (λ y → con (+ 1) :* y := y) refl y)

evenFactor : ∀ n p → R.power (evenDepth n) p ≡
  rect (pow3 n) (pow3 n) (evenForward n p)
evenFactor zero p = sym (unitRect p)
evenFactor (suc n) p =
  trans (cong (λ q → R.lam (R.lam q)) (evenFactor n p))
    (evenStep (pow3 n) (evenForward n p))

oddFactor : ∀ n p → R.power (suc (evenDepth n)) p ≡
  rect (pow3 n) (pow3 (suc n)) (oddForward n p)
oddFactor n p = trans (cong R.lam (evenFactor n p)) (oddStep (pow3 n) (evenForward n p))

-- Reverse witnesses: every rectangular-period vector is an actual
-- ramified power, with explicit integral preimage, no division.
evenReverse : ∀ n p → R.power (evenDepth n) (evenBackward n p) ≡ rect (pow3 n) (pow3 n) p
evenReverse n p = trans (evenFactor n (evenBackward n p))
  (cong (rect (pow3 n) (pow3 n)) (evenRight n p))

oddReverse : ∀ n p → R.power (suc (evenDepth n)) (oddBackward n p) ≡ rect (pow3 n) (pow3 (suc n)) p
oddReverse n p = trans (oddFactor n (oddBackward n p))
  (cong (rect (pow3 n) (pow3 (suc n))) (oddRight n p))

-- Covers all depths by construction, without assuming a parity witness.
data Level : Set where
  even odd : Nat → Level

depth : Level → Nat
depth (even n) = evenDepth n
depth (odd n) = suc (evenDepth n)

next : Level → Level
next (even n) = odd n
next (odd n) = even (suc n)

level : Nat → Level
level zero = even zero
level (suc n) = next (level n)

nextDepth : ∀ l → depth (next l) ≡ suc (depth l)
nextDepth (even n) = refl
nextDepth (odd n) = refl

levelDepth : ∀ n → depth (level n) ≡ n
levelDepth zero = refl
levelDepth (suc n) = trans (nextDepth (level n)) (cong suc (levelDepth n))

rectangle : Level → R.Pair → R.Pair
rectangle (even n) = rect (pow3 n) (pow3 n)
rectangle (odd n) = rect (pow3 n) (pow3 (suc n))

forward backward : Level → R.Pair → R.Pair
forward (even n) = evenForward n
forward (odd n) = oddForward n
backward (even n) = evenBackward n
backward (odd n) = oddBackward n

factor : ∀ l p → R.power (depth l) p ≡ rectangle l (forward l p)
factor (even n) = evenFactor n
factor (odd n) = oddFactor n

reverse : ∀ l p → R.power (depth l) (backward l p) ≡ rectangle l p
reverse (even n) = evenReverse n
reverse (odd n) = oddReverse n

fourFactor : ∀ l p →
  H.map4 (R.power (depth l)) p ≡ H.map4 (rectangle l) (H.map4 (forward l) p)
fourFactor l (H.four a b c d) rewrite factor l a | factor l b | factor l c | factor l d = refl

fourReverse : ∀ l p →
  H.map4 (R.power (depth l)) (H.map4 (backward l) p) ≡ H.map4 (rectangle l) p
fourReverse l (H.four a b c d) rewrite reverse l a | reverse l b | reverse l c | reverse l d = refl

-- Actual E8 ideal, forward and reverse through original H chart.
idealToRectangle : ∀ l x →
  H.toPairs (H.powerD (depth l) x) ≡
  H.map4 (rectangle l) (H.map4 (forward l) (H.toPairs x))
idealToRectangle l x = trans (H.powerPairs (depth l) x) (fourFactor l (H.toPairs x))

rectangleToIdeal : ∀ l p →
  H.toPairs (H.powerD (depth l) (H.fromPairs (H.map4 (backward l) p))) ≡ H.map4 (rectangle l) p
rectangleToIdeal l p =
  trans (H.powerPairs (depth l) (H.fromPairs (H.map4 (backward l) p)))
    (trans (cong (H.map4 (R.power (depth l))) (H.pairRight (H.map4 (backward l) p)))
      (fourReverse l p))
