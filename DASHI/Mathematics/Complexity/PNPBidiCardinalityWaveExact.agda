{-# OPTIONS --safe #-}
module DASHI.Mathematics.Complexity.PNPBidiCardinalityWaveExact where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.List.Base using (List; []; _∷_)
open import Data.Integer as Z using (ℤ; +_; -[1+_])

-- C3 character arithmetic is Eisenstein, not the integer-pair
-- quarter-turn multiplication of ShiftDiscreteWaveStep.
record Wave3 : Set where
  constructor wave
  field re im : ℤ

add : Wave3 → Wave3 → Wave3
add (wave a b) (wave c d) = wave (a Z.+ c) (b Z.+ d)

one : Wave3
one = wave (+ 1) (+ 0)

omega : Wave3
omega = wave (+ 0) (+ 1)

omega2 : Wave3
omega2 = wave (-[1+ 0 ]) (-[1+ 0 ])

zeroWave : Wave3
zeroWave = wave (+ 0) (+ 0)

data Phase3 : Set where
  p0 p1 p2 : Phase3

characterSum : Phase3 → Wave3
characterSum p0 = add (add one one) one
characterSum p1 = add (add one omega) omega2
characterSum p2 = add (add one omega2) omega

orthogonal1 : characterSum p1 ≡ zeroWave
orthogonal1 = refl

orthogonal2 : characterSum p2 ≡ zeroWave
orthogonal2 = refl

orthogonal0 : characterSum p0 ≡ wave (+ 3) (+ 0)
orthogonal0 = refl

-- The original nonnegative residual counts have form 1 + 3 e_r.
-- Once the integer cardinality identity supplies sum e_r = 0,
-- every excess vanishes, not just its residue modulo three.
sum : List Nat → Nat
sum [] = zero
sum (x ∷ xs) = x + sum xs

data AllZero : List Nat → Set where
  nil : AllZero []
  cons : ∀ {xs} → AllZero xs → AllZero (zero ∷ xs)

zeroExcess : (xs : List Nat) → sum xs ≡ zero → AllZero xs
zeroExcess [] e = nil
zeroExcess (zero ∷ xs) e = cons (zeroExcess xs e)
zeroExcess (suc x ∷ xs) ()

-- Full character contraction, original row-rank chart, integer
-- total-payment calculation and bounded replay are in the analytical
-- and executable owners. No polynomial contraction premise supplied.
