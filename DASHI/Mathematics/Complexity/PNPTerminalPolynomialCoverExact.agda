module DASHI.Mathematics.Complexity.PNPTerminalPolynomialCoverExact where

-- Boolean square-free monomials, with masks on original input coordinates.
-- The chosen head term has a certificate that the other terms vanish on it.
-- No uniform acquisition or small-degree assertion is made.
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Vec.Base as V using (Vec)
open import Data.List.Base as L using (List)
open import Data.Unit using (⊤; tt)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (sym; trans)
import DASHI.Mathematics.Complexity.PNPTerminalResidualTruncationExact as T
import DASHI.Mathematics.Complexity.PNPTerminalAffineCoverExact as A

xor : Bool → Bool → Bool
xor false b = b
xor true false = true
xor true true = false

monomial : ∀ {n} → Vec Bool n → Vec Bool n → Bool
monomial V.[] V.[] = true
monomial (false V.∷ ms) (x V.∷ xs) = monomial ms xs
monomial (true V.∷ ms) (false V.∷ xs) = false
monomial (true V.∷ ms) (true V.∷ xs) = monomial ms xs

self : ∀ {n} (m : Vec Bool n) → monomial m m ≡ true
self V.[] = refl
self (false V.∷ ms) = self ms
self (true V.∷ ms) = self ms

eval : ∀ {n} → List (Vec Bool n) → Vec Bool n → Bool
eval L.[] x = false
eval (m L.∷ ms) x = xor (monomial m x) (eval ms x)

Vanish : ∀ {n} → List (Vec Bool n) → Vec Bool n → Set
Vanish L.[] x = ⊤
Vanish (m L.∷ ms) x = (monomial m x ≡ false) × Vanish ms x

zeroEval : ∀ {n} (ms : List (Vec Bool n)) (x : Vec Bool n) →
  Vanish ms x → eval ms x ≡ false
zeroEval L.[] x v = refl
zeroEval (m L.∷ ms) x (z , zs) rewrite z = zeroEval ms x zs

chosenTerm : ∀ {n} (m : Vec Bool n) (ms : List (Vec Bool n)) →
  Vanish ms m → eval (m L.∷ ms) m ≡ true
chosenTerm m ms v rewrite self m | zeroEval ms m v = refl

-- Actual one-sided terminal authority is the previous finite readout.
-- The executable row-space producer must establish the vanish premise.
rejectFromTerm : ∀ {n} (t : T.Tree n) (m : Vec Bool n)
  (ms : List (Vec Bool n)) →
  (∀ x → T.read t x ≡ false → eval (m L.∷ ms) x ≡ false) →
  Vanish ms m → T.read t m ≡ true
rejectFromTerm t m ms covers v =
  A.fromNotFalse (T.read t m) λ nr →
    A.falseNotTrue (trans (sym (covers m nr)) (chosenTerm m ms v))
