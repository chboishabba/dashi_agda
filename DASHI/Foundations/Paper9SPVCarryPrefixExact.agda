module DASHI.Foundations.Paper9SPVCarryPrefixExact where

-- dashiCORE deterministic prefix scan donor; ordered composition of
-- three-state unsigned carry transitions, not a floating-point scan.
-- Existing Euclidean quotient/remainder owner supplies exact digits.
-- Source-level arithmetic theorem; shader lowering and kernel pending.
open import DASHI.Core.Prelude
open import Data.Nat.DivMod using (m/n*n≤m; m%n<n)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
import DASHI.Foundations.BishopPiDecimalSourceCarryExact as C
import DASHI.Foundations.Paper9SPVIntegerFibreExact as GPU

column : Nat → Nat → Nat → Nat
column a b c = a + b + c

predBound : ∀ {a d} → a < suc d → a ≤ d
predBound (s≤s h) = h

columnBound : (d a b c k : Nat) →
  a < suc d → b < suc d → c < suc d → k < 3 →
  column a b c + k < 3 * suc d
columnBound d a b c k pa pb pc pk =
  ≤-<-trans
    (+-mono-≤ (+-mono-≤ (+-mono-≤ (predBound pa) (predBound pb)) (predBound pc)) (predBound pk))
    (subst (λ n → suc (d + d + d + 2) ≤ n)
      (solve 1 (λ x → con 1 :+ (x :+ x :+ x :+ con 2)
        := con 3 :* (con 1 :+ x)) refl d) ≤-refl)

carryBound : (d a b c k : Nat) →
  a < suc d → b < suc d → c < suc d → k < 3 →
  C.quot (column a b c + k) d < 3
carryBound d a b c k pa pb pc pk =
  *-cancelʳ-< (suc d) (C.quot (column a b c + k) d) 3
    (≤-<-trans (m/n*n≤m (column a b c + k) (suc d))
      (columnBound d a b c k pa pb pc pk))

record Carry : Set where
  constructor carry
  field count : Nat
        bounded : count < 3
open Carry public

record Column (d : Nat) : Set where
  field a b c : Nat
        aBound : a < suc d
        bBound : b < suc d
        cBound : c < suc d
open Column public

transition : ∀ {d} → Column d → Carry → Carry
transition {d} v k = carry (C.quot (column (a v) (b v) (c v) + count k) d)
  (carryBound d (a v) (b v) (c v) (count k) (aBound v) (bBound v) (cBound v) (bounded k))

digit : ∀ {d} → Column d → Carry → Nat
digit {d} v k = C.rem (column (a v) (b v) (c v) + count k) d

columnExact : ∀ {d} (v : Column d) k →
  column (a v) (b v) (c v) + count k ≡ digit v k + count (transition v k) * suc d
columnExact {d} v k = C.decompose (column (a v) (b v) (c v) + count k) d

Map : Set
Map = Carry → Carry

compose : Map → Map → Map
compose right left k = right (left k)

orderedAssoc : (r m l : Map) (k : Carry) →
  compose r (compose m l) k ≡ compose (compose r m) l k
orderedAssoc r m l k = refl

-- Same carry readout at every prefix, independent of parenthesization.
run : ∀ {d} → List (Column d) → Carry → Carry
run [] k = k
run (v ∷ vs) k = run vs (transition v k)

append : ∀ {A : Set} → List A → List A → List A
append [] ys = ys
append (x ∷ xs) ys = x ∷ append xs ys

runAppend : ∀ {d} (xs ys : List (Column d)) k →
  run (append xs ys) k ≡ compose (run ys) (run xs) k
runAppend [] ys k = refl
runAppend (x ∷ xs) ys k = runAppend xs ys (transition x k)

-- Exact weighted reassembly for arbitrary nonnegative columns.
-- Coefficient shifting produces these columns; the three-state proof
-- above supplies the bounded transition for the actual 3-word chart.
value : Nat → List Nat → Nat
value d [] = zero
value d (x ∷ xs) = x + suc d * value d xs

normalize : Nat → List Nat → Nat → List Nat
normalize d [] k = k ∷ []
normalize d (x ∷ xs) k = C.rem (x + k) d ∷ normalize d xs (C.quot (x + k) d)

reassemble : (d : Nat) (xs : List Nat) (k : Nat) →
  value d xs + k ≡ value d (normalize d xs k)
reassemble d [] k rewrite *-zeroʳ (suc d) | +-identityʳ k = refl
reassemble d (x ∷ xs) k =
  trans (solve 4 (λ x b t k → x :+ b :* t :+ k := (x :+ k) :+ b :* t)
    refl x (suc d) (value d xs) k)
    (trans (cong (_+ suc d * value d xs) (C.decompose (x + k) d))
      (trans (solve 4 (λ r q b t →
        r :+ q :* b :+ b :* t := r :+ b :* (t :+ q))
        refl (C.rem (x + k) d) (C.quot (x + k) d) (suc d) (value d xs))
        (cong (λ t → C.rem (x + k) d + suc d * t)
          (reassemble d xs (C.quot (x + k) d)))))

-- Existing three-word partial carry arithmetic stays the owner.
partialCarry = GPU.carryTransport
