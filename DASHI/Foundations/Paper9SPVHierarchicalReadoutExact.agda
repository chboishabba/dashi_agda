module DASHI.Foundations.Paper9SPVHierarchicalReadoutExact where

-- Ordered three-state carry; the block schedule uses function
-- composition, not an additive scan. Reuse original carry owner.
open import DASHI.Core.Prelude
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
import DASHI.Foundations.Paper9SPVCarryPrefixExact as C
import DASHI.Foundations.Paper9SPVBlockCarryExact as B
import DASHI.Foundations.BishopPiDecimalSourceCarryExact as E

zeroCarry : C.Carry
zeroCarry = C.carry zero (s≤s z≤n)

totals : ∀ {d} → List (C.Column d) → List Nat
totals [] = []
totals (v ∷ vs) = C.column (C.a v) (C.b v) (C.c v) ∷ totals vs

emit : ∀ {d} → List (C.Column d) → C.Carry → List Nat
emit [] k = C.count k ∷ []
emit (v ∷ vs) k = C.digit v k ∷ emit vs (C.transition v k)

emitNormalize : ∀ {d} (cols : List (C.Column d)) k →
  emit cols k ≡ C.normalize d (totals cols) (C.count k)
emitNormalize [] k = refl
emitNormalize (v ∷ vs) k = cong (C.digit v k ∷_) (emitNormalize vs (C.transition v k))

emitValue : ∀ {d} (cols : List (C.Column d)) k →
  C.value d (emit cols k) ≡ C.value d (totals cols) + C.count k
emitValue {d} cols k =
  trans (cong (C.value d) (emitNormalize cols k))
    (sym (C.reassemble d (totals cols) (C.count k)))

-- Literal uvec4 transition's three function slots; x is the current
-- low digit, not part of the map. Equality is pointwise on the domain.
record Table : Set where
  constructor table
  field t0 t1 t2 : C.Carry
open Table public

read : Table → C.Carry → C.Carry
read t (C.carry zero _) = t0 t
read t (C.carry (suc zero) _) = t1 t
read t (C.carry (suc (suc zero)) _) = t2 t
read t (C.carry (suc (suc (suc n))) (s≤s (s≤s (s≤s ()))))

oneCarry twoCarry : C.Carry
oneCarry = C.carry 1 (s≤s (s≤s z≤n))
twoCarry = C.carry 2 ≤-refl

identity : Table
identity = table zeroCarry oneCarry twoCarry

identityExact : ∀ k → read identity k ≡ k
identityExact (C.carry zero b) rewrite ≤-irrelevant b (C.bounded zeroCarry) = refl
identityExact (C.carry (suc zero) b) rewrite ≤-irrelevant b (C.bounded oneCarry) = refl
identityExact (C.carry (suc (suc zero)) b) rewrite ≤-irrelevant b (C.bounded twoCarry) = refl
identityExact (C.carry (suc (suc (suc n))) (s≤s (s≤s (s≤s ()))))

compose : Table → Table → Table
compose f g = table (read f (t0 g)) (read f (t1 g)) (read f (t2 g))

composeExact : ∀ f g k → read (compose f g) k ≡ read f (read g k)
composeExact f g (C.carry zero _) = refl
composeExact f g (C.carry (suc zero) _) = refl
composeExact f g (C.carry (suc (suc zero)) _) = refl
composeExact f g (C.carry (suc (suc (suc n))) (s≤s (s≤s (s≤s ()))))

-- Earlier complete blocks are applied on the right of the local map.
offsetExact : ∀ {d} (earlier : List (List (C.Column d))) local k →
  C.run (C.append (B.flatten earlier) local) k ≡ C.run local (B.runBlocks earlier k)
offsetExact = B.blockOffsetExact

-- The source of an emitted column consists of the low word of the
-- current grouped coefficient and shifted words of the preceding two.
record Word (d : Nat) : Set where
  constructor word
  field val : Nat
        bounded : val < suc d
open Word public

zword : ∀ d → Word d
zword d = word zero (s≤s z≤n)

record Triple (d : Nat) : Set where
  constructor triple
  field lo mid hi : Word d
open Triple public

mkColumn : ∀ {d} → Word d → Word d → Word d → C.Column d
mkColumn a b c = record { a = val a ; b = val b ; c = val c
  ; aBound = bounded a ; bBound = bounded b ; cBound = bounded c }

groups : ∀ {d} → List (Triple d) → List Nat
groups {d} [] = []
groups {d} (x ∷ xs) =
  (val (lo x) + suc d * val (mid x) + (suc d * suc d) * val (hi x)) ∷ groups xs

scatter : ∀ {d} → List (Triple d) → Word d → Word d → Word d → List (C.Column d)
scatter {d} [] m h p = mkColumn (zword d) m p ∷ mkColumn (zword d) (zword d) h ∷ []
scatter (x ∷ xs) m h p = mkColumn (lo x) m p ∷ scatter xs (mid x) (hi x) h

scatterExact : ∀ {d} (xs : List (Triple d)) m h p →
  C.value d (totals (scatter xs m h p)) ≡
  val m + val p + suc d * val h + C.value d (groups xs)
scatterExact {d} [] m h p rewrite *-zeroʳ (suc d) | +-identityʳ (val h) =
  solve 4 (λ m p R h → m :+ p :+ R :* h := m :+ p :+ R :* h :+ con 0)
    refl (val m) (val p) (suc d) (val h)
scatterExact {d} (x ∷ xs) m h p =
  trans (cong (λ v → val (lo x) + val m + val p + suc d * v)
    (scatterExact xs (mid x) (hi x) h))
    (solve 8 (λ l m p R a b h t →
      l :+ m :+ p :+ R :* (a :+ h :+ R :* b :+ t) :=
      m :+ p :+ R :* h :+ (l :+ R :* a :+ (R :* R) :* b :+ R :* t))
      refl (val (lo x)) (val m) (val p) (suc d) (val (mid x))
      (val (hi x)) (val h) (C.value d (groups xs)))

columns : ∀ {d} → List (Triple d) → List (C.Column d)
columns {d} xs = scatter xs (zword d) (zword d) (zword d)

columnsValue : ∀ {d} (xs : List (Triple d)) →
  C.value d (totals (columns xs)) ≡ C.value d (groups xs)
columnsValue {d} xs =
  trans (scatterExact xs (zword d) (zword d) (zword d))
    (cong (_+ C.value d (groups xs)) (*-zeroʳ (suc d)))

-- The actual scan/emit readout must supply the same column sequence.
-- This derives the whole emitted value, including both padded columns
-- and the final carry, from the grouped coefficients.
completeValue : ∀ {d} (xs : List (Triple d)) →
  C.value d (emit (columns xs) zeroCarry) ≡ C.value d (groups xs)
completeValue {d} xs =
  trans (emitValue (columns xs) zeroCarry)
    (trans (+-identityʳ _) (columnsValue xs))
