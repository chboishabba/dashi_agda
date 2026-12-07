module DASHI.Analysis.GeometricFourierPackedAlgebraExact where

-- Reuses original Trit and the integer ring-solver proof pattern in
-- HypergeometricBSplitIntegerMergeExact. This is literal algebraic source,
-- not a claim of kernel execution or a SPIR-V instruction theorem.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Product using (_×_; _,_)
open import Data.Integer using (ℤ; +_; -[1+_]; _+_; _*_)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver
open import Relation.Binary.PropositionalEquality using (sym)
open import DASHI.Algebra.Trit using (Trit; neg; zer; pos)

minusOne minusTwo three : ℤ
minusOne = -[1+ 0 ]
minusTwo = -[1+ 1 ]
three = + 3

sub : ℤ → ℤ → ℤ
sub a b = a + minusOne * b

record Triple : Set where
  constructor triple
  field a b c : ℤ
open Triple public

tripleExt : ∀ {a b c x y z : ℤ} → a ≡ x → b ≡ y → c ≡ z →
  triple a b c ≡ triple x y z
tripleExt refl refl refl = refl

split : Triple → Triple
split (triple a b c) = triple (a + b + c) (sub a c) (sub b c)

scaledReopen : Triple → Triple
scaledReopen (triple s a b) =
  triple (sub (s + (+ 2) * a) b)
         (sub s a + (+ 2) * b)
         (sub (sub s a) b)

scale3 : Triple → Triple
scale3 (triple a b c) = triple (three * a) (three * b) (three * c)

-- Two directions, before the division by 3. Transport to a field with
-- invertible 3 gives the literal original 3m=m+2m coefficient chart.
left0 : ∀ a b c → sub ((a + b + c) + (+ 2) * sub a c) (sub b c) ≡ three * a
left0 a b c = solve 3
  (λ a b c → (a :+ b :+ c) :+ con (+ 2) :* (a :+ con minusOne :* c)
    :+ con minusOne :* (b :+ con minusOne :* c) := con three :* a)
  refl a b c

left1 : ∀ a b c → sub (a + b + c) (sub a c) + (+ 2) * sub b c ≡ three * b
left1 a b c = solve 3
  (λ a b c → (a :+ b :+ c) :+ con minusOne :* (a :+ con minusOne :* c)
    :+ con (+ 2) :* (b :+ con minusOne :* c) := con three :* b)
  refl a b c

left2 : ∀ a b c → sub (sub (a + b + c) (sub a c)) (sub b c) ≡ three * c
left2 a b c = solve 3
  (λ a b c → (a :+ b :+ c) :+ con minusOne :* (a :+ con minusOne :* c)
    :+ con minusOne :* (b :+ con minusOne :* c) := con three :* c)
  refl a b c

reopenSplit : ∀ t → scaledReopen (split t) ≡ scale3 t
reopenSplit (triple a b c) = tripleExt (left0 a b c) (left1 a b c) (left2 a b c)

right0 : ∀ s a b →
  sub (s + (+ 2) * a) b + (sub s a + (+ 2) * b) + sub (sub s a) b ≡ three * s
right0 s a b = solve 3
  (λ s a b → (s :+ con (+ 2) :* a :+ con minusOne :* b)
    :+ (s :+ con minusOne :* a :+ con (+ 2) :* b)
    :+ (s :+ con minusOne :* a :+ con minusOne :* b) := con three :* s)
  refl s a b

right1 : ∀ s a b →
  sub (sub (s + (+ 2) * a) b) (sub (sub s a) b) ≡ three * a
right1 s a b = solve 3
  (λ s a b → (s :+ con (+ 2) :* a :+ con minusOne :* b)
    :+ con minusOne :* (s :+ con minusOne :* a :+ con minusOne :* b) := con three :* a)
  refl s a b

right2 : ∀ s a b →
  sub (sub s a + (+ 2) * b) (sub (sub s a) b) ≡ three * b
right2 s a b = solve 3
  (λ s a b → (s :+ con minusOne :* a :+ con (+ 2) :* b)
    :+ con minusOne :* (s :+ con minusOne :* a :+ con minusOne :* b) := con three :* b)
  refl s a b

splitReopen : ∀ t → split (scaledReopen t) ≡ scale3 t
splitReopen (triple s a b) = tripleExt (right0 s a b) (right1 s a b) (right2 s a b)

-- Polynomial Bezout numerator; invert 3 only in the admitted scalar ring.
coprimeNumerator : ∀ y →
  sub (y * y + y + (+ 1)) ((y + (+ 2)) * sub y (+ 1)) ≡ three
coprimeNumerator y = solve 1
  (λ y → y :* y :+ y :+ con (+ 1) :+
    con minusOne :* ((y :+ con (+ 2)) :* (y :+ con minusOne :* con (+ 1)))
    := con three) refl y

record Pair : Set where
  constructor pair
  field re im : ℤ
open Pair public

pairExt : ∀ {a b c d : ℤ} → a ≡ c → b ≡ d → pair a b ≡ pair c d
pairExt refl refl = refl

rotate : Pair → Pair
rotate (pair a b) = pair (minusOne * b) (sub a b)

rotate2 : Pair → Pair
rotate2 (pair a b) = pair (sub b a) (minusOne * a)

rotateTwice : ∀ v → rotate (rotate v) ≡ rotate2 v
rotateTwice (pair a b) = pairExt
  (solve 2 (λ a b → con minusOne :* (a :+ con minusOne :* b) := b :+ con minusOne :* a) refl a b)
  (solve 2 (λ a b → con minusOne :* b :+ con minusOne :* (a :+ con minusOne :* b) := con minusOne :* a) refl a b)

rotateThird : ∀ v → rotate (rotate2 v) ≡ v
rotateThird (pair a b) = pairExt
  (solve 2 (λ a b → con minusOne :* (con minusOne :* a) := a) refl a b)
  (solve 2 (λ a b → b :+ con minusOne :* a :+ con minusOne :* (con minusOne :* a) := b) refl a b)

directProduct : Pair → Pair → Pair
directProduct (pair a b) (pair c d) = pair (sub (a * c) (b * d)) (sub (a * d + b * c) (b * d))

threeProduct : Pair → Pair → Pair
threeProduct (pair a b) (pair c d) =
  pair (sub (a * c) (b * d)) (sub (sub ((a + b) * (c + d)) (a * c)) ((+ 2) * (b * d)))

threeProductExact : ∀ x y → threeProduct x y ≡ directProduct x y
threeProductExact (pair a b) (pair c d) = pairExt refl
  (solve 4 (λ a b c d →
    (a :+ b) :* (c :+ d) :+ con minusOne :* (a :* c) :+
    con minusOne :* (con (+ 2) :* (b :* d))
    := a :* d :+ b :* c :+ con minusOne :* (b :* d))
   refl a b c d)

-- Original strided tile address: changing the inner stage index never
-- needs a change of the retained residue k. Natural bounds/divisibility
-- and the literal shader invocation partition are separate obligations.
addressFactor : ∀ b m r j k →
  b * m * r + j * m + k ≡ (b * r + j) * m + k
addressFactor b m r j k = solve 5
  (λ b m r j k → b :* m :* r :+ j :* m :+ k := (b :* r :+ j) :* m :+ k)
  refl b m r j k

value : Trit → ℤ
value neg = minusOne
value zer = + 0
value pos = + 1

live : Trit → Trit → ℤ
live zer _ = + 0
live neg zer = + 0
live pos zer = + 0
live neg neg = + 1
live neg pos = + 1
live pos neg = + 1
live pos pos = + 1

opposite : Trit → Trit → ℤ
opposite neg pos = + 1
opposite pos neg = + 1
opposite _ _ = + 0

dotLocal : ∀ x y → value x * value y ≡ live x y + minusTwo * opposite x y
dotLocal neg neg = refl
dotLocal neg zer = refl
dotLocal neg pos = refl
dotLocal zer neg = refl
dotLocal zer zer = refl
dotLocal zer pos = refl
dotLocal pos neg = refl
dotLocal pos zer = refl
dotLocal pos pos = refl

dotSum liveSum oppositeSum : List (Trit × Trit) → ℤ
dotSum [] = + 0
dotSum ((x , y) ∷ xs) = value x * value y + dotSum xs
liveSum [] = + 0
liveSum ((x , y) ∷ xs) = live x y + liveSum xs
oppositeSum [] = + 0
oppositeSum ((x , y) ∷ xs) = opposite x y + oppositeSum xs

-- Literal finite support/sign dot, independently of word width.
-- BitCount transport from physical bitplanes to these counts is separate.
dotSumLaw : ∀ xs → dotSum xs ≡ liveSum xs + minusTwo * oppositeSum xs
dotSumLaw [] = refl
dotSumLaw ((x , y) ∷ xs) rewrite dotLocal x y | dotSumLaw xs =
  solve 4 (λ a b c d → (a :+ con minusTwo :* b) :+ (c :+ con minusTwo :* d)
    := (a :+ c) :+ con minusTwo :* (b :+ d))
  refl (live x y) (opposite x y) (liveSum xs) (oppositeSum xs)

data Phase : Set where
  p0 p1 p2 : Phase

addPhase : Phase → Phase → Phase
addPhase p0 y = y
addPhase p1 p0 = p1
addPhase p1 p1 = p2
addPhase p1 p2 = p0
addPhase p2 p0 = p2
addPhase p2 p1 = p0
addPhase p2 p2 = p1

mulPhase : Phase → Phase → Phase
mulPhase p0 _ = p0
mulPhase p1 y = y
mulPhase p2 p0 = p0
mulPhase p2 p1 = p2
mulPhase p2 p2 = p1

phaseAssoc : ∀ a b c → addPhase (addPhase a b) c ≡ addPhase a (addPhase b c)
phaseAssoc p0 b c = refl
phaseAssoc p1 p0 c = refl
phaseAssoc p1 p1 p0 = refl
phaseAssoc p1 p1 p1 = refl
phaseAssoc p1 p1 p2 = refl
phaseAssoc p1 p2 p0 = refl
phaseAssoc p1 p2 p1 = refl
phaseAssoc p1 p2 p2 = refl
phaseAssoc p2 p0 c = refl
phaseAssoc p2 p1 p0 = refl
phaseAssoc p2 p1 p1 = refl
phaseAssoc p2 p1 p2 = refl
phaseAssoc p2 p2 p0 = refl
phaseAssoc p2 p2 p1 = refl
phaseAssoc p2 p2 p2 = refl

append : ∀ {A : Set} → List A → List A → List A
append [] ys = ys
append (x ∷ xs) ys = x ∷ append xs ys

phaseDot : List (Phase × Phase) → Phase
phaseDot [] = p0
phaseDot ((x , y) ∷ xs) = addPhase (mulPhase x y) (phaseDot xs)

-- Arbitrary finite prefix/suffix separation, not just a C9 fixture.
phaseDotAppend : ∀ xs ys → phaseDot (append xs ys) ≡ addPhase (phaseDot xs) (phaseDot ys)
phaseDotAppend [] ys = refl
phaseDotAppend ((x , y) ∷ xs) ys rewrite phaseDotAppend xs ys =
  sym (phaseAssoc (mulPhase x y) (phaseDot xs) (phaseDot ys))
