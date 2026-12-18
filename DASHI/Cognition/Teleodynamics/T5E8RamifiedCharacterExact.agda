module DASHI.Cognition.Teleodynamics.T5E8RamifiedCharacterExact where

-- Johl Brown / DASHI: character descent on the actual E8 ramified history.
-- Classical character duality and annihilator/conductor theory retain prior
-- art. Consume original Fourier #1576 integer pair and history operations.
-- Source-written, not kernel checked; integer phases are not analytic roots.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.Integer using (ℤ; +_; -[1+_]; _+_; _*_)
open import Data.Product using (_×_; _,_; Σ; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; con; _:+_; _:*_; _:=_)
import DASHI.Analysis.GeometricFourierPackedAlgebraExact as A
import DASHI.Analysis.GeometricFourierRamifiedDigitInductionExact as R
import DASHI.Analysis.GeometricFourierKernelNormalFormExact as K
import DASHI.Cognition.Teleodynamics.T5E8RamifiedHistoryExact as H

open H using (Four; four; Lattice; map4; zip4; toPairs; fromPairs)

-- A dual row is expressed in the SAME two Smith coordinates, not in
-- independent ternary digits. Transpose of lambda = [[0,1],[-3,3]].
pair : R.Pair → R.Pair → ℤ
pair (u , v) (x , y) = u * x + v * y

dual : R.Pair → R.Pair
dual (u , v) = ((-[1+ 2 ]) * v) , (u + (+ 3) * v)

dualPair : ∀ p x → pair p (R.lam x) ≡ pair (dual p) x
dualPair (u , v) (x , y) = solve 4
  (λ u v x y → u :* y :+ v :* (con (+ 3) :* (y :+ con A.minusOne :* x))
    := (con (-[1+ 2 ]) :* v) :* x :+ (u :+ con (+ 3) :* v) :* y)
  refl u v x y

dualPower : Nat → R.Pair → R.Pair
dualPower zero p = p
dualPower (suc n) p = dualPower n (dual p)

dualPowerPair : ∀ n p x → pair p (R.power n x) ≡ pair (dualPower n p) x
dualPowerPair zero p x = refl
dualPowerPair (suc n) p x = trans (dualPair p (R.power n x))
  (dualPowerPair n (dual p) x)

pairAdd : ∀ p x y → pair p (R.add x y) ≡ pair p x + pair p y
pairAdd (u , v) (a , b) (c , d) = solve 6
  (λ u v a b c d → u :* (a :+ c) :+ v :* (b :+ d)
    := (u :* a :+ v :* b) :+ (u :* c :+ v :* d))
  refl u v a b c d

Divides : ℤ → ℤ → Set
Divides m x = Σ ℤ (λ k → x ≡ m * k)

-- Exact divisibility witness; no reduction of an integer by a nonunit.
RowConductor : ℤ → Nat → R.Pair → Set
RowConductor m n p =
  Divides m (proj₁ (dualPower n p)) × Divides m (proj₂ (dualPower n p))

rowMultiple : ∀ m n p → RowConductor m n p → (x : R.Pair) →
  Divides m (pair p (R.power n x))
rowMultiple m n p ((a , ae) , (b , be)) (x , y) =
  (a * x + b * y) ,
  trans (dualPowerPair n p (x , y))
    (trans (cong₂ (λ u v → u * x + v * y) ae be)
      (solve 5 (λ m a b x y → (m :* a) :* x :+ (m :* b) :* y
        := m :* (a :* x :+ b :* y)) refl m a b x y))

basisFirst : ∀ p → pair p ((+ 1) , (+ 0)) ≡ proj₁ p
basisFirst (u , v) = solve 2
  (λ u v → u :* con (+ 1) :+ v :* con (+ 0) := u) refl u v

basisSecond : ∀ p → pair p ((+ 0) , (+ 1)) ≡ proj₂ p
basisSecond (u , v) = solve 2
  (λ u v → u :* con (+ 0) :+ v :* con (+ 1) := v) refl u v

-- Reverse direction: the two coordinate probes compel BOTH coefficient
-- divisibilities, rather than merely counting accepted characters.
rowNecessary : ∀ m n p →
  ((x : R.Pair) → Divides m (pair p (R.power n x))) →
  RowConductor m n p
rowNecessary m n p all =
  (proj₁ first , trans (sym (basisFirst (dualPower n p)))
    (trans (sym (dualPowerPair n p ((+ 1) , (+ 0)))) (proj₂ first))) ,
  (proj₁ second , trans (sym (basisSecond (dualPower n p)))
    (trans (sym (dualPowerPair n p ((+ 0) , (+ 1)))) (proj₂ second)))
  where
  first = all ((+ 1) , (+ 0))
  second = all ((+ 0) , (+ 1))

sum4 : Four ℤ → ℤ
sum4 (four a b c d) = a + b + c + d

pair4 : Four R.Pair → Four R.Pair → ℤ
pair4 p x = sum4 (zip4 pair p x)

phase : Four R.Pair → Lattice → ℤ
phase p x = pair4 p (toPairs x)

pair4Add : ∀ p x y →
  pair4 p (zip4 R.add x y) ≡ pair4 p x + pair4 p y
pair4Add (four a b c d) (four e f g h) (four i j k l)
  rewrite pairAdd a e i | pairAdd b f j | pairAdd c g k | pairAdd d h l =
  solve 8 (λ a b c d e f g h →
    (a :+ e) :+ (b :+ f) :+ (c :+ g) :+ (d :+ h)
    := (a :+ b :+ c :+ d) :+ (e :+ f :+ g :+ h))
    refl (pair a e) (pair b f) (pair c g) (pair d h)
         (pair a i) (pair b j) (pair c k) (pair d l)

phaseAdd : ∀ p x y → phase p (H.addZ x y) ≡ phase p x + phase p y
phaseAdd p x y = trans (cong (pair4 p) (H.pairAdd x y))
  (pair4Add p (toPairs x) (toPairs y))

Conductor : ℤ → Nat → Four R.Pair → Set
Conductor m n (four a b c d) =
  RowConductor m n a × (RowConductor m n b ×
    (RowConductor m n c × RowConductor m n d))

allMultiple : ∀ m n p → Conductor m n p → (x : Four R.Pair) →
  Divides m (pair4 p (map4 (R.power n) x))
allMultiple m n (four a b c d) (ca , (cb , (cc , cd))) (four e f g h)
  with rowMultiple m n a ca e | rowMultiple m n b cb f
     | rowMultiple m n c cc g | rowMultiple m n d cd h
... | i , ie | j , je | k , ke | l , le =
  (i + j + k + l) ,
  trans (cong sum4 (cong₂ (λ a b → four a b (pair c (R.power n g)) (pair d (R.power n h))) ie je))
    (trans (cong sum4 (cong₂ (λ a b → four (m * i) (m * j) a b) ke le))
      (solve 5 (λ m i j k l → m :* i :+ m :* j :+ m :* k :+ m :* l
        := m :* (i :+ j :+ k :+ l)) refl m i j k l))

-- The actual lattice phase is unchanged modulo m on a D^n translate.
phaseTranslate : ∀ m n p → Conductor m n p → (x y : Lattice) →
  Σ ℤ (λ k → phase p (H.addZ x (H.powerD n y)) ≡ phase p x + m * k)
phaseTranslate m n p condition x y with allMultiple m n p condition (toPairs y)
... | k , eq = k ,
  trans (phaseAdd p x (H.powerD n y))
    (cong (λ z → phase p x + z)
      (trans (cong (pair4 p) (H.powerPairs n y)) eq))

-- Explicit kernel witness from the original history theorem makes this
-- character factor through the original quotient, for ALL finite depths.
phaseFactors : ∀ m n p → Conductor m n p → (x y : Lattice) →
  H.digits4 n x ≡ H.digits4 n y →
  Σ ℤ (λ k → phase p y ≡ phase p x + m * k)
phaseFactors m n p condition x y eq
  with phaseTranslate m n p condition x (fromPairs (H.tailWitness n x y))
... | k , proof = k ,
  trans (cong (phase p) (sym (H.originalIdealWitness n x y eq))) proof


zeroPair : R.Pair
zeroPair = (+ 0) , (+ 0)

zeroPower : ∀ n → R.power n zeroPair ≡ zeroPair
zeroPower zero = refl
zeroPower (suc n) rewrite zeroPower n = refl

pairZero : ∀ p → pair p zeroPair ≡ + 0
pairZero (u , v) = solve 2
  (λ u v → u :* con (+ 0) :+ v :* con (+ 0) := con (+ 0)) refl u v

probe0 : ∀ n a b c d x →
  pair4 (four a b c d) (map4 (R.power n) (four x zeroPair zeroPair zeroPair)) ≡ pair a (R.power n x)
probe0 n a b c d x rewrite zeroPower n | pairZero b | pairZero c | pairZero d =
  solve 1 (λ t → t :+ con (+ 0) :+ con (+ 0) :+ con (+ 0) := t) refl (pair a (R.power n x))

probe1 : ∀ n a b c d x →
  pair4 (four a b c d) (map4 (R.power n) (four zeroPair x zeroPair zeroPair)) ≡ pair b (R.power n x)
probe1 n a b c d x rewrite zeroPower n | pairZero a | pairZero c | pairZero d =
  solve 1 (λ t → con (+ 0) :+ t :+ con (+ 0) :+ con (+ 0) := t) refl (pair b (R.power n x))

probe2 : ∀ n a b c d x →
  pair4 (four a b c d) (map4 (R.power n) (four zeroPair zeroPair x zeroPair)) ≡ pair c (R.power n x)
probe2 n a b c d x rewrite zeroPower n | pairZero a | pairZero b | pairZero d =
  solve 1 (λ t → con (+ 0) :+ con (+ 0) :+ t :+ con (+ 0) := t) refl (pair c (R.power n x))

probe3 : ∀ n a b c d x →
  pair4 (four a b c d) (map4 (R.power n) (four zeroPair zeroPair zeroPair x)) ≡ pair d (R.power n x)
probe3 n a b c d x rewrite zeroPower n | pairZero a | pairZero b | pairZero c =
  solve 1 (λ t → con (+ 0) :+ con (+ 0) :+ con (+ 0) :+ t := t) refl (pair d (R.power n x))

allNecessary : ∀ m n p →
  ((x : Four R.Pair) → Divides m (pair4 p (map4 (R.power n) x))) →
  Conductor m n p
allNecessary m n (four a b c d) all =
  rowNecessary m n a first ,
  (rowNecessary m n b second ,
  (rowNecessary m n c third , rowNecessary m n d fourth))
  where
  first : (x : R.Pair) → Divides m (pair a (R.power n x))
  first x with all (four x zeroPair zeroPair zeroPair)
  ... | k , eq = k , trans (sym (probe0 n a b c d x)) eq

  second : (x : R.Pair) → Divides m (pair b (R.power n x))
  second x with all (four zeroPair x zeroPair zeroPair)
  ... | k , eq = k , trans (sym (probe1 n a b c d x)) eq

  third : (x : R.Pair) → Divides m (pair c (R.power n x))
  third x with all (four zeroPair zeroPair x zeroPair)
  ... | k , eq = k , trans (sym (probe2 n a b c d x)) eq

  fourth : (x : R.Pair) → Divides m (pair d (R.power n x))
  fourth x with all (four zeroPair zeroPair zeroPair x)
  ... | k , eq = k , trans (sym (probe3 n a b c d x)) eq

phaseNecessary : ∀ m n p →
  ((x y : Lattice) → H.digits4 n x ≡ H.digits4 n y →
    Σ ℤ (λ k → phase p y ≡ phase p x + m * k)) →
  Conductor m n p
phaseNecessary m n p factors = allNecessary m n p multiple
  where
  x₀ = fromPairs (four zeroPair zeroPair zeroPair zeroPair)

  multiple : (q : Four R.Pair) → Divides m (pair4 p (map4 (R.power n) q))
  multiple q with factors x₀ (H.addZ x₀ (H.powerD n (fromPairs q)))
                           (sym (H.originalIdealInvariant n x₀ (fromPairs q)))
  ... | k , eq = k ,
    trans (sym (cong (pair4 p)
      (trans (H.powerPairs n (fromPairs q)) (cong (map4 (R.power n)) (H.pairRight q)))))
      (trans (K.isolateRight (phase p x₀) (phase p (H.powerD n (fromPairs q)))
                            (phase p x₀ + m * k)
          (trans (sym (phaseAdd p x₀ (H.powerD n (fromPairs q)))) eq))
        (solve 2 (λ a t → a :+ t :+ con A.minusOne :* a := t)
          refl (phase p x₀) (m * k)))

-- Together phaseFactors and phaseNecessary prove the full iff with an
-- explicit witness for every modulus and depth, including zero depth.
