module DASHI.Analysis.GeometricFourierSmithKernelStepExact where

-- A checked local kernel receipt transported through the original triangular
-- basis. Each accepted character intersects, rather than replaces, the
-- previous kernel. The normalized shear carry is retained explicitly.
open import Agda.Builtin.Equality using (_≡_)
open import Data.Integer using (ℤ; _+_; _*_)
open import Data.Product using (_×_; _,_; Σ)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
open import Agda.Builtin.Equality using (refl)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; con; _:+_; _:*_; _:=_)
import DASHI.Analysis.GeometricFourierPackedAlgebraExact as A
import DASHI.Analysis.GeometricFourierKernelNormalFormExact as K
import DASHI.Analysis.GeometricFourierConcreteKernelReceiptExact as R

Pair : Set
Pair = ℤ × ℤ

record Basis : Set where
  constructor basis
  field
    a b c : ℤ
open Basis public

point : Basis → ℤ → ℤ → Pair
point L i j = (a L * i + b L * j) , (c L * j)

phase : ℤ → ℤ → Pair → ℤ
phase u v (x , y) = u * x + v * y

record Step (n u v : ℤ) (parent child : Basis) : Set where
  constructor step
  field
    A₀ B₀ : ℤ
    local : R.Receipt n A₀ B₀
    ca cb carry : ℤ
    phaseA : u * a parent ≡ A₀ + n * ca
    phaseB : u * b parent + v * c parent ≡ B₀ + n * cb
    width : a child ≡ a parent * K.positive (R.d local)
    height : c child ≡ c parent * K.positive (R.m local)
    shear : a parent * R.shear local + b parent * K.positive (R.m local)
      ≡ b child + a child * carry
open Step public

phaseLocal : ∀ {n u v parent child} (s : Step n u v parent child) i j →
  phase u v (point parent i j) ≡
  A₀ s * i + B₀ s * j + n * (ca s * i + cb s * j)
phaseLocal {n} {u} {v} {parent} s i j =
  trans
    (solve 7 (λ u v a b c i j →
      u :* (a :* i :+ b :* j) :+ v :* (c :* j) :=
      (u :* a) :* i :+ (u :* b :+ v :* c) :* j)
      refl u v (a parent) (b parent) (c parent) i j)
    (trans (cong₂ _+_ (cong (λ p → p * i) (phaseA s))
                         (cong (λ p → p * j) (phaseB s)))
      (solve 7 (λ A B n ca cb i j →
        (A :+ n :* ca) :* i :+ (B :+ n :* cb) :* j :=
        A :* i :+ B :* j :+ n :* (ca :* i :+ cb :* j))
        refl (A₀ s) (B₀ s) n (ca s) (cb s) i j))

localCongruence : ∀ {n u v parent child} (s : Step n u v parent child) i j →
  (Σ ℤ (λ t → phase u v (point parent i j) ≡ n * t)) →
  R.Congruence n (A₀ s) (B₀ s) i j
localCongruence {n} {u} {v} {parent} s i j (t , eq) =
  A.sub t C ,
    trans (K.isolateLeft P (n * C) (n * t)
      (trans (sym (phaseLocal s i j)) eq))
      (K.subFactor n t C)
  where
  P = A₀ s * i + B₀ s * j
  C = ca s * i + cb s * j

globalCongruence : ∀ {n u v parent child} (s : Step n u v parent child) i j →
  R.Congruence n (A₀ s) (B₀ s) i j →
  Σ ℤ (λ t → phase u v (point parent i j) ≡ n * t)
globalCongruence {n} s i j (t , eq) =
  t + C ,
    trans (phaseLocal s i j)
      (trans (cong (λ p → p + n * C) eq)
        (solve 3 (λ n t C → n :* t :+ n :* C := n :* (t :+ C))
          refl n t C))
  where C = ca s * i + cb s * j

-- Exact composition of old basis, local kernel and canonical shear.
composePoint : ∀ {n u v parent child} (s : Step n u v parent child) w z →
  point parent
    (R.shear (local s) * z + K.positive (R.d (local s)) * w)
    (K.positive (R.m (local s)) * z)
  ≡ point child (w + carry s * z) z
composePoint {parent = parent} {child = child} s w z =
  cong₂ _,_
    (trans
      (solve 7 (λ a b s d m w z →
        a :* (s :* z :+ d :* w) :+ b :* (m :* z) :=
        (a :* s :+ b :* m) :* z :+ (a :* d) :* w)
        refl (a parent) (b parent) (R.shear (local s))
          (K.positive (R.d (local s))) (K.positive (R.m (local s))) w z)
      (trans (cong₂ _+_ (cong (λ x → x * z) (shear s))
                           (cong (λ x → x * w) (sym (width s))))
        (solve 5 (λ b a k w z → (b :+ a :* k) :* z :+ a :* w :=
          a :* (w :+ k :* z) :+ b :* z)
          refl (b child) (a child) (carry s) w z)))
    (trans
      (solve 3 (λ c m z → c :* (m :* z) := (c :* m) :* z)
        refl (c parent) (K.positive (R.m (local s))) z)
      (cong (λ x → x * z) (sym (height s))))

Member : Basis → Pair → Set
Member L p = Σ ℤ (λ i → Σ ℤ (λ j → point L i j ≡ p))

NewMember : ℤ → ℤ → ℤ → Basis → Pair → Set
NewMember n u v L p = Member L p × (Σ ℤ (λ t → phase u v p ≡ n * t))

-- Forward: parent membership and the new character give child membership.
intersect : ∀ {n u v parent child} (s : Step n u v parent child) p →
  NewMember n u v parent p → Member child p
intersect {n} {u} {v} {parent} s p ((i , j , pe) , (t , te))
  with R.forward (local s) i j
       (localCongruence s i j (t , trans (cong (phase u v) pe) te))
... | R.latticePoint w z ie je =
  (w + carry s * z) , z ,
    trans (sym (composePoint s w z))
      (trans (cong₂ (point parent) (sym ie) (sym je)) pe)

-- Reverse: every child point has explicit parent coordinates and a
-- character congruence witness.
reopen : ∀ {n u v parent child} (s : Step n u v parent child) p →
  Member child p → NewMember n u v parent p
reopen {n} {u} {v} {parent} {child} s p (w , z , pe) =
  (i , j , parentEq) ,
  transport (globalCongruence s i j
    (R.backward (local s) i j (R.latticePoint W z refl refl)))
  where
  W = A.sub w (carry s * z)
  i = R.shear (local s) * z + K.positive (R.d (local s)) * W
  j = K.positive (R.m (local s)) * z
  undo : W + carry s * z ≡ w
  undo = solve 2 (λ w k → (w :+ con A.minusOne :* k) :+ k := w)
    refl w (carry s * z)
  parentEq : point parent i j ≡ p
  parentEq = trans (composePoint s W z)
    (trans (cong (λ q → point child q z) undo) pe)
  transport : (Σ ℤ (λ t → phase u v (point parent i j) ≡ n * t)) →
    Σ ℤ (λ t → phase u v p ≡ n * t)
  transport (t , eq) = t , trans (cong (phase u v) (sym parentEq)) eq

-- Repeated applications preserve both directions for every retained
-- character. No inference of native shader semantics or kernel checking.
