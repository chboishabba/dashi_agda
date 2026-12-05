module DASHI.Analysis.GeometricFourierConcreteKernelReceiptExact where

-- Runtime kernel certificate fields match gpu_dashi_congruence_kernel.Kernel.
-- Natural h,m,d below are predecessors, so factors positive by construction.
-- Signed Bezout witnesses are data, not assumptions about a modular inverse.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Data.Integer using (ℤ; +_; _+_; _*_)
open import Data.Product using (Σ; _,_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; con; _:+_; _:*_; _:=_)
import DASHI.Analysis.GeometricFourierPackedAlgebraExact as A
import DASHI.Analysis.GeometricFourierKernelNormalFormExact as K
import DASHI.Analysis.GeometricFourierTriangularQuotientExact as T

record Receipt (n A₀ B₀ : ℤ) : Set where
  constructor receipt
  field
    h m d : Nat
    a b r s u v shear twist : ℤ
    factorA : A₀ ≡ (K.positive h * K.positive m) * a
    factorB : B₀ ≡ K.positive h * b
    factorN : n ≡ (K.positive h * K.positive m) * K.positive d
    bezM : r * K.positive m + s * b ≡ K.one
    bezD : u * a + v * K.positive d ≡ K.one
    shearEq : shear ≡ A.minusOne * u * b + K.positive d * twist
open Receipt public

record LatticePoint (m d : Nat) (s i j : ℤ) : Set where
  constructor latticePoint
  field
    w z : ℤ
    iEq : i ≡ s * z + K.positive d * w
    jEq : j ≡ K.positive m * z

Congruence : ℤ → ℤ → ℤ → ℤ → ℤ → Set
Congruence n A₀ B₀ i j = Σ ℤ (λ t → A₀ * i + B₀ * j ≡ n * t)

forward : ∀ {n A₀ B₀} (c : Receipt n A₀ B₀) i j →
  Congruence n A₀ B₀ i j → LatticePoint (m c) (d c) (shear c) i j
forward {n} {A₀} {B₀} c i j (t , eq) =
  latticePoint (A.sub (K.Coordinates.w raw) (twist c * z)) z ie (K.Coordinates.j-form raw)
  where
  scaled : (K.positive (h c) * K.positive (m c)) * a c * i +
    K.positive (h c) * b c * j ≡
    (K.positive (h c) * K.positive (m c)) * K.positive (d c) * t
  scaled = trans
    (cong₂ _+_ (cong (λ x → x * i) (sym (factorA c)))
               (cong (λ x → x * j) (sym (factorB c))))
    (trans eq (cong (λ x → x * t) (factorN c)))
  raw = K.kernelCoordinates (m c) (a c) (b c) (K.positive (d c))
    (r c) (s c) (u c) (v c) i j t (bezM c) (bezD c)
    (K.unscale (h c) (K.positive (m c)) (a c) (b c) i j (K.positive (d c)) t scaled)
  z = K.Coordinates.z raw
  ie : i ≡ shear c * z + K.positive (d c) * A.sub (K.Coordinates.w raw) (twist c * z)
  ie = trans (K.Coordinates.i-form raw)
    (trans
      (solve 6 (λ u b z d w k →
        con A.minusOne :* u :* b :* z :+ d :* w :=
        (con A.minusOne :* u :* b :+ d :* k) :* z :+
          d :* (w :+ con A.minusOne :* (k :* z)))
        refl (u c) (b c) z (K.positive (d c)) (K.Coordinates.w raw) (twist c))
      (cong (λ x → x * z + K.positive (d c) * A.sub (K.Coordinates.w raw) (twist c * z))
        (sym (shearEq c))))

backward : ∀ {n A₀ B₀} (c : Receipt n A₀ B₀) i j →
  LatticePoint (m c) (d c) (shear c) i j → Congruence n A₀ B₀ i j
backward {n} {A₀} {B₀} c i j (latticePoint w z ie je) = t , result
  where
  W = w + twist c * z
  t = v c * b c * z + a c * W
  rawI : i ≡ A.minusOne * u c * b c * z + K.positive (d c) * W
  rawI = trans ie
    (trans (cong (λ x → x * z + K.positive (d c) * w) (shearEq c))
      (solve 6 (λ u b d k z w →
        (con A.minusOne :* u :* b :+ d :* k) :* z :+ d :* w :=
        con A.minusOne :* u :* b :* z :+ d :* (w :+ k :* z))
        refl (u c) (b c) (K.positive (d c)) (twist c) z w))
  norm : K.positive (m c) * (a c * i) + b c * j ≡
    K.positive (m c) * (K.positive (d c) * t)
  norm = trans (cong₂ _+_ (cong (λ x → K.positive (m c) * (a c * x)) rawI)
                              (cong (λ x → b c * x) je))
    (K.kernelReopen (K.positive (m c)) (a c) (b c) (K.positive (d c))
      (u c) (v c) z W (bezD c))
  result : A₀ * i + B₀ * j ≡ n * t
  result = trans
    (cong₂ _+_ (cong (λ x → x * i) (factorA c)) (cong (λ x → x * j) (factorB c)))
    (trans
      (solve 6 (λ h m a b i j →
        h :* m :* a :* i :+ h :* b :* j :=
        h :* (m :* (a :* i) :+ b :* j))
        refl (K.positive (h c)) (K.positive (m c)) (a c) (b c) i j)
      (trans (cong (λ x → K.positive (h c) * x) norm)
        (trans
          (solve 4 (λ h m d t → h :* (m :* (d :* t)) := h :* m :* d :* t)
            refl (K.positive (h c)) (K.positive (m c)) (K.positive (d c)) t)
          (cong (λ x → x * t) (sym (factorN c))))))

-- Same canonical quotient labels imply that their difference lies in
-- the admitted character kernel. Converse is the triangular shift lemma.
-- This directly welds the certificate to the finite representative owner.
equalLabelKernel : ∀ {n A₀ B₀} (c : Receipt n A₀ B₀) x y x′ y′ →
  T.representative (T.project (d c) (m c) (shear c) x y) ≡
  T.representative (T.project (d c) (m c) (shear c) x′ y′) →
  Congruence n A₀ B₀ (A.sub x′ x) (A.sub y′ y)
equalLabelKernel c x y x′ y′ eq =
  backward c (A.sub x′ x) (A.sub y′ y)
    (latticePoint (T.Difference.u diff) (T.Difference.v diff)
      (trans (cong (λ t → A.sub t x) (T.Difference.dx diff))
        (solve 4 (λ x s v wD → (x :+ s :* v :+ wD) :+ con A.minusOne :* x := s :* v :+ wD)
          refl x (shear c) (T.Difference.v diff) (T.Difference.u diff * K.positive (d c))))
      (trans (cong (λ t → A.sub t y) (T.Difference.dy diff))
        (solve 3 (λ y v m → (y :+ v :* m) :+ con A.minusOne :* y := m :* v)
          refl y (T.Difference.v diff) (K.positive (m c)))))
  where
  diff = T.sameRepDifference (T.project (d c) (m c) (shear c) x y)
                              (T.project (d c) (m c) (shear c) x′ y′) eq
