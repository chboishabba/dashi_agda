module DASHI.Analysis.GeometricFourierKernelNormalFormExact where

-- Generic two-generator congruence kernel, with explicit Bezout witnesses.
-- Donors: RiemannPrimitiveKernelUnimodularBasisExact (Bezout coordinates),
-- TekumFractionInjectiveExact (positive integer cancellation),
-- FinitePrimeProductSieveExact (two-sided finite product codec).
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; suc)
import Agda.Builtin.Nat as Nat
open import Data.Integer using (ℤ; +_; _+_; _*_)
import Data.Integer.Properties as ZP
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; con; _:+_; _:*_; _:=_)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Fin.Properties using (remQuot-combine; combine-remQuot)
import DASHI.Analysis.GeometricFourierPackedAlgebraExact as A

one : ℤ
one = + 1

positive : Nat → ℤ
positive n = + (suc n)

cancelPositive : ∀ n x y →
  x * positive n ≡ y * positive n → x ≡ y
cancelPositive n x y = ZP.*-cancelʳ-≡ x y (positive n)

-- No assumption of a primitive root or a field is needed for this
-- integer normal form. Normalisation A=h*m*a, B=h*b, N=h*m*d
-- follows from the two gcd factorizations, with positive h,m,d.
unscale : ∀ n m a b i j d t →
  (positive n * m) * a * i + positive n * b * j
    ≡ (positive n * m) * d * t →
  m * (a * i) + b * j ≡ m * (d * t)
unscale n m a b i j d t eq =
  cancelPositive n _ _
    (trans
      (solve 6 (λ h m a b i j →
        (m :* (a :* i) :+ b :* j) :* h :=
        h :* m :* a :* i :+ h :* b :* j)
        refl (positive n) m a b i j)
      (trans eq
        (solve 4 (λ h m d t →
          h :* m :* d :* t := (m :* (d :* t)) :* h)
          refl (positive n) m d t)))

isolateRight : ∀ x y z → x + y ≡ z → y ≡ A.sub z x
isolateRight x y z eq =
  trans
    (solve 2 (λ x y → y := (x :+ y) :+ con A.minusOne :* x) refl x y)
    (cong (λ q → A.sub q x) eq)

isolateLeft : ∀ x y z → x + y ≡ z → x ≡ A.sub z y
isolateLeft x y z eq =
  trans
    (solve 2 (λ x y → x := (x :+ y) :+ con A.minusOne :* y) refl x y)
    (cong (λ q → A.sub q y) eq)

subFactor : ∀ m x y → A.sub (m * x) (m * y) ≡ m * A.sub x y
subFactor m x y = solve 3
  (λ m x y → m :* x :+ con A.minusOne :* (m :* y) :=
    m :* (x :+ con A.minusOne :* y)) refl m x y

record Coordinates (m d b u i j : ℤ) : Set where
  constructor coordinates
  field
    z w : ℤ
    j-form : j ≡ m * z
    i-form : i ≡ A.minusOne * u * b * z + d * w

-- Complete forward implication under the two explicit Bezout receipts:
-- r*m+s*b=1, u*a+v*d=1. Here m=j0 and d=N/g.
kernelCoordinates : ∀ n a b d r s u v i j t →
  r * positive n + s * b ≡ one →
  u * a + v * d ≡ one →
  positive n * (a * i) + b * j ≡ positive n * (d * t) →
  Coordinates (positive n) d b u i j
kernelCoordinates n a b d r s u v i j t bezM bezD eq =
  coordinates z (u * t + v * i) jEq iEq
  where
  m = positive n
  z = r * j + s * A.sub (d * t) (a * i)

  bj : b * j ≡ m * A.sub (d * t) (a * i)
  bj = trans (isolateRight (m * (a * i)) (b * j) (m * (d * t)) eq)
             (subFactor m (d * t) (a * i))

  jEq : j ≡ m * z
  jEq =
    trans (solve 1 (λ j → j := con one :* j) refl j)
    (trans (cong (λ x → x * j) (sym bezM))
    (trans
      (solve 5 (λ r m s b j →
        (r :* m :+ s :* b) :* j := r :* m :* j :+ s :* (b :* j))
        refl r m s b j)
    (trans (cong (λ x → r * m * j + s * x) bj)
      (solve 5 (λ r m s j w →
        r :* m :* j :+ s :* (m :* w) := m :* (r :* j :+ s :* w))
        refl r m s j (A.sub (d * t) (a * i))))))

  reduced : a * i + b * z ≡ d * t
  reduced =
    cancelPositive n _ _
    (trans
      (solve 5 (λ a i b z m →
        (a :* i :+ b :* z) :* m := m :* (a :* i) :+ b :* (m :* z))
        refl a i b z m)
      (trans (cong (λ x → m * (a * i) + b * x) (sym jEq))
        (trans eq
          (solve 3 (λ m d t → m :* (d :* t) := (d :* t) :* m)
            refl m d t))))

  ai : a * i ≡ A.sub (d * t) (b * z)
  ai = isolateLeft (a * i) (b * z) (d * t) reduced

  iEq : i ≡ A.minusOne * u * b * z + d * (u * t + v * i)
  iEq =
    trans (solve 1 (λ i → i := con one :* i) refl i)
    (trans (cong (λ x → x * i) (sym bezD))
    (trans
      (solve 5 (λ u a v d i →
        (u :* a :+ v :* d) :* i := u :* (a :* i) :+ v :* d :* i)
        refl u a v d i)
    (trans (cong (λ x → u * x + v * d * i) ai)
      (solve 7 (λ u d t b z v i →
        u :* (d :* t :+ con A.minusOne :* (b :* z)) :+ v :* d :* i :=
        con A.minusOne :* u :* b :* z :+ d :* (u :* t :+ v :* i))
        refl u d t b z v i))))

-- Reverse implication: every integer pair in the new lattice satisfies
-- the original congruence. Its quotient witness is explicit.
kernelReopen : ∀ m a b d u v z w →
  u * a + v * d ≡ one →
  m * (a * (A.minusOne * u * b * z + d * w)) + b * (m * z)
    ≡ m * (d * (v * b * z + a * w))
kernelReopen m a b d u v z w bez =
  trans
    (solve 7 (λ m a b d u z w →
      m :* (a :* (con A.minusOne :* u :* b :* z :+ d :* w)) :+
        b :* (m :* z) :=
      m :* ((con one :+ con A.minusOne :* (u :* a)) :* (b :* z) :+ d :* a :* w))
      refl m a b d u z w)
  (trans
    (cong (λ x → m * (x * (b * z) + d * a * w))
      (sym (isolateRight (u * a) (v * d) one bez)))
    (solve 7 (λ m v d b z a w →
      m :* ((v :* d) :* (b :* z) :+ d :* a :* w) :=
      m :* (d :* (v :* b :* z :+ a :* w)))
      refl m v d b z a w))

-- Quotient residue digits (i mod d, j mod m) are not independent
-- in original coordinates until the shear is applied. In the triangular
-- lattice coordinate chart the finite index is the product d*m.
-- This is the literal two-sided finite product codec, reused from the
-- original finite-prime product owner, not just a cardinality formula.
Index : Nat → Nat → Set
Index d m = Fin d × Fin m

encodeIndex : ∀ {d m} → Index d m → Fin (d Nat.* m)
encodeIndex (i , j) = Fin.combine i j

decodeIndex : ∀ {d m} → Fin (d Nat.* m) → Index d m
decodeIndex {d} {m} = Fin.remQuot {m = d} m

indexDecodeEncode : ∀ {d m} (p : Index d m) →
  decodeIndex (encodeIndex p) ≡ p
indexDecodeEncode {d} {m} (i , j) = remQuot-combine {n = d} {k = m} i j

indexEncodeDecode : ∀ {d m} (k : Fin (d Nat.* m)) →
  encodeIndex (decodeIndex k) ≡ k
indexEncodeDecode {d} {m} = combine-remQuot {n = d} m

-- Still required: checked gcd/Bezout producer-to-proof bridge, canonical
-- modular representative existence/uniqueness for the sheared lattice,
-- and original lambda finite-depth transport. No postulate asserts these.
