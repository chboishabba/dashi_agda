module DASHI.Analysis.GeometricFourierFinitePeriodQuotientExact where

-- Descend the generic triangular quotient through the original rectangular
-- Smith period lattice. Period witnesses are checked integer equations.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; suc)
import Agda.Builtin.Nat as N
open import Data.Integer using (ℤ; +_; _+_; _*_)
open import Data.Nat.Base using (_≤_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
import Data.Fin.Properties as FP
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; con; _:+_; _:*_; _:=_)
import DASHI.Analysis.GeometricFourierPackedAlgebraExact as A
import DASHI.Analysis.GeometricFourierKernelNormalFormExact as K
import DASHI.Analysis.GeometricFourierTriangularQuotientExact as T

record Period (d m : Nat) (s M N₀ : ℤ) : Set where
  constructor period
  field
    h l t : ℤ
    horizontal : M ≡ h * K.positive d
    vertical : N₀ ≡ l * K.positive m
    twist : s * l ≡ t * K.positive d
open Period public

-- Any combination of original period generators belongs to the kernel.
-- Hence the canonical quotient label is independent of the integer lift.
periodShift : ∀ {d m s M N₀}
  (p : Period d m s M N₀) x y a b →
  T.representative (T.project d m s x y) ≡
  T.representative (T.project d m s (x + a * M) (y + b * N₀))
periodShift {d} {m} {s} {M} {N₀} p x y a b =
  trans (T.shiftInvariant d m s x y u v)
    (cong₂ (λ x′ y′ → T.representative (T.project d m s x′ y′))
      xEq yEq)
  where
  u = A.sub (a * h p) (b * t p)
  v = b * l p
  xEq : x + s * v + u * K.positive d ≡ x + a * M
  xEq = trans
    (solve 8 (λ x s b l a h t d →
      x :+ s :* (b :* l) :+ (a :* h :+ con A.minusOne :* (b :* t)) :* d
      := x :+ b :* (s :* l) :+ (a :* h :+ con A.minusOne :* (b :* t)) :* d)
      refl x s b (l p) a (h p) (t p) (K.positive d))
    (trans
      (cong (λ q → x + b * q + u * K.positive d) (twist p))
      (trans
        (solve 6 (λ x b t a h d →
          x :+ b :* (t :* d) :+ (a :* h :+ con A.minusOne :* (b :* t)) :* d
          := x :+ a :* (h :* d))
          refl x b (t p) a (h p) (K.positive d))
        (cong (λ q → x + a * q) (sym (horizontal p)))))
  yEq : y + v * K.positive m ≡ y + b * N₀
  yEq = trans
    (solve 4 (λ y b l m → y :+ (b :* l) :* m := y :+ b :* (l :* m))
      refl y b (l p) (K.positive m))
    (cong (λ q → y + b * q) (sym (vertical p)))

Carrier : Nat → Nat → Set
Carrier M N₀ = Fin M × Fin N₀

label : ∀ {M N₀} d m s → Carrier M N₀ → T.Rep d m
label d m s (x , y) =
  T.representative (T.project d m s (T.emb x) (T.emb y))

-- Canonical representatives are present inside the original finite
-- rectangle whenever d+1<=M and m+1<=N. No quotient class is missing.
embed : ∀ {d m M N₀} → suc d ≤ M → suc m ≤ N₀ →
  T.Rep d m → Carrier M N₀
embed dh mh (i , j) =
  fromℕ< (NP.<-≤-trans (FP.toℕ<n i) dh) ,
  fromℕ< (NP.<-≤-trans (FP.toℕ<n j) mh)

labelEmbed : ∀ {d m M N₀} s (dh : suc d ≤ M) (mh : suc m ≤ N₀)
  (r : T.Rep d m) → label d m s (embed dh mh r) ≡ r
labelEmbed {d} {m} s dh mh (i , j) =
  trans
    (cong₂ (λ x y → T.representative (T.project d m s x y))
      (cong +_ (FP.toℕ-fromℕ< (NP.<-≤-trans (FP.toℕ<n i) dh)))
      (cong +_ (FP.toℕ-fromℕ< (NP.<-≤-trans (FP.toℕ<n j) mh))))
    (T.repSurjective s (i , j))

-- Equal labels give the exact original integer lattice difference.
labelSeparatesCosets : ∀ {d m M N₀} s (x y : Carrier M N₀) →
  label d m s x ≡ label d m s y →
  T.Difference d m s (T.emb (proj₁ x)) (T.emb (proj₂ x))
                    (T.emb (proj₁ y)) (T.emb (proj₂ y))
labelSeparatesCosets {d} {m} s (x₀ , x₁) (y₀ , y₁) eq =
  T.sameRepDifference
    (T.project d m s (T.emb x₀) (T.emb x₁))
    (T.project d m s (T.emb y₀) (T.emb y₁)) eq

-- Literal finite index codec for all labels. Combined with periodShift,
-- labelEmbed and labelSeparatesCosets this is the finite quotient, not
-- merely the cardinality of a candidate rectangular product.
indexLabel : ∀ {d m} → T.Rep d m → Fin (suc d N.* suc m)
indexLabel = K.encodeIndex

reopenLabel : ∀ {d m} → Fin (suc d N.* suc m) → T.Rep d m
reopenLabel = K.decodeIndex

labelRoundtrip : ∀ {d m} (r : T.Rep d m) →
  reopenLabel (indexLabel r) ≡ r
labelRoundtrip = K.indexDecodeEncode

indexRoundtrip : ∀ {d m} (k : Fin (suc d N.* suc m)) →
  indexLabel (reopenLabel {d} {m} k) ≡ k
indexRoundtrip = K.indexEncodeDecode
