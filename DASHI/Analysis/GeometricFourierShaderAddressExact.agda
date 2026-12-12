module DASHI.Analysis.GeometricFourierShaderAddressExact where

-- Original quotient constructors, literal linear addresses, and signed
-- character pairing. Do not import a second group law for Smith ranks.
open import DASHI.Core.Prelude
open import Data.Nat.DivMod using (_%_; _/_; m%n<n; m≡m%n+[m/n]*n;
  +-distrib-/-∣ʳ; m<n⇒m/n≡0; m*n/n≡m; [m+kn]%n≡m%n; m<n⇒m%n≡m)
open import Data.Nat.Divisibility using (divides)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using () renaming (solve to nsolve; con to ncon; _:+_ to _n+_; _:*_ to _n*_; _:=_ to _n=_)
import Data.Integer as Z
import Data.Integer.Solver as IS
import DASHI.Analysis.GeometricFourierPackedAlgebraExact as A
import DASHI.Analysis.GeometricFourierConcreteKernelReceiptExact as C
import DASHI.Analysis.GeometricFourierTriangularQuotientExact as T
import DASHI.Analysis.GeometricFourierCoarseFineMaskExact as F
import DASHI.Analysis.GeometricFourierFibreCacheExact as FC

-- Positive width encoded by predecessor. Standard Euclidean reopen.
address : Nat → Nat → Nat → Nat
address d y z = y + z * suc d

-- Same stdlib Euclidean codec as the original Paper9 branch owner,
-- without an import across two unmerged branches. No new axiom.
module E where
  quot rem : Nat → Nat → Nat
  quot a d = a / suc d
  rem a d = a % suc d

  decompose : ∀ a d → a ≡ rem a d + quot a d * suc d
  decompose a d = m≡m%n+[m/n]*n a (suc d)

  readQuot : ∀ q r d → r < suc d → quot (r + q * suc d) d ≡ q
  readQuot q r d bound
    rewrite +-distrib-/-∣ʳ r (divides q refl)
          | m<n⇒m/n≡0 bound | m*n/n≡m q (suc d) = refl

  readRem : ∀ q r d → r < suc d → rem (r + q * suc d) d ≡ r
  readRem q r d bound =
    trans ([m+kn]%n≡m%n r q (suc d)) (m<n⇒m%n≡m bound)

relativeRead : ∀ d y z → y < suc d →
  (E.rem (address d y z) d ≡ y) × (E.quot (address d y z) d ≡ z)
relativeRead d y z bound = E.readRem z y d bound , E.readQuot z y d bound

relativeReopen : ∀ d i → address d (E.rem i d) (E.quot i d) ≡ i
relativeReopen d i = sym (E.decompose i d)

relativeExclusive : ∀ d y y′ z z′ → y < suc d → y′ < suc d →
  address d y z ≡ address d y′ z′ → (y ≡ y′) × (z ≡ z′)
relativeExclusive d y y′ z z′ yb y′b eq =
  trans (sym (proj₁ (relativeRead d y z yb)))
    (trans (cong (λ i → E.rem i d) eq) (proj₁ (relativeRead d y′ z′ y′b))) ,
  trans (sym (proj₂ (relativeRead d y z yb)))
    (trans (cong (λ i → E.quot i d) eq) (proj₂ (relativeRead d y′ z′ y′b)))

relativeBound : ∀ d y z S → y < suc d → z < S → address d y z < S * suc d
relativeBound d y z S yb zb =
  <-≤-trans (+-mono-<-≤ yb ≤-refl)
    (subst (_≤ S * suc d) (sym (nsolve 2 (λ z q → (ncon 1 n+ z) n* q n= q n+ z n* q) refl z (suc d)))
      (*-monoˡ-≤ (suc d) zb))

-- Literal packed lane and workgroup partition are the same chart:
-- slot=part+parts*label, then lane+lanes*slot.
partialAddress : Nat → Nat → Nat → Nat → Nat → Nat
partialAddress lanes parts y part lane = address lanes lane (address parts part y)

partialExclusive : ∀ lanes parts y y′ part part′ lane lane′ →
  part < suc parts → part′ < suc parts → lane < suc lanes → lane′ < suc lanes →
  partialAddress lanes parts y part lane ≡ partialAddress lanes parts y′ part′ lane′ →
  (y ≡ y′) × (part ≡ part′) × (lane ≡ lane′)
partialExclusive lanes parts y y′ part part′ lane lane′ pb p′b lb l′b eq
  with relativeExclusive lanes lane lane′ (address parts part y) (address parts part′ y′) lb l′b eq
... | le , se with relativeExclusive parts part part′ y y′ pb p′b se
... | pe , ye = ye , pe , le

-- Finite parallel reduction does not change the value of the ordered sum.
-- Concatenation also handles a masked short final chunk.
append : ∀ {X : Set} → List X → List X → List X
append [] ys = ys
append (x ∷ xs) ys = x ∷ append xs ys

module Sum where
  open Z using (ℤ; +_; _+_; _*_)
  open IS.+-*-Solver
  sumAppend : ∀ xs ys → F.sum (append xs ys) ≡ F.sum xs + F.sum ys
  sumAppend [] ys = solve 1 (λ y → y := con (+ 0) :+ y) refl (F.sum ys)
  sumAppend (x ∷ xs) ys rewrite sumAppend xs ys =
    solve 3 (λ x a b → x :+ (a :+ b) := (x :+ a) :+ b) refl x (F.sum xs) (F.sum ys)

  -- Actual SWAR count: live = same + different. Signed dot is
  -- popcount(live)-2*popcount(different), not Hamming distance alone.
  signedPopcount : ∀ same different →
    A.sub (same + different) ((+ 2) * different) ≡ A.sub same different
  signedPopcount same different = solve 2
    (λ a b → a :+ b :+ con A.minusOne :* (con (+ 2) :* b) := a :+ con A.minusOne :* b)
    refl same different

  -- Actual RREF pivot digit: y minus the contribution from free digits.
  pivotReopen : ∀ y phase → A.sub y phase + phase ≡ y
  pivotReopen y phase = solve 2 (λ y p → (y :+ con A.minusOne :* p) :+ p := y) refl y phase

  -- Smith character numerator includes 3u, not u.
  -- If both coefficients admit the order divisor, every representative
  -- phase does, so the shader's unsigned division is exact.
  smithDivisor : ∀ u v x y scale a b →
    (+ 3) * u ≡ scale * a → v ≡ scale * b →
    (+ 3) * u * x + v * y ≡ scale * (a * x + b * y)
  smithDivisor u v x y scale a b ue ve =
    trans (cong₂ _+_ (cong (λ t → t * x) ue) (cong (λ t → t * y) ve))
      (solve 5 (λ s a b x y → (s :* a) :* x :+ (s :* b) :* y := s :* (a :* x :+ b :* y))
        refl scale a b x y)

  -- Constructor-produced common kernel certificate implies exact
  -- character congruence of source and its canonical representative.
  -- This is the algebraic weld used by quotient projection/consumption.
  constantPhase : ∀ {n a b} (c : C.Receipt n a b) x y x′ y′ →
    T.representative (T.project (C.d c) (C.m c) (C.shear c) x y) ≡
    T.representative (T.project (C.d c) (C.m c) (C.shear c) x′ y′) →
    C.Congruence n a b (A.sub x′ x) (A.sub y′ y)
  constantPhase = C.equalLabelKernel

  -- Omitted final child is exact at every finite index, independent
  -- of the field representation; the modular word cut is subsequent.
  omittedChild : ∀ a xs → A.sub (a + F.sum xs) (F.sum xs) ≡ a
  omittedChild = FC.lastChild
