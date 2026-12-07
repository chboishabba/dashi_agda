module DASHI.Analysis.BishopOriginalFinitePolynomialEvaluationExact where

-- Johl Brown / DASHI: finite Horner evaluation on the ORIGINAL
-- Bishop complex carrier and the actual finite convolution owner.
-- Explicit support and padding witnesses; no infinite Fubini.
-- Classical polynomial evaluation homomorphism prior art.

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Rational.Unnormalised using (0ℚᵘ; 1ℚᵘ)
import Real as R
import RealProperties as RP
import DASHI.Analysis.BishopOriginalFiniteCauchyWeightedExact as S
import DASHI.Analysis.BishopOriginalFiniteDividedPowerChainExact as D
import DASHI.Analysis.BishopMachinOriginalPositiveCoefficientExact as M
import DASHI.Analysis.BishopMachinOriginalPositiveCoefficientBoundExact as Bound
import DASHI.Analysis.BishopComplexSeriesConvergenceExact as C
import DASHI.Analysis.BishopComplexAlgebraExact as A
import DASHI.Analysis.BishopComplexCommutativeSemiringLawsExact as L
import DASHI.Moonshine.AbelBishopFactorialComplexRealAxisTermsExact as F

open R using (0ℝ; 1ℝ; _+_; _*_; _≃_)
open S using (Series; _≈_; _≤_; z≤; s≤; conv; add; scale; shift; nil; unit)
open C using (BishopComplex; complex; _≈C_)
open A using (_+C_; _*C_; zeroC; oneC; scaleC)
open RP using (≃-refl; ≃-symm; ≃-trans)

reflC : ∀ {x : BishopComplex} → x ≈C x
reflC = ≃-refl , ≃-refl

transC : ∀ {x y z} → x ≈C y → y ≈C z → x ≈C z
transC (a , b) (c , d) = ≃-trans a c , ≃-trans b d

symC : ∀ {x y} → x ≈C y → y ≈C x
symC (a , b) = ≃-symm a , ≃-symm b

real : R.ℝ → BishopComplex
real = F.realAxis

realCong : ∀ {x y} → x ≃ y → real x ≈C real y
realCong eq = eq , ≃-refl

realAdd : ∀ x y → real (x + y) ≈C real x +C real y
realAdd x y = ≃-refl , ≃-symm (RP.+-identityˡ 0ℝ)

realMul : ∀ x y → real (x * y) ≈C real x *C real y
realMul x y =
  (let open RP.ℝ-Solver in solve 2 (λ x y → x ⊗ y ⊜ x ⊗ y ⊖ Κ 0ℚᵘ ⊗ Κ 0ℚᵘ) ≃-refl x y) ,
  (let open RP.ℝ-Solver in solve 2 (λ x y → Κ 0ℚᵘ ⊜ x ⊗ Κ 0ℚᵘ ⊕ Κ 0ℚᵘ ⊗ y) ≃-refl x y)

realScale : ∀ r z → real r *C z ≈C scaleC r z
realScale r (complex a b) =
  (let open RP.ℝ-Solver in solve 3 (λ r a b → r ⊗ a ⊖ Κ 0ℚᵘ ⊗ b ⊜ r ⊗ a) ≃-refl r a b) ,
  (let open RP.ℝ-Solver in solve 3 (λ r a b → r ⊗ b ⊕ Κ 0ℚᵘ ⊗ a ⊜ r ⊗ b) ≃-refl r a b)

-- Finite Horner evaluation of exactly n coefficients.
eval : BishopComplex → Series → Nat → BishopComplex
eval z a zero = zeroC
eval z a (suc n) = real (a zero) +C (z *C eval z (shift a) n)

evalCong : ∀ z {a b} → a ≈ b → ∀ n → eval z a n ≈C eval z b n
evalCong z eq zero = reflC
evalCong z eq (suc n) = A.addCCongruent (realCong (eq zero))
  (A.mulCCongruent reflC (evalCong z (λ j → eq (suc j)) n))

evalZero : ∀ z n → eval z nil n ≈C zeroC
evalZero z zero = reflC
evalZero z (suc n) =
  transC (A.addCCongruent reflC (A.mulCCongruent reflC (evalZero z n)))
    (transC (A.addCCongruent reflC (L.complexMultiplyRightZero z)) (L.complexAddLeftIdentity zeroC))

shuffleAdd : ∀ a b c d → (a +C b) +C (c +C d) ≈C (a +C c) +C (b +C d)
shuffleAdd (complex a b) (complex c d) (complex e f) (complex g h) =
  S.shuffle a c e g , S.shuffle b d f h

evalAdd : ∀ z a b n → eval z (add a b) n ≈C eval z a n +C eval z b n
evalAdd z a b zero = symC (L.complexAddLeftIdentity zeroC)
evalAdd z a b (suc n) =
  transC (A.addCCongruent (realAdd (a zero) (b zero))
    (transC (A.mulCCongruent reflC (evalAdd z (shift a) (shift b) n))
      (L.complexMultiplyDistributesLeft z (eval z (shift a) n) (eval z (shift b) n))))
    (shuffleAdd (real (a zero)) (real (b zero)) (z *C eval z (shift a) n) (z *C eval z (shift b) n))

swapMul : ∀ x y z → x *C (y *C z) ≈C y *C (x *C z)
swapMul x y z =
  transC (symC (L.complexMultiplyAssociative x y z))
    (transC (A.mulCCongruent (L.complexMultiplyCommutative x y) reflC)
      (L.complexMultiplyAssociative y x z))

evalScale : ∀ z r a n → eval z (scale r a) n ≈C real r *C eval z a n
evalScale z r a zero = symC (L.complexMultiplyRightZero (real r))
evalScale z r a (suc n) =
  transC (A.addCCongruent (realMul r (a zero))
    (transC (A.mulCCongruent reflC (evalScale z r (shift a) n))
      (swapMul z (real r) (eval z (shift a) n))))
    (symC (L.complexMultiplyDistributesLeft (real r) (real (a zero)) (z *C eval z (shift a) n)))

-- Direct finite convolution evaluation decomposition.
convEvalStep : ∀ z a b n → eval z (conv a b) (suc n) ≈C
  (real (a zero) *C eval z b (suc n)) +C (z *C eval z (conv (shift a) b) n)
convEvalStep z a b n =
  transC (A.addCCongruent (realMul (a zero) (b zero))
    (A.mulCCongruent reflC
      (transC (evalCong z (S.shiftConv a b) n)
        (transC (evalAdd z (scale (a zero) (shift b)) (conv (shift a) b) n)
          (A.addCCongruent (evalScale z (a zero) (shift b) n) reflC)))))
    (transC (A.addCCongruent reflC
      (L.complexMultiplyDistributesLeft z (real (a zero) *C eval z (shift b) n)
        (eval z (conv (shift a) b) n)))
      (transC (A.addCCongruent reflC
        (A.addCCongruent (swapMul z (real (a zero)) (eval z (shift b) n)) reflC))
        (transC (symC (L.complexAddAssociative (real (a zero) *C real (b zero))
          (real (a zero) *C (z *C eval z (shift b) n)) (z *C eval z (conv (shift a) b) n)))
          (A.addCCongruent
            (symC (L.complexMultiplyDistributesLeft (real (a zero)) (real (b zero)) (z *C eval z (shift b) n)))
            reflC))))

Support : Nat → Series → Set
Support k a = ∀ j → k ≤ j → a j ≃ 0ℝ

leTrans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
leTrans z≤ q = z≤
leTrans (s≤ p) (s≤ q) = s≤ (leTrans p q)

supportShift : ∀ {k a} → Support (suc k) a → Support k (shift a)
supportShift sup j le = sup (suc j) (s≤ le)

supportConv : ∀ m n a b → Support m a → Support n b → Support (m + n) (conv a b)
supportConv zero n a b sa sb j le =
  ≃-trans (S.convCong (λ k → sa k z≤) D.pointRefl j) (S.convZeroL b j)
supportConv (suc m) n a b sa sb zero ()
supportConv (suc m) n a b sa sb (suc j) (s≤ le) =
  ≃-trans (RP.+-cong
      (RP.*-cong ≃-refl (sb (suc j) (S.leStep (leTrans (Bound.lePlusRight m n) le))))
      (supportConv m n (shift a) b (supportShift sa) sb j le))
    (let open RP.ℝ-Solver in solve 1 (λ x → x ⊗ Κ 0ℚᵘ ⊕ Κ 0ℚᵘ ⊜ Κ 0ℚᵘ) ≃-refl (a zero))

-- Pad or remove any trailing zeros without changing evaluation.
evalPad : ∀ z a m n → m ≤ n → Support m a → eval z a n ≈C eval z a m
evalPad z a zero n le sup =
  transC (evalCong z (λ j → sup j z≤) n) (evalZero z n)
evalPad z a (suc m) zero () sup
evalPad z a (suc m) (suc n) (s≤ le) sup =
  A.addCCongruent reflC (A.mulCCongruent reflC (evalPad z (shift a) m n le (supportShift sup)))

-- Actual finite evaluation homomorphism for any explicit support.
evalConv : ∀ z a b m n → Support m a → Support n b →
  eval z (conv a b) (m + n) ≈C eval z a m *C eval z b n
evalConv z a b zero n sa sb =
  transC (evalCong z (λ j → ≃-trans (S.convCong (λ k → sa k z≤) D.pointRefl j) (S.convZeroL b j)) n)
    (transC (evalZero z n) (symC (L.complexMultiplyLeftZero (eval z b n))))
evalConv z a b (suc m) n sa sb =
  transC (convEvalStep z a b (m + n))
    (transC (A.addCCongruent
      (A.mulCCongruent reflC (evalPad z b n (suc (m + n)) (S.leStep (Bound.lePlusRight m n)) sb))
      (A.mulCCongruent reflC (evalConv z (shift a) b m n (supportShift sa) sb)))
      (transC (A.addCCongruent reflC
        (symC (L.complexMultiplyAssociative z (eval z (shift a) m) (eval z b n))))
        (symC (L.complexMultiplyDistributesRight (real (a zero)) (z *C eval z (shift a) m) (eval z b n)))))
