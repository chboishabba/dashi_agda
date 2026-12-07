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

supportUnit : Support 1 unit
supportUnit zero ()
supportUnit (suc j) le = ≃-refl

supportTruncate : ∀ a d → Support (suc d) (M.truncate a d)
supportTruncate a zero zero ()
supportTruncate a zero (suc j) le = ≃-refl
supportTruncate a (suc d) zero ()
supportTruncate a (suc d) (suc j) (s≤ le) = supportTruncate (shift a) d j le

supportScale : ∀ r a k → Support k a → Support k (scale r a)
supportScale r a k sup j le =
  ≃-trans (RP.*-cong ≃-refl (sup j le))
    (let open RP.ℝ-Solver in solve 1 (λ r → r ⊗ Κ 0ℚᵘ ⊜ Κ 0ℚᵘ) ≃-refl r)

supportAdd : ∀ a b m n → Support m a → Support n b → Support (m + n) (add a b)
supportAdd a b m n sa sb j le =
  ≃-trans (RP.+-cong (sa j (leTrans (Bound.lePlusLeft m n) le))
    (sb j (leTrans (Bound.lePlusRight m n) le))) (RP.+-identityˡ 0ℝ)

powerCount : Nat → Nat → Nat
powerCount d zero = 1
powerCount d (suc m) = d + powerCount d m

powerSupport : ∀ a d → Support d a → ∀ m → Support (powerCount d m) (D.power a m)
powerSupport a d sa zero = supportUnit
powerSupport a d sa (suc m) = supportConv d (powerCount d m) a (D.power a m) sa (powerSupport a d sa m)

evalUnit : ∀ z → eval z unit 1 ≈C oneC
evalUnit z =
  transC (A.addCCongruent reflC (L.complexMultiplyRightZero z)) (L.complexAddRightIdentity oneC)

evalPower : ∀ z a d → Support d a → ∀ m →
  eval z (D.power a m) (powerCount d m) ≈C A.powC (eval z a d) m
evalPower z a d sa zero = evalUnit z
evalPower z a d sa (suc m) =
  transC (evalConv z a (D.power a m) d (powerCount d m) sa (powerSupport a d sa m))
    (A.mulCCongruent reflC (evalPower z a d sa m))

dividedSupport : ∀ a d → Support d a → ∀ m → Support (powerCount d m) (D.divided a m)
dividedSupport a d sa m = supportScale (D.factorial m) (D.power a m) (powerCount d m) (powerSupport a d sa m)

evalDivided : ∀ z a d → Support d a → ∀ m →
  eval z (D.divided a m) (powerCount d m) ≈C F.originalBishopFactorialComplexTerm (eval z a d) m
evalDivided z a d sa m =
  transC (evalScale z (D.factorial m) (D.power a m) (powerCount d m))
    (transC (A.mulCCongruent reflC (evalPower z a d sa m))
      (realScale (D.factorial m) (A.powC (eval z a d) m)))

-- A conservative finite support bound, constructed by sums rather
-- than a separate arithmetic closed formula.
outerCount : Nat → Nat → Nat
outerCount d zero = 1
outerCount d (suc m) = outerCount d m + powerCount d (suc m)

outerSupport : ∀ a d → Support d a → ∀ m → Support (outerCount d m) (D.outer a m)
outerSupport a d sa zero = dividedSupport a d sa zero
outerSupport a d sa (suc m) =
  supportAdd (D.outer a m) (D.divided a (suc m)) (outerCount d m) (powerCount d (suc m))
    (outerSupport a d sa m) (dividedSupport a d sa (suc m))

factorialPrefix : BishopComplex → Nat → BishopComplex
factorialPrefix z zero = zeroC
factorialPrefix z (suc m) = factorialPrefix z m +C F.originalBishopFactorialComplexTerm z m

-- Original outer factorial sum evaluated exactly, all finite inner
-- and outer degrees. This is a finite product theorem, not a limit.
evalOuter : ∀ z a d → Support d a → ∀ m →
  eval z (D.outer a m) (outerCount d m) ≈C factorialPrefix (eval z a d) (suc m)
evalOuter z a d sa zero =
  transC (evalDivided z a d sa zero)
    (symC (L.complexAddLeftIdentity (F.originalBishopFactorialComplexTerm (eval z a d) zero)))
evalOuter z a d sa (suc m) =
  let
    p = outerCount d m
    q = powerCount d (suc m)
    old = D.outer a m
    last = D.divided a (suc m)
  in
  transC (evalAdd z old last (p + q))
    (transC (A.addCCongruent
      (evalPad z old p (p + q) (Bound.lePlusLeft p q) (outerSupport a d sa m))
      (evalPad z last q (p + q) (Bound.lePlusRight p q) (dividedSupport a d sa (suc m))))
      (A.addCCongruent (evalOuter z a d sa m) (evalDivided z a d sa (suc m))))

-- Locality of Horner reads, in the same finite coefficient chart.
evalLocal : ∀ z a b n → (∀ j → suc j ≤ n → a j ≃ b j) → eval z a n ≈C eval z b n
evalLocal z a b zero eq = reflC
evalLocal z a b (suc n) eq =
  A.addCCongruent (realCong (eq zero (s≤ z≤)))
    (A.mulCCongruent reflC (evalLocal z (shift a) (shift b) n (λ j le → eq (suc j) (s≤ le))))

evalLast : ∀ z a n → eval z a (suc n) ≈C eval z a n +C (real (a n) *C A.powC z n)
evalLast z a zero =
  transC (A.addCCongruent reflC (L.complexMultiplyRightZero z))
    (transC (L.complexAddRightIdentity (real (a zero)))
      (symC (transC (A.addCCongruent reflC (L.complexMultiplyRightIdentity (real (a zero))))
        (L.complexAddLeftIdentity (real (a zero))))))
evalLast z a (suc n) =
  transC (A.addCCongruent reflC (A.mulCCongruent reflC (evalLast z (shift a) n)))
    (transC (A.addCCongruent reflC
      (L.complexMultiplyDistributesLeft z (eval z (shift a) n) (real (a (suc n)) *C A.powC z n)))
      (transC (symC (L.complexAddAssociative (real (a zero)) (z *C eval z (shift a) n)
        (z *C (real (a (suc n)) *C A.powC z n))))
        (A.addCCongruent reflC (swapMul z (real (a (suc n))) (A.powC z n)))))
