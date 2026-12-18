module DASHI.Analysis.BishopMachinFiniteCompositionPolynomialExact where

-- Johl Brown / DASHI: finite polynomial composition on the EXISTING
-- rational complex carrier, with literal original atan/factorial
-- coefficients. Finite algebra only: no infinite composition premise.
-- Classical Horner evaluation and Cauchy products retain prior art.
-- Source-written; Agda kernel acceptance outstanding.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; -_; _/_; fromℚᵘ)
open import Data.Rational.Tactic.RingSolver using (solve)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
import DASHI.Mathematics.Algebra.CayleyDicksonRationalComplexQuaternionExact as C
import DASHI.Analysis.BishopMachinOriginalCayleyFinitePrefixExact as Prefix
import DASHI.Foundations.BishopMachinArctanConstructionExact as Atan
import DASHI.Foundations.BishopExponentialSeriesConvergenceExact as Exp
import DASHI.Physics.YangMills.BalabanClayGate4BishopHalfRadiusRealEstimatesExact as E
open C using (RationalComplex; complex; zeroC; oneC; _+c_; _*c_)

Poly : Set
Poly = List RationalComplex

real : ℚ → RationalComplex
real x = complex x 0ℚ

eval : Poly → RationalComplex → RationalComplex
eval [] x = zeroC
eval (a ∷ p) x = a +c (x *c eval p x)

addP : Poly → Poly → Poly
addP [] q = q
addP (a ∷ p) [] = a ∷ p
addP (a ∷ p) (b ∷ q) = (a +c b) ∷ addP p q

scaleP : RationalComplex → Poly → Poly
scaleP a [] = []
scaleP a (b ∷ p) = (a *c b) ∷ scaleP a p

mulP : Poly → Poly → Poly
mulP [] q = []
mulP (a ∷ p) q = addP (scaleP a q) (zeroC ∷ mulP p q)

powP : Poly → Nat → Poly
powP p zero = oneC ∷ []
powP p (suc n) = mulP p (powP p n)

powC : RationalComplex → Nat → RationalComplex
powC z zero = oneC
powC z (suc n) = z *c powC z n

addZeroL : ∀ x → zeroC +c x ≡ x
addZeroL (complex a b) = C.complexExt (solve (a ∷ [])) (solve (b ∷ []))

addZeroR : ∀ x → x +c zeroC ≡ x
addZeroR (complex a b) = C.complexExt (solve (a ∷ [])) (solve (b ∷ []))

mulZeroL : ∀ x → zeroC *c x ≡ zeroC
mulZeroL (complex a b) = C.complexExt (solve (a ∷ b ∷ [])) (solve (a ∷ b ∷ []))

mulZeroR : ∀ x → x *c zeroC ≡ zeroC
mulZeroR (complex a b) = C.complexExt (solve (a ∷ b ∷ [])) (solve (a ∷ b ∷ []))

hornerAdd : ∀ a b x u v →
  (a +c b) +c (x *c (u +c v)) ≡ (a +c (x *c u)) +c (b +c (x *c v))
hornerAdd (complex a b) (complex c d) (complex e f) (complex g h) (complex i j) =
  C.complexExt (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ i ∷ j ∷ []))
    (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ i ∷ j ∷ []))

hornerScale : ∀ a b x u →
  (a *c b) +c (x *c (a *c u)) ≡ a *c (b +c (x *c u))
hornerScale (complex a b) (complex c d) (complex e f) (complex g h) =
  C.complexExt (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ []))
    (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ []))

hornerMul : ∀ a x u v →
  (a *c v) +c (zeroC +c (x *c (u *c v))) ≡ (a +c (x *c u)) *c v
hornerMul (complex a b) (complex c d) (complex e f) (complex g h) =
  C.complexExt (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ []))
    (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ []))

evalAdd : ∀ p q x → eval (addP p q) x ≡ eval p x +c eval q x
evalAdd [] q x = sym (addZeroL (eval q x))
evalAdd (a ∷ p) [] x = sym (addZeroR (eval (a ∷ p) x))
evalAdd (a ∷ p) (b ∷ q) x =
  trans (cong (λ z → (a +c b) +c (x *c z)) (evalAdd p q x))
    (hornerAdd a b x (eval p x) (eval q x))

evalScale : ∀ a p x → eval (scaleP a p) x ≡ a *c eval p x
evalScale a [] x = sym (mulZeroR a)
evalScale a (b ∷ p) x =
  trans (cong (λ z → (a *c b) +c (x *c z)) (evalScale a p x))
    (hornerScale a b x (eval p x))

evalMul : ∀ p q x → eval (mulP p q) x ≡ eval p x *c eval q x
evalMul [] q x = sym (mulZeroL (eval q x))
evalMul (a ∷ p) q x =
  trans (evalAdd (scaleP a q) (zeroC ∷ mulP p q) x)
    (trans (cong₂ _+c_ (evalScale a q x)
      (cong (λ z → zeroC +c (x *c z)) (evalMul p q x)))
      (hornerMul a x (eval p x) (eval q x)))

constantEval : ∀ a x → eval (a ∷ []) x ≡ a
constantEval a x = trans (cong (a +c_) (mulZeroR x)) (addZeroR a)

evalPow : ∀ p n x → eval (powP p n) x ≡ powC (eval p x) n
evalPow p zero x = constantEval oneC x
evalPow p (suc n) x = trans (evalMul p (powP p n) x)
  (cong (eval p x *c_) (evalPow p n x))

monomial : Nat → RationalComplex → Poly
monomial zero a = a ∷ []
monomial (suc n) a = zeroC ∷ monomial n a

mulOneR : ∀ z → z *c oneC ≡ z
mulOneR (complex a b) = C.complexExt (solve (a ∷ b ∷ [])) (solve (a ∷ b ∷ []))

monomialStep : ∀ x p a → x *c (p *c a) ≡ (x *c p) *c a
monomialStep (complex a b) (complex c d) (complex e f) =
  C.complexExt (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))
    (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))

mulOneL : ∀ z → oneC *c z ≡ z
mulOneL (complex a b) = C.complexExt (solve (a ∷ b ∷ [])) (solve (a ∷ b ∷ []))

evalMonomial : ∀ n a x → eval (monomial n a) x ≡ powC x n *c a
evalMonomial zero a x = trans (constantEval a x) (sym (mulOneL a))
evalMonomial (suc n) a x =
  trans (addZeroL (x *c eval (monomial n a) x))
    (trans (cong (x *c_) (evalMonomial n a x))
      (monomialStep x (powC x n) a))

-- Literal finite outer factorial sum; factorial denominator is imported.
factor : Nat → RationalComplex
factor n = real (fromℚᵘ (Exp.inverseFactorial n))

expP : Poly → Nat → Poly
expP p zero = []
expP p (suc n) = addP (expP p n) (scaleP (factor n) (powP p n))

expFinite : RationalComplex → Nat → RationalComplex
expFinite z zero = zeroC
expFinite z (suc n) = expFinite z n +c (factor n *c powC z n)

evalExp : ∀ p n x → eval (expP p n) x ≡ expFinite (eval p x) n
evalExp p zero x = refl
evalExp p (suc n) x =
  trans (evalAdd (expP p n) (scaleP (factor n) (powP p n)) x)
    (cong₂ _+c_ (evalExp p n x)
      (trans (evalScale (factor n) (powP p n) x)
        (cong (factor n *c_) (evalPow p n x))))

-- Literal atan coefficient, including the original sign and odd index.
atanCoefficient : Nat → ℚ
atanCoefficient n = Prefix.power (- 1ℚ) n * fromℚᵘ (Atan.inverseOddRational n)

atanP : Nat → Poly
atanP zero = []
atanP (suc n) =
  addP (atanP n) (monomial (E.oddExponent n)
    (complex 0ℚ ((+ 2 / 1) * atanCoefficient n)))

atanTermQ : ℚ → Nat → ℚ
atanTermQ t n = atanCoefficient n * Prefix.power t (E.oddExponent n)

atanQ : ℚ → Nat → ℚ
atanQ t zero = 0ℚ
atanQ t (suc n) = atanQ t n + atanTermQ t n

realPow : ∀ t n → powC (real t) n ≡ real (Prefix.power t n)
realPow t zero = refl
realPow t (suc n) =
  trans (cong (real t *c_) (realPow t n)) (realProduct t (Prefix.power t n))
  where
  realProduct : ∀ a b → real a *c real b ≡ real (a * b)
  realProduct a b = C.complexExt (solve (a ∷ b ∷ [])) (solve (a ∷ b ∷ []))

atanRead : ℚ → Nat → RationalComplex
atanRead t n = complex 0ℚ (atanQ t n + atanQ t n)

atanStep : ∀ t a b →
  complex 0ℚ (a + a) +c
    (real t *c complex 0ℚ ((+ 2 / 1) * b))
  ≡ complex 0ℚ ((a + b * t) + (a + b * t))
atanStep t a b = C.complexExt (solve (t ∷ a ∷ b ∷ [])) (solve (t ∷ a ∷ b ∷ []))

evalAtan : ∀ t n → eval (atanP n) (real t) ≡ atanRead t n
evalAtan t zero = refl
evalAtan t (suc n) =
  trans (evalAdd (atanP n) (monomial (E.oddExponent n)
    (complex 0ℚ ((+ 2 / 1) * atanCoefficient n))) (real t))
    (trans (cong₂ _+c_ (evalAtan t n)
      (trans (evalMonomial (E.oddExponent n)
        (complex 0ℚ ((+ 2 / 1) * atanCoefficient n)) (real t))
        (cong (λ z → z *c complex 0ℚ ((+ 2 / 1) * atanCoefficient n))
          (realPow t (E.oddExponent n)))))
      (atanStep (Prefix.power t (E.oddExponent n)) (atanQ t n) (atanCoefficient n)))

diagonal : Nat → Poly
diagonal n = expP (atanP n) n

diagonalRead : ∀ t n → eval (diagonal n) (real t) ≡ expFinite (atanRead t n) n
diagonalRead t n = trans (evalExp (atanP n) n (real t))
  (cong (λ z → expFinite z n) (evalAtan t n))

-- Exact degree separation for EVERY finite polynomial, not just the
-- sample degrees of a numerical audit.
low : Nat → Poly → Poly
low zero p = []
low (suc n) [] = []
low (suc n) (a ∷ p) = a ∷ low n p

high : Nat → Poly → Poly
high zero p = p
high (suc n) [] = []
high (suc n) (a ∷ p) = high n p

splitStep : ∀ a x u v w →
  a +c (x *c (u +c (v *c w))) ≡
    (a +c (x *c u)) +c ((x *c v) *c w)
splitStep (complex a b) (complex c d) (complex e f) (complex g h) (complex i j) =
  C.complexExt (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ i ∷ j ∷ []))
    (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ i ∷ j ∷ []))

splitEval : ∀ n p x → eval p x ≡ eval (low n p) x +c (powC x n *c eval (high n p) x)
splitEval zero p x = sym (trans (cong (zeroC +c_) (mulOneL (eval p x))) (addZeroL (eval p x)))
splitEval (suc n) [] x = sym (trans (cong (zeroC +c_) (mulZeroR (powC x (suc n)))) (addZeroL zeroC))
splitEval (suc n) (a ∷ p) x =
  trans (cong (λ z → a +c (x *c z)) (splitEval n p x))
    (splitStep a x (eval (low n p) x) (powC x n) (eval (high n p) x))
