module DASHI.Analysis.BishopMachinOriginalCayleyFinitePrefixExact where

-- Johl Brown / DASHI: finite evaluated prefix telescope on the ORIGINAL
-- Cayley coefficient and rational-complex owners. No replacement atan,
-- exp, or pi. This pays finite evaluation of the target series, not the
-- still-open nested source composition/evaluation equality.

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _/_)
open import Data.Rational.Tactic.RingSolver using (solve; solve-∀)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans)
import DASHI.Mathematics.Algebra.CayleyDicksonRationalComplexQuaternionExact as C
import DASHI.Foundations.BishopMachinOriginalCayleyFormalSeriesExact as F
import DASHI.Foundations.BishopMachinOriginalCayleyRationalPointAlgebraExact as P
import DASHI.Analysis.BishopMachinRationalCayleyToOriginalComplexExact as B
import DASHI.Analysis.BishopSetoidComplexExact as BC

scale : ℚ → C.RationalComplex → C.RationalComplex
scale r (C.complex a b) = C.complex (r * a) (r * b)

power : ℚ → Nat → ℚ
power t zero = 1ℚ
power t (suc n) = t * power t n

weighted : ℚ → Nat → C.RationalComplex
weighted t n = scale (power t n) (F.cayleyFormalCoefficient n)

it : ℚ → C.RationalComplex
it t = C.complex 0ℚ t

term : ℚ → Nat → C.RationalComplex
term t zero = C.complex 0ℚ ((+ 2 / 1) * t)
term t (suc n) = C._*c_ (it t) (term t n)

firstWeight : ∀ t → weighted t 1 ≡ term t zero
firstWeight t = C.complexExt (solve (t ∷ [])) (solve (t ∷ []))

rotationScale : ∀ t r z →
  scale (t * r) (C._*c_ F.imaginaryUnit z) ≡ C._*c_ (it t) (scale r z)
rotationScale t r (C.complex a b) = C.complexExt
  (solve (t ∷ r ∷ a ∷ b ∷ [])) (solve (t ∷ r ∷ a ∷ b ∷ []))

termIsOriginal : ∀ t n → weighted t (suc n) ≡ term t n
termIsOriginal t zero = firstWeight t
termIsOriginal t (suc n) =
  trans (rotationScale t (power t (suc n)) (F.cayleyFormalCoefficient (suc n)))
    (cong (C._*c_ (it t)) (termIsOriginal t n))

-- Prefix through degree n of the exact original weighted series.
prefix : ℚ → Nat → C.RationalComplex
prefix t zero = C.oneC
prefix t (suc n) = C._+c_ (prefix t n) (term t n)

prefixOriginalStep : ∀ t n → prefix t (suc n) ≡ C._+c_ (prefix t n) (weighted t (suc n))
prefixOriginalStep t n = cong (C._+c_ (prefix t n)) (sym (termIsOriginal t n))

denom : ℚ → C.RationalComplex
denom = P.cayleyDenominatorAt

numer : ℚ → C.RationalComplex
numer = P.cayleyNumeratorAt

baseTelescope : ∀ t → C._*c_ (denom t) (prefix t zero) ≡ C._-c_ (numer t) (term t zero)
baseTelescope t = C.complexExt (solve (t ∷ [])) (solve (t ∷ []))

distribute : ∀ d x y → C._*c_ d (C._+c_ x y) ≡ C._+c_ (C._*c_ d x) (C._*c_ d y)
distribute (C.complex a b) (C.complex c d) (C.complex e f) =
  C.complexExt (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))

cancelStep : ∀ t z → C._+c_ (C._-c_ (numer t) z) (C._*c_ (denom t) z) ≡
  C._-c_ (numer t) (C._*c_ (it t) z)
cancelStep t (C.complex a b) = C.complexExt (solve (t ∷ a ∷ b ∷ [])) (solve (t ∷ a ∷ b ∷ []))

-- All n: (1-it) S_n = (1+it) - next original coefficient term.
telescope : ∀ t n → C._*c_ (denom t) (prefix t n) ≡ C._-c_ (numer t) (term t n)
telescope t zero = baseTelescope t
telescope t (suc n) =
  trans (distribute (denom t) (prefix t n) (term t n))
    (trans (cong (λ z → C._+c_ z (C._*c_ (denom t) (term t n))) (telescope t n))
      (cancelStep t (term t n)))

subDistrib : ∀ d x y → C._*c_ d (C._-c_ x y) ≡ C._-c_ (C._*c_ d x) (C._*c_ d y)
subDistrib (C.complex a b) (C.complex c d) (C.complex e f) =
  C.complexExt (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))

residualCancel : ∀ z w → C._-c_ (C._-c_ z w) z ≡ C.negC w
residualCancel (C.complex a b) (C.complex c d) =
  C.complexExt (solve (a ∷ b ∷ c ∷ d ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ []))

pointResidual : ∀ t target →
  C._*c_ (denom t) target ≡ numer t →
  (n : Nat) → C._*c_ (denom t) (C._-c_ (prefix t n) target) ≡ C.negC (term t n)
pointResidual t target targetLaw n =
  trans (subDistrib (denom t) (prefix t n) target)
    (trans (cong (λ z → C._-c_ z (C._*c_ (denom t) target)) (telescope t n))
      (trans (cong (C._-c_ (C._-c_ (numer t) (term t n))) targetLaw)
        (residualCancel (numer t) (term t n))))

-- Exact residual norm recurrence, using the ORIGINAL norm law.
normRotation : ∀ t → C.complexNormSq (it t) ≡ t * t
normRotation t = solve (t ∷ [])

normTermStep : ∀ t n → C.complexNormSq (term t (suc n)) ≡ (t * t) * C.complexNormSq (term t n)
normTermStep t n =
  trans (C.complexNormMultiplicative (it t) (term t n))
    (cong (λ r → r * C.complexNormSq (term t n)) (normRotation t))

normTermBase : ∀ t → C.complexNormSq (term t zero) ≡ (+ 4 / 1) * (t * t)
normTermBase t = solve (t ∷ [])

normTermPower : ∀ t n → C.complexNormSq (term t n) ≡ (+ 4 / 1) * power (t * t) (suc n)
normTermPower t zero = trans (normTermBase t)
  (solve (t ∷ []))
normTermPower t (suc n) =
  trans (normTermStep t n)
    (trans (cong (λ r → (t * t) * r) (normTermPower t n))
      (let r = power (t * t) (suc n) in solve (t ∷ r ∷ [])))

fiveResidual : ∀ n →
  C._*c_ (denom P.oneFifth) (C._-c_ (prefix P.oneFifth n) P.cayleyAtOneFifth)
  ≡ C.negC (term P.oneFifth n)
fiveResidual = pointResidual P.oneFifth P.cayleyAtOneFifth P.originalCayleyFiveDenominatorEquation

twoThreeNineResidual : ∀ n →
  C._*c_ (denom P.oneTwoHundredThirtyNinth) (C._-c_ (prefix P.oneTwoHundredThirtyNinth n) P.cayleyAtOneTwoHundredThirtyNinth)
  ≡ C.negC (term P.oneTwoHundredThirtyNinth n)
twoThreeNineResidual = pointResidual P.oneTwoHundredThirtyNinth P.cayleyAtOneTwoHundredThirtyNinth P.originalCayley239DenominatorEquation

-- Actual setoid-native denominator telescope after the existing Q[i]
-- embedding; exact finite stage, no new convergence axiom.
embeddedTelescope : ∀ t n →
  BC._≈C_ (BC._*C_ (B.embedOriginalComplex (denom t)) (B.embedOriginalComplex (prefix t n)))
    (B.embedOriginalComplex (C._-c_ (numer t) (term t n)))
embeddedTelescope t n =
  BC.≈C-trans (BC.≈C-sym (B.embedOriginalComplexMultiply (denom t) (prefix t n)))
    (B.embedOriginalComplexCongruent (telescope t n))

-- Exact error transport at every cutoff. The next error is rotation
-- by it, and TWO steps are scalar multiplication by -t².
error : ℚ → C.RationalComplex → Nat → C.RationalComplex
error t target n = C._-c_ (prefix t n) target

negInvol : ∀ z → C.negC (C.negC z) ≡ z
negInvol (C.complex a b) = C.complexExt (solve (a ∷ b ∷ [])) (solve (a ∷ b ∷ []))

errorAdd : ∀ t target n →
  error t target (suc n) ≡ C._+c_ (error t target n) (term t n)
errorAdd t (C.complex a b) n with prefix t n | term t n
... | C.complex c d | C.complex e f = C.complexExt
  (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ []))

rotationFromDenom : ∀ t z →
  C._+c_ z (C.negC (C._*c_ (denom t) z)) ≡ C._*c_ (it t) z
rotationFromDenom t (C.complex a b) =
  C.complexExt (solve (t ∷ a ∷ b ∷ [])) (solve (t ∷ a ∷ b ∷ []))

errorNext : ∀ t target → C._*c_ (denom t) target ≡ numer t →
  ∀ n → error t target (suc n) ≡ C._*c_ (it t) (error t target n)
errorNext t target law n = trans (errorAdd t target n)
  (trans (cong (C._+c_ (error t target n))
    (trans (sym (negInvol (term t n))) (cong C.negC (sym (pointResidual t target law n)))))
    (rotationFromDenom t (error t target n)))

ratio : ℚ → ℚ
ratio t = 0ℚ - (t * t)

rotateTwice : ∀ t z → C._*c_ (it t) (C._*c_ (it t) z) ≡ scale (ratio t) z
rotateTwice t (C.complex a b) =
  C.complexExt (solve (t ∷ a ∷ b ∷ [])) (solve (t ∷ a ∷ b ∷ []))

errorTwo : ∀ t target → C._*c_ (denom t) target ≡ numer t →
  ∀ n → error t target (suc (suc n)) ≡ scale (ratio t) (error t target n)
errorTwo t target law n =
  trans (errorNext t target law (suc n))
    (trans (cong (C._*c_ (it t)) (errorNext t target law n))
      (rotateTwice t (error t target n)))

scaleUnit : ∀ z → scale 1ℚ z ≡ z
scaleUnit (C.complex a b) = C.complexExt (solve (a ∷ b ∷ [])) (solve (a ∷ b ∷ []))

scaleCompose : ∀ r s z → scale r (scale s z) ≡ scale (r * s) z
scaleCompose r s (C.complex a b) =
  C.complexExt (solve (r ∷ s ∷ a ∷ b ∷ [])) (solve (r ∷ s ∷ a ∷ b ∷ []))
