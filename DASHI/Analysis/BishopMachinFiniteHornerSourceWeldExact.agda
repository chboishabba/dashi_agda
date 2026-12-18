module DASHI.Analysis.BishopMachinFiniteHornerSourceWeldExact where

-- Johl Brown / DASHI: identify the phase-stripped finite polynomial
-- evaluation with the literal original atan partial and the literal
-- original rational Cayley prefix. No alternative atan or pi.

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (sym)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Integer.Base using (+_)
open import Data.Rational.Unnormalised using (0ℚᵘ; 1ℚᵘ; _/_)
import Data.Rational.Base as Q using (ℚ; _*_; _/_)
import Real as R
import RealProperties as RP
import Sequence as Seq
import DASHI.Analysis.BishopOriginalFiniteCauchyWeightedExact as S
import DASHI.Analysis.BishopOriginalFiniteDividedPowerChainExact as D
import DASHI.Analysis.BishopOriginalFinitePolynomialEvaluationExact as E
import DASHI.Analysis.BishopMachinOriginalPositiveCoefficientExact as M
import DASHI.Analysis.BishopMachinOriginalAtanFiniteStageLimitExact as Stage
import DASHI.Analysis.BishopMachinTwoPointCayleyCompositionExact as Two
import DASHI.Analysis.BishopComplexSeriesConvergenceExact as C
import DASHI.Analysis.BishopComplexAlgebraExact as A
import DASHI.Analysis.BishopComplexCommutativeSemiringLawsExact as L
import DASHI.Moonshine.AbelBishopFactorialComplexImaginaryAxisTwoStepExact as Axis
import DASHI.Moonshine.AbelBishopFactorialComplexImaginaryAxisSignedTermsExact as Signed
import DASHI.Moonshine.AbelBishopOriginalComplexCarrierWeldExact as Weld
import DASHI.Moonshine.AbelBishopFactorialComplexRealAxisTermsExact as F
import DASHI.Foundations.BishopEvenOddFullSequenceConvergenceExact as P
import DASHI.Foundations.BishopMachinArctanConstructionExact as Atan
import DASHI.Physics.YangMills.BalabanClayGate4BishopHalfRadiusRealEstimatesExact as I
import DASHI.Physics.YangMills.BalabanBishopConcreteSineCosineTermParityExact as Sign
import DASHI.Analysis.BishopConcreteSineCosineFiniteTermDerivativeExact as Index
import DASHI.Analysis.BishopMachinOriginalCayleyFinitePrefixExact as Prefix
import DASHI.Analysis.BishopMachinRationalCayleyToOriginalComplexExact as Bridge
import DASHI.Mathematics.Algebra.CayleyDicksonRationalComplexQuaternionExact as CD

open R using (0ℝ; 1ℝ; _*_; _≃_)
open RP using (≃-refl; ≃-symm; ≃-trans)
open C using (_≈C_)
open A using (_+C_; _*C_)
open E using (reflC; transC; symC)
open S using (_≤_; z≤; s≤)

coverEven : ∀ n → P.parityCover (I.evenExponent n) ≡ P.even n
coverEven zero = refl
coverEven (suc n) rewrite coverEven n = refl

coverOdd : ∀ n → P.parityCover (suc (I.evenExponent n)) ≡ P.odd n
coverOdd zero = refl
coverOdd (suc n) rewrite coverOdd n = refl

inputEven : ∀ n → M.input (I.evenExponent n) ≃ 0ℝ
inputEven n rewrite coverEven n = ≃-refl

inputOdd : ∀ n → M.input (suc (I.evenExponent n)) ≃ M.two * R._⋆ (Atan.inverseOddRational n)
inputOdd n rewrite coverOdd n = ≃-refl

evenContribution : ∀ t n →
  E.real (M.input (I.evenExponent n)) *C A.powC (Axis.imaginaryAxis t) (I.evenExponent n)
  ≈C A.zeroC
evenContribution t n =
  transC (A.mulCCongruent (E.realCong (inputEven n)) reflC)
    (L.complexMultiplyLeftZero (A.powC (Axis.imaginaryAxis t) (I.evenExponent n)))

oddPower : ∀ t n → A.powC (Axis.imaginaryAxis t) (suc (I.evenExponent n))
  ≈C Axis.imaginaryAxis (R._*_ (Sign.alternatingSign n) (R.pow t (I.oddExponent n)))
oddPower t n =
  transC (indexPower t n)
    (≃-refl , Signed.originalBishopNegativeSquarePowerSignedOdd t n)
  where
  indexPower : ∀ t n → A.powC (Axis.imaginaryAxis t) (suc (I.evenExponent n))
    ≈C Axis.imaginaryAxis (t * R.pow (Axis.negativeSquare t) n)
  indexPower t n rewrite sym (Index.oddIsSuccessorEven n) =
    Axis.originalBishopImaginaryAxisOddPower t n

oddContribution : ∀ t n →
  E.real (M.input (suc (I.evenExponent n))) *C A.powC (Axis.imaginaryAxis t) (suc (I.evenExponent n))
  ≈C Axis.imaginaryAxis (Two.double (Atan.atanSignedTerm t n))
oddContribution t n =
  let
    r = R._⋆ (Atan.inverseOddRational n)
    s = Sign.alternatingSign n
    p = R.pow t (I.oddExponent n)
    open RP.ℝ-Solver
  in
  transC (A.mulCCongruent (E.realCong (inputOdd n)) (oddPower t n))
    (transC (E.realScale (M.two * r) (Axis.imaginaryAxis (s * p)))
      ((solve 2 (λ t r → t ⊗ r ⊗ Κ 0ℚᵘ ⊜ Κ 0ℚᵘ) ≃-refl M.two r) ,
       (solve 3 (λ r s p → (Κ (+ 2 / 1) ⊗ r) ⊗ (s ⊗ p)
         ⊜ s ⊗ (r ⊗ p) ⊕ s ⊗ (r ⊗ p)) ≃-refl r s p)))

evenSkip : ∀ t n → E.eval (Axis.imaginaryAxis t) M.input (suc (I.evenExponent n))
  ≈C E.eval (Axis.imaginaryAxis t) M.input (I.evenExponent n)
evenSkip t n =
  transC (E.evalLast (Axis.imaginaryAxis t) M.input (I.evenExponent n))
    (transC (A.addCCongruent reflC (evenContribution t n))
      (L.complexAddRightIdentity (E.eval (Axis.imaginaryAxis t) M.input (I.evenExponent n))))

innerEval : ∀ t n → E.eval (Axis.imaginaryAxis t) M.input (I.evenExponent n)
  ≈C Axis.imaginaryAxis (Stage.doubleInput t n)
innerEval t zero = ≃-refl , ≃-symm (RP.+-identityˡ 0ℝ)
innerEval t (suc n) =
  transC (E.evalLast (Axis.imaginaryAxis t) M.input (suc (I.evenExponent n)))
    (transC (A.addCCongruent (transC (evenSkip t n) (innerEval t n)) (oddContribution t n))
      (RP.+-identityˡ 0ℝ ,
       (let open RP.ℝ-Solver in solve 2
         (λ a b → (a ⊕ a) ⊕ (b ⊕ b) ⊜ (a ⊕ b) ⊕ (a ⊕ b)) ≃-refl
           (Stage.atanPartial t n) (Atan.atanSignedTerm t n))))

innerTruncatedEval : ∀ t n →
  E.eval (Axis.imaginaryAxis t) (M.truncate M.input (I.evenExponent n)) (suc (I.evenExponent n))
  ≈C Axis.imaginaryAxis (Stage.doubleInput t n)
innerTruncatedEval t n =
  transC (E.evalLocal (Axis.imaginaryAxis t) (M.truncate M.input (I.evenExponent n)) M.input
    (suc (I.evenExponent n)) (λ j → λ {(s≤ le) → M.truncateLocal M.input (I.evenExponent n) j le}))
    (transC (evenSkip t n) (innerEval t n))

-- The literal rational target prefix, on the existing componentwise
-- series presentation of the same original Bishop complex carrier.
embed : CD.RationalComplex → C.BishopComplex
embed q = Weld.toSeries (Bridge.embedOriginalComplex q)

embedAdd : ∀ x y → embed (CD._+c_ x y) ≈C embed x +C embed y
embedAdd x y = Weld.originalExpEquivalenceToSeries (Bridge.embedOriginalComplexAdd x y)

embedMul : ∀ x y → embed (CD._*c_ x y) ≈C embed x *C embed y
embedMul x y = Weld.originalExpEquivalenceToSeries (Bridge.embedOriginalComplexMultiply x y)

canonTerm : Q.ℚ → Nat → C.BishopComplex
canonTerm t n = E.real M.two *C A.powC (Axis.imaginaryAxis (Bridge.embedQ t)) (suc n)

canonTermSame : ∀ t n → canonTerm t n ≈C embed (Prefix.term t n)
canonTermSame t zero =
  let z = Axis.imaginaryAxis (Bridge.embedQ t)
  in
  transC (A.mulCCongruent reflC (L.complexMultiplyRightIdentity z))
    (transC (E.realScale M.two z)
      ((let open RP.ℝ-Solver in solve 0 (Κ (+ 2 / 1) ⊗ Κ 0ℚᵘ ⊜ Κ 0ℚᵘ) ≃-refl) ,
       ≃-symm (Bridge.embedMultiply (Q._/_ (+ 2) 1) t)))
canonTermSame t (suc n) =
  transC (E.swapMul (E.real M.two) (Axis.imaginaryAxis (Bridge.embedQ t))
      (A.powC (Axis.imaginaryAxis (Bridge.embedQ t)) (suc n)))
    (transC (A.mulCCongruent reflC (canonTermSame t n))
      (symC (embedMul (Prefix.it t) (Prefix.term t n))))

canonicalEval : ∀ t n → E.eval (Axis.imaginaryAxis (Bridge.embedQ t)) M.canonical (suc n)
  ≈C embed (Prefix.prefix t n)
canonicalEval t zero =
  transC (A.addCCongruent reflC (L.complexMultiplyRightZero (Axis.imaginaryAxis (Bridge.embedQ t))))
    (L.complexAddRightIdentity A.oneC)
canonicalEval t (suc n) =
  transC (E.evalLast (Axis.imaginaryAxis (Bridge.embedQ t)) M.canonical (suc n))
    (transC (A.addCCongruent (canonicalEval t n) (canonTermSame t n))
      (symC (embedAdd (Prefix.prefix t n) (Prefix.term t n))))

factorialTermCong : ∀ {x y} → x ≈C y → ∀ m →
  F.originalBishopFactorialComplexTerm x m ≈C F.originalBishopFactorialComplexTerm y m
factorialTermCong eq m = A.scaleCCongruent (A.powCCongruent eq m)
  (D.factorial m)

factorialPrefixCong : ∀ {x y} → x ≈C y → ∀ m → E.factorialPrefix x m ≈C E.factorialPrefix y m
factorialPrefixCong eq zero = reflC
factorialPrefixCong eq (suc m) =
  A.addCCongruent (factorialPrefixCong eq m) (factorialTermCong eq m)

factorialPrefixReadback : ∀ z m → E.factorialPrefix z m ≈C
  C.complex (Seq.SeriesOf (λ j → C.re (F.originalBishopFactorialComplexTerm z j)) m)
    (Seq.SeriesOf (λ j → C.im (F.originalBishopFactorialComplexTerm z j)) m)
factorialPrefixReadback z zero = reflC
factorialPrefixReadback z (suc m) =
  RP.+-cong (proj₁ (factorialPrefixReadback z m)) ≃-refl ,
  RP.+-cong (proj₂ (factorialPrefixReadback z m)) ≃-refl
