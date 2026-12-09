module DASHI.Analysis.BishopMachinFiniteCompositionSourceReadbackExact where

-- Johl Brown / DASHI: literal finite rational polynomial composition
-- reads back to the original Bishop atan / imaginary factorial diagonal.
-- Uses the existing rational embedding and original complex carrier weld.
-- No new analytic evaluator or claim of limit-composition acceptance.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; -_; fromℚᵘ)
import Data.Rational.Properties as QP
import Data.Rational.Unnormalised as UQ
import Real as R
import RealProperties as RP
import Sequence as Seq
import DASHI.Analysis.BishopSetoidComplexExact as B
import DASHI.Analysis.BishopMachinRationalCayleyToOriginalComplexExact as Emb
import DASHI.Analysis.BishopMachinOriginalCayleyFinitePrefixExact as Prefix
import DASHI.Analysis.BishopMachinOriginalCayleyPrefixLimitExact as Limit
import DASHI.Analysis.BishopMachinFiniteCompositionPolynomialExact as P
import DASHI.Analysis.BishopMachinOriginalAtanFiniteStageLimitExact as Stage
import DASHI.Analysis.BishopOriginalImaginaryDiagonalLimitExact as Diag
import DASHI.Analysis.BishopOriginalImaginaryFactorialContinuityExact as Trig
import DASHI.Analysis.BishopComplexAlgebraExact as Alg
import DASHI.Analysis.BishopComplexSeriesConvergenceExact as Series
import DASHI.Foundations.BishopMachinArctanConstructionExact as Atan
import DASHI.Foundations.BishopExponentialSeriesConvergenceExact as Exp
import DASHI.Foundations.BishopExponentialPositiveOrderExact as ExpZero
import DASHI.Moonshine.AbelBishopOriginalComplexCarrierWeldExact as Weld
import DASHI.Moonshine.AbelBishopFactorialComplexImaginaryAxisTwoStepExact as Axis
import DASHI.Moonshine.AbelBishopFactorialComplexRealAxisTermsExact as Term
import DASHI.Moonshine.AbelBishopFactorialComplexExpDiskExact as Factor
import DASHI.Physics.YangMills.BalabanBishopConcreteSineCosineTermParityExact as Signed
import DASHI.Physics.YangMills.BalabanClayGate4BishopHalfRadiusRealEstimatesExact as E
import DASHI.Physics.YangMills.YangMillsSubmissionBishopCutsetExact as Round11
import DASHI.Mathematics.Algebra.CayleyDicksonRationalComplexQuaternionExact as C
import Relation.Binary.PropositionalEquality as Eq

embedRaw : (r : UQ.ℚᵘ) → R._≃_ (Emb.embedQ (fromℚᵘ r)) (R._⋆ r)
embedRaw r = RP.⋆-cong (QP.toℚᵘ-fromℚᵘ r)

powerCong : ∀ {x y} → R._≃_ x y → ∀ n → R._≃_ (R.pow x n) (R.pow y n)
powerCong p zero = RP.≃-refl
powerCong p (suc n) = RP.*-cong (powerCong p n) p

signRead : ∀ n → R._≃_ (Emb.embedQ (Prefix.power (- 1ℚ) n)) (Signed.alternatingSign n)
signRead n = RP.≃-trans (Limit.embeddedPower (- 1ℚ) n)
  (powerCong (Emb.embedNegate 1ℚ) n)

atanTermRead : ∀ t n → R._≃_ (Emb.embedQ (P.atanTermQ t n))
  (Atan.atanSignedTerm (Emb.embedQ t) n)
atanTermRead t n =
  RP.≃-trans (Emb.embedMultiply (P.atanCoefficient n) (Prefix.power t (E.oddExponent n)))
    (RP.≃-trans
      (RP.*-cong (Emb.embedMultiply (Prefix.power (- 1ℚ) n) (fromℚᵘ (Atan.inverseOddRational n)))
        (Limit.embeddedPower t (E.oddExponent n)))
      (RP.≃-trans reassociate
        (RP.*-cong (signRead n)
          (RP.*-cong (embedRaw (Atan.inverseOddRational n)) RP.≃-refl))))
  where
  reassociate = let open RP.ℝ-Solver in
    solve 3 (λ a b c → (a ⊗ b) ⊗ c ⊜ a ⊗ (b ⊗ c)) RP.≃-refl
      (Emb.embedQ (Prefix.power (- 1ℚ) n))
      (Emb.embedQ (fromℚᵘ (Atan.inverseOddRational n)))
      (R.pow (Emb.embedQ t) (E.oddExponent n))

atanRead : ∀ t n → R._≃_ (Emb.embedQ (P.atanQ t n))
  (Stage.atanPartial (Emb.embedQ t) n)
atanRead t zero = RP.≃-refl
atanRead t (suc n) = RP.≃-trans (Emb.embedAdd (P.atanQ t n) (P.atanTermQ t n))
  (RP.+-cong (atanRead t n) (atanTermRead t n))

doubleRead : ∀ t n → B._≈C_ (Emb.embedOriginalComplex (P.atanRead t n))
  (B.pureImaginary (Stage.doubleInput (Emb.embedQ t) n))
doubleRead t n = B.complex-equivalent RP.≃-refl
  (RP.≃-trans (Emb.embedAdd (P.atanQ t n) (P.atanQ t n))
    (RP.+-cong (atanRead t n) (atanRead t n)))

powerRead : ∀ z n → B._≈C_ (Emb.embedOriginalComplex (P.powC z n))
  (B.powC (Emb.embedOriginalComplex z) n)
powerRead z zero = B.complex-equivalent RP.≃-refl RP.≃-refl
powerRead z (suc n) =
  B.≈C-trans (Emb.embedOriginalComplexMultiply z (P.powC z n))
    (B.mulCongruent (B.≈C-refl (Emb.embedOriginalComplex z)) (powerRead z n))

-- Factorial coefficient embedding is the actual source inverseFactorial.
factorRead : ∀ n → B._≈C_ (Emb.embedOriginalComplex (P.factor n))
  (B.complex (Factor.factorialCoefficient n) R.0ℝ)
factorRead n = B.complex-equivalent (embedRaw (Exp.inverseFactorial n)) RP.≃-refl

-- Left real-scalar multiplication agrees with the source Algebra.scaleC.
scalarRead : ∀ s z → B._≈C_ (B._*C_ (B.complex s R.0ℝ) z)
  (Weld.toExponential (Alg.scaleC s (Weld.toSeries z)))
scalarRead s (B.complex a b) = B.complex-equivalent
  (let open RP.ℝ-Solver in
    solve 3 (λ s a b → (s ⊗ a) ⊖ (Κ UQ.0ℚᵘ ⊗ b) ⊜ s ⊗ a) RP.≃-refl s a b)
  (let open RP.ℝ-Solver in
    solve 3 (λ s a b → (s ⊗ b) ⊕ (Κ UQ.0ℚᵘ ⊗ a) ⊜ s ⊗ b) RP.≃-refl s a b)

powerWeld : ∀ z n → B._≈C_ (B.powC z n)
  (Weld.toExponential (Alg.powC (Weld.toSeries z) n))
powerWeld z zero = B.≈C-refl B.oneC
powerWeld (B.complex a b) (suc n) =
  B.mulCongruent (B.≈C-refl (B.complex a b)) (powerWeld (B.complex a b) n)

termRead : ∀ z y n → B._≈C_ (Emb.embedOriginalComplex z) (B.pureImaginary y) →
  B._≈C_ (Emb.embedOriginalComplex (C._*c_ (P.factor n) (P.powC z n)))
    (Weld.toExponential (Term.originalBishopFactorialComplexTerm (Axis.imaginaryAxis y) n))
termRead z y n p =
  B.≈C-trans (Emb.embedOriginalComplexMultiply (P.factor n) (P.powC z n))
    (B.≈C-trans (B.mulCongruent (factorRead n)
      (B.≈C-trans (powerRead z n) (B.powCongruent n p)))
      (B.≈C-trans (scalarRead (Factor.factorialCoefficient n) (B.powC (B.pureImaginary y) n))
        (B.complex-equivalent
          (RP.*-cong RP.≃-refl (B.reEquivalent (powerWeld (B.pureImaginary y) n)))
          (RP.*-cong RP.≃-refl (B.imEquivalent (powerWeld (B.pureImaginary y) n))))))

partialRead : ∀ z y n → B._≈C_ (Emb.embedOriginalComplex z) (B.pureImaginary y) →
  B._≈C_ (Emb.embedOriginalComplex (P.expFinite z n))
    (B.complex (Seq.SeriesOf (Trig.term Trig.real y) n)
      (Seq.SeriesOf (Trig.term Trig.imag y) n))
partialRead z y zero p = B.complex-equivalent RP.≃-refl RP.≃-refl
partialRead z y (suc n) p =
  B.≈C-trans (Emb.embedOriginalComplexAdd (P.expFinite z n) (C._*c_ (P.factor n) (P.powC z n)))
    (B.addCongruent (partialRead z y n p) (termRead z y n p))

removeExpZero : ∀ a → R._≃_ a (R._*_ (Exp.bishopExp R.0ℝ) a)
removeExpZero a = RP.≃-symm
  (RP.≃-trans (RP.*-cong ExpZero.bishopExpZero RP.≃-refl) (RP.*-identityˡ a))

-- Every literal finite diagonal is evaluated exactly; this theorem does
-- not assume the equality of the eventual nested and Cayley limits.
diagonalRead : ∀ inputs t n →
  B._≈C_ (Emb.embedOriginalComplex (P.eval (P.diagonal n) (P.real t)))
    (Diag.diagonalPhase inputs (Emb.embedQ t) n)
diagonalRead inputs t n =
  B.≈C-trans (Emb.embedOriginalComplexCongruent (P.diagonalRead t n))
    (B.≈C-trans (partialRead (P.atanRead t n) (Stage.doubleInput (Emb.embedQ t) n) n (doubleRead t n))
      (B.complex-equivalent
        (removeExpZero (Seq.SeriesOf (Trig.term Trig.real (Stage.doubleInput (Emb.embedQ t) n)) n))
        (removeExpZero (Seq.SeriesOf (Trig.term Trig.imag (Stage.doubleInput (Emb.embedQ t) n)) n))))
