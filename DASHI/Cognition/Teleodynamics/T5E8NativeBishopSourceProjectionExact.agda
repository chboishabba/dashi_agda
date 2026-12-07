module DASHI.Cognition.Teleodynamics.T5E8NativeBishopSourceProjectionExact where

-- Johl Brown / DASHI: literal Elser--Sloane source-coordinate
-- projectors, using native Bishop complex matrix evaluation.
-- Classical Elser--Sloane and Coxeter retain attribution.
-- Source-written; kernel acceptance separate.
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Integer using (ℤ; +_; -[1+_]; _+_; _*_)
open import Data.Rational.Base using (_/_)
open import Relation.Binary.PropositionalEquality using (cong; sym)
import Data.Fin.Base as Fin
import DASHI.Analysis.BishopSetoidComplexExact as C
import DASHI.Analysis.BishopRationalPolynomialEvaluationExact as A
import DASHI.Analysis.BishopMachinFiniteCompositionPolynomialExact as P
import DASHI.Analysis.BishopMachinRationalCayleyToOriginalComplexExact as Emb
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopMetricDataExact as D
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopMatrixExact as M
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopReadbackExact as R
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopTraceExact as T
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopGoldenProjectionExact as G
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopSourceProjectorDataExact as S
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopCyclotomicModesExact as Modes
import DASHI.Cognition.Teleodynamics.T5E8CoxeterCyclotomicChartExact as Chart
import DASHI.Cognition.Teleodynamics.T5E8CoxeterElserSloaneWeldExact as Source
import DASHI.Cognition.Teleodynamics.T5E8DirectionalLatticeExact as E
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopCoxeterReadExact as Read
import DASHI.Mathematics.Algebra.CayleyDicksonRationalComplexQuaternionExact as Q
import DASHI.Physics.YangMills.YangMillsSubmissionBishopCutsetExact as Round11
open C using (BishopComplex; zeroC; oneC; _≈C_; _+C_; _*C_; ≈C-refl; ≈C-trans; ≈C-sym; mulCongruent; addCongruent)

actCong : ∀ a {x y} → (∀ j → x j ≈C y j) → ∀ i → M.act a x i ≈C M.act a y i
actCong a eq i = M.sumCong 8 (λ j → mulCongruent (≈C-refl _) (eq j))

scaleV : BishopComplex → M.Vector → M.Vector
scaleV c x i = c *C x i

actScale : ∀ a c x i → M.act a (scaleV c x) i ≈C c *C M.act a x i
actScale a c x i =
  ≈C-trans (M.sumCong 8 (λ j → M.scalarSwap (a i j) c (x j)))
    (≈C-sym (M.sumMulL 8 c (λ j → a i j *C x j)))

ten inv10 : BishopComplex
ten = Emb.embedOriginalComplex (P.real (+ 10 / 1))
inv10 = Emb.embedOriginalComplex (P.real (+ 1 / 10))

unit10 : inv10 *C ten ≈C oneC
unit10 = ≈C-trans (≈C-sym (Emb.embedOriginalComplexMultiply (P.real (+ 1 / 10)) (P.real (+ 10 / 1))))
  (≈C-refl oneC)

N : Bool → D.Matrix
N true = S.plusN
N false = S.minusN

sourceN : Bool → D.Matrix
sourceN true = S.plusSourceN
sourceN false = S.minusSourceN

target : Bool → D.Matrix
target true = S.plusTarget
target false = S.minusTarget

quotient : Bool → D.Matrix
quotient true = S.plusQuotient
quotient false = S.minusQuotient

keep : Bool → M.Vector → M.Vector
keep true = G.keepPhysical
keep false = G.keepInternal

keepCong : ∀ b {x y} → (∀ i → x i ≈C y i) → ∀ i → keep b x i ≈C keep b y i
keepCong true = G.physicalCong
keepCong false = G.internalCong

modeCertificate : ∀ b i j → D.product D.forward (N b) i j ≡ P.addP (target b i j) (P.mulP (quotient b i j) Modes.phi30)
modeCertificate true = S.plusMode
modeCertificate false = S.minusMode

chartCertificate : ∀ b i j → D.product S.sourceChart (N b) i j ≡ D.product (sourceN b) S.sourceChart i j
chartCertificate true = S.plusChart
chartCertificate false = S.minusChart

rowFactor : Bool → D.I → Q.RationalComplex
rowFactor b i with G.physicalMode i | b
... | true | true = P.real (+ 10 / 1)
... | false | false = P.real (+ 10 / 1)
... | true | false = Q.zeroC
... | false | true = Q.zeroC

rowCertificate : ∀ b i j → target b i j ≡ P.scaleP (rowFactor b i) (D.forward i j)
rowCertificate true Fin.zero Fin.zero = refl
rowCertificate true Fin.zero (Fin.suc Fin.zero) = refl
rowCertificate true Fin.zero (Fin.suc (Fin.suc Fin.zero)) = refl
rowCertificate true Fin.zero (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl
rowCertificate true Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = refl
rowCertificate true Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = refl
rowCertificate true Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = refl
rowCertificate true Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = refl
rowCertificate true (Fin.suc Fin.zero) Fin.zero = refl
rowCertificate true (Fin.suc Fin.zero) (Fin.suc Fin.zero) = refl
rowCertificate true (Fin.suc Fin.zero) (Fin.suc (Fin.suc Fin.zero)) = refl
rowCertificate true (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl
rowCertificate true (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = refl
rowCertificate true (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = refl
rowCertificate true (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = refl
rowCertificate true (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = refl
rowCertificate true (Fin.suc (Fin.suc Fin.zero)) Fin.zero = refl
rowCertificate true (Fin.suc (Fin.suc Fin.zero)) (Fin.suc Fin.zero) = refl
rowCertificate true (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc Fin.zero)) = refl
rowCertificate true (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl
rowCertificate true (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = refl
rowCertificate true (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = refl
rowCertificate true (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = refl
rowCertificate true (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc Fin.zero))) Fin.zero = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc Fin.zero) = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc Fin.zero)) = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) Fin.zero = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc Fin.zero) = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc Fin.zero)) = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) Fin.zero = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc Fin.zero) = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc Fin.zero)) = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) Fin.zero = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc Fin.zero) = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc Fin.zero)) = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) Fin.zero = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc Fin.zero) = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc Fin.zero)) = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = refl
rowCertificate true (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = refl
rowCertificate false Fin.zero Fin.zero = refl
rowCertificate false Fin.zero (Fin.suc Fin.zero) = refl
rowCertificate false Fin.zero (Fin.suc (Fin.suc Fin.zero)) = refl
rowCertificate false Fin.zero (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl
rowCertificate false Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = refl
rowCertificate false Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = refl
rowCertificate false Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = refl
rowCertificate false Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = refl
rowCertificate false (Fin.suc Fin.zero) Fin.zero = refl
rowCertificate false (Fin.suc Fin.zero) (Fin.suc Fin.zero) = refl
rowCertificate false (Fin.suc Fin.zero) (Fin.suc (Fin.suc Fin.zero)) = refl
rowCertificate false (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl
rowCertificate false (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = refl
rowCertificate false (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = refl
rowCertificate false (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = refl
rowCertificate false (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = refl
rowCertificate false (Fin.suc (Fin.suc Fin.zero)) Fin.zero = refl
rowCertificate false (Fin.suc (Fin.suc Fin.zero)) (Fin.suc Fin.zero) = refl
rowCertificate false (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc Fin.zero)) = refl
rowCertificate false (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl
rowCertificate false (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = refl
rowCertificate false (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = refl
rowCertificate false (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = refl
rowCertificate false (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc Fin.zero))) Fin.zero = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc Fin.zero) = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc Fin.zero)) = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) Fin.zero = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc Fin.zero) = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc Fin.zero)) = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) Fin.zero = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc Fin.zero) = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc Fin.zero)) = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) Fin.zero = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc Fin.zero) = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc Fin.zero)) = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) Fin.zero = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc Fin.zero) = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc Fin.zero)) = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = refl
rowCertificate false (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = refl

targetAction : ∀ z b x i → M.act (M.evaluate z (target b)) x i ≈C ten *C keep b (M.forwardMap z x) i
targetAction z b x i =
  ≈C-trans (M.sumCong 8 (λ j → mulCongruent
    (≈C-trans (Modes.evalCong z (rowCertificate b i j)) (A.evalScale (rowFactor b i) (D.forward i j) z)) (≈C-refl (x j))))
    (≈C-trans (M.sumCong 8 (λ j → A.mulAssoc (Emb.embedOriginalComplex (rowFactor b i)) (M.evaluate z D.forward i j) (x j)))
      (≈C-trans (≈C-sym (M.sumMulL 8 (Emb.embedOriginalComplex (rowFactor b i)) (λ j → M.evaluate z D.forward i j *C x j)))
        (rowRead b i)))
  where
  rowRead : ∀ b i → Emb.embedOriginalComplex (rowFactor b i) *C M.forwardMap z x i ≈C ten *C keep b (M.forwardMap z x) i
  rowRead true Fin.zero = ≈C-refl (ten *C M.forwardMap z x Fin.zero)
  rowRead true (Fin.suc Fin.zero) = ≈C-trans (A.mulZeroL (M.forwardMap z x (Fin.suc Fin.zero))) (≈C-sym (A.mulZeroR ten))
  rowRead true (Fin.suc (Fin.suc Fin.zero)) = ≈C-refl (ten *C M.forwardMap z x (Fin.suc (Fin.suc Fin.zero)))
  rowRead true (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = ≈C-trans (A.mulZeroL (M.forwardMap z x (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (≈C-sym (A.mulZeroR ten))
  rowRead true (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = ≈C-trans (A.mulZeroL (M.forwardMap z x (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (≈C-sym (A.mulZeroR ten))
  rowRead true (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = ≈C-refl (ten *C M.forwardMap z x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))
  rowRead true (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = ≈C-trans (A.mulZeroL (M.forwardMap z x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))) (≈C-sym (A.mulZeroR ten))
  rowRead true (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = ≈C-refl (ten *C M.forwardMap z x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))
  rowRead false Fin.zero = ≈C-trans (A.mulZeroL (M.forwardMap z x Fin.zero)) (≈C-sym (A.mulZeroR ten))
  rowRead false (Fin.suc Fin.zero) = ≈C-refl (ten *C M.forwardMap z x (Fin.suc Fin.zero))
  rowRead false (Fin.suc (Fin.suc Fin.zero)) = ≈C-trans (A.mulZeroL (M.forwardMap z x (Fin.suc (Fin.suc Fin.zero)))) (≈C-sym (A.mulZeroR ten))
  rowRead false (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = ≈C-refl (ten *C M.forwardMap z x (Fin.suc (Fin.suc (Fin.suc Fin.zero))))
  rowRead false (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = ≈C-refl (ten *C M.forwardMap z x (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))
  rowRead false (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = ≈C-trans (A.mulZeroL (M.forwardMap z x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (≈C-sym (A.mulZeroR ten))
  rowRead false (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = ≈C-refl (ten *C M.forwardMap z x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))
  rowRead false (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = ≈C-trans (A.mulZeroL (M.forwardMap z x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))) (≈C-sym (A.mulZeroR ten))

modalNumerator : ∀ z → A.eval Modes.phi30 z ≈C zeroC → ∀ b x i →
  M.forwardMap z (M.act (M.evaluate z (N b)) x) i ≈C ten *C keep b (M.forwardMap z x) i
modalNumerator z root b x i =
  ≈C-trans (M.compose (M.evaluate z D.forward) (M.evaluate z (N b)) x i)
    (≈C-trans (M.sumCong 8 (λ j → mulCongruent
      (≈C-trans (≈C-sym (M.evalProduct z D.forward (N b) i j))
        (M.certificate z _ _ _ root (modeCertificate b i j))) (≈C-refl (x j))))
      (targetAction z b x i))

sourceNumerator : ∀ z b x i →
  M.act (M.evaluate z S.sourceChart) (M.act (M.evaluate z (N b)) x) i
  ≈C M.act (M.evaluate z (sourceN b)) (M.act (M.evaluate z S.sourceChart) x) i
sourceNumerator z b x i =
  ≈C-trans (M.compose (M.evaluate z S.sourceChart) (M.evaluate z (N b)) x i)
    (≈C-trans (M.sumCong 8 (λ j → mulCongruent
      (≈C-trans (≈C-sym (M.evalProduct z S.sourceChart (N b) i j))
        (≈C-trans (Modes.evalCong z (chartCertificate b i j)) (M.evalProduct z (sourceN b) S.sourceChart i j)))
      (≈C-refl (x j))))
      (≈C-sym (M.compose (M.evaluate z (sourceN b)) (M.evaluate z S.sourceChart) x i)))

direct : BishopComplex → Bool → M.Vector → M.Vector
direct z b x = scaleV inv10 (M.act (M.evaluate z (N b)) x)

sourceDirect : BishopComplex → Bool → M.Vector → M.Vector
sourceDirect z b x = scaleV inv10 (M.act (M.evaluate z (sourceN b)) x)

directMode : ∀ z → A.eval Modes.phi30 z ≈C zeroC → ∀ b x i →
  M.forwardMap z (direct z b x) i ≈C keep b (M.forwardMap z x) i
directMode z root b x i =
  ≈C-trans (actScale (M.evaluate z D.forward) inv10 (M.act (M.evaluate z (N b)) x) i)
    (≈C-trans (mulCongruent (≈C-refl inv10) (modalNumerator z root b x i))
      (≈C-trans (≈C-sym (A.mulAssoc inv10 ten (keep b (M.forwardMap z x) i)))
        (≈C-trans (mulCongruent unit10 (≈C-refl _)) (A.mulOneL _))))

sourceDirectWeld : ∀ z b x i →
  M.act (M.evaluate z S.sourceChart) (direct z b x) i
  ≈C sourceDirect z b (M.act (M.evaluate z S.sourceChart) x) i
sourceDirectWeld z b x i =
  ≈C-trans (actScale (M.evaluate z S.sourceChart) inv10 (M.act (M.evaluate z (N b)) x) i)
    (mulCongruent (≈C-refl inv10) (sourceNumerator z b x i))

module Native (inputs : Round11.BishopCutset) where
  module NRead = R.Native inputs
  module Projection = G.Native inputs
  zeta : BishopComplex
  zeta = NRead.B.Phase.zeta

  spectralIsDirect : ∀ b x i →
    M.inverseMap zeta (keep b (M.forwardMap zeta x)) i ≈C direct zeta b x i
  spectralIsDirect b x i =
    ≈C-trans (mulCongruent (≈C-refl M.inv15)
      (actCong (M.evaluate zeta D.inverse15) (λ j → ≈C-sym (directMode zeta NRead.root b x j)) i))
      (M.leftInverse zeta NRead.root (direct zeta b x) i)

  spectralSourceWeld : ∀ b x i →
    M.act (M.evaluate zeta S.sourceChart) (M.inverseMap zeta (keep b (M.forwardMap zeta x))) i
    ≈C sourceDirect zeta b (M.act (M.evaluate zeta S.sourceChart) x) i
  spectralSourceWeld b x i =
    ≈C-trans (actCong (M.evaluate zeta S.sourceChart) (spectralIsDirect b x) i)
      (sourceDirectWeld zeta b x i)

-- Literal Table-I source coordinate readback on arbitrary integral x.
module IS where
  open import Data.Integer.Solver using (module +-*-Solver)
  open +-*-Solver public using (solve; con; _:+_; _:*_; _:=_)

sourceInt : D.I → D.I → ℤ
sourceInt Fin.zero Fin.zero = (-[1+ 0 ])
sourceInt Fin.zero (Fin.suc Fin.zero) = (+ 0)
sourceInt Fin.zero (Fin.suc (Fin.suc Fin.zero)) = (-[1+ 0 ])
sourceInt Fin.zero (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = (-[1+ 0 ])
sourceInt Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = (+ 0)
sourceInt Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = (+ 0)
sourceInt Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = (-[1+ 0 ])
sourceInt Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = (+ 0)
sourceInt (Fin.suc Fin.zero) Fin.zero = (+ 1)
sourceInt (Fin.suc Fin.zero) (Fin.suc Fin.zero) = (+ 0)
sourceInt (Fin.suc Fin.zero) (Fin.suc (Fin.suc Fin.zero)) = (-[1+ 0 ])
sourceInt (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = (+ 1)
sourceInt (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = (+ 0)
sourceInt (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = (+ 0)
sourceInt (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = (+ 1)
sourceInt (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = (+ 0)
sourceInt (Fin.suc (Fin.suc Fin.zero)) Fin.zero = (-[1+ 0 ])
sourceInt (Fin.suc (Fin.suc Fin.zero)) (Fin.suc Fin.zero) = (+ 0)
sourceInt (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc Fin.zero)) = (+ 1)
sourceInt (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = (-[1+ 0 ])
sourceInt (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = (+ 2)
sourceInt (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = (+ 0)
sourceInt (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = (-[1+ 0 ])
sourceInt (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = (+ 2)
sourceInt (Fin.suc (Fin.suc (Fin.suc Fin.zero))) Fin.zero = (-[1+ 0 ])
sourceInt (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc Fin.zero) = (+ 2)
sourceInt (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc Fin.zero)) = (-[1+ 0 ])
sourceInt (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = (-[1+ 0 ])
sourceInt (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = (+ 2)
sourceInt (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = (-[1+ 1 ])
sourceInt (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = (+ 1)
sourceInt (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = (+ 0)
sourceInt (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) Fin.zero = (+ 1)
sourceInt (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc Fin.zero) = (-[1+ 1 ])
sourceInt (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc Fin.zero)) = (+ 1)
sourceInt (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = (-[1+ 0 ])
sourceInt (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = (+ 0)
sourceInt (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = (+ 0)
sourceInt (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = (-[1+ 0 ])
sourceInt (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = (+ 0)
sourceInt (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) Fin.zero = (-[1+ 0 ])
sourceInt (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc Fin.zero) = (+ 0)
sourceInt (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc Fin.zero)) = (-[1+ 0 ])
sourceInt (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = (+ 1)
sourceInt (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = (+ 0)
sourceInt (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = (-[1+ 1 ])
sourceInt (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = (+ 1)
sourceInt (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = (+ 0)
sourceInt (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) Fin.zero = (-[1+ 0 ])
sourceInt (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc Fin.zero) = (+ 0)
sourceInt (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc Fin.zero)) = (+ 1)
sourceInt (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = (-[1+ 0 ])
sourceInt (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = (+ 0)
sourceInt (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = (+ 0)
sourceInt (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = (+ 1)
sourceInt (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = (+ 0)
sourceInt (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) Fin.zero = (-[1+ 0 ])
sourceInt (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc Fin.zero) = (+ 0)
sourceInt (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc Fin.zero)) = (+ 1)
sourceInt (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = (-[1+ 0 ])
sourceInt (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = (+ 0)
sourceInt (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = (+ 0)
sourceInt (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = (-[1+ 0 ])
sourceInt (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = (+ 2)

sourceEntry : ∀ z i j → M.evaluate z S.sourceChart i j ≈C T.embedZ (sourceInt i j)
sourceEntry z Fin.zero Fin.zero =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (-[1+ 0 ])))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (-[1+ 0 ])))
sourceEntry z Fin.zero (Fin.suc Fin.zero) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 0)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 0)))
sourceEntry z Fin.zero (Fin.suc (Fin.suc Fin.zero)) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (-[1+ 0 ])))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (-[1+ 0 ])))
sourceEntry z Fin.zero (Fin.suc (Fin.suc (Fin.suc Fin.zero))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (-[1+ 0 ])))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (-[1+ 0 ])))
sourceEntry z Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 0)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 0)))
sourceEntry z Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 0)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 0)))
sourceEntry z Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (-[1+ 0 ])))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (-[1+ 0 ])))
sourceEntry z Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 0)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 0)))
sourceEntry z (Fin.suc Fin.zero) Fin.zero =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 1)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 1)))
sourceEntry z (Fin.suc Fin.zero) (Fin.suc Fin.zero) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 0)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 0)))
sourceEntry z (Fin.suc Fin.zero) (Fin.suc (Fin.suc Fin.zero)) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (-[1+ 0 ])))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (-[1+ 0 ])))
sourceEntry z (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 1)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 1)))
sourceEntry z (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 0)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 0)))
sourceEntry z (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 0)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 0)))
sourceEntry z (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 1)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 1)))
sourceEntry z (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 0)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 0)))
sourceEntry z (Fin.suc (Fin.suc Fin.zero)) Fin.zero =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (-[1+ 0 ])))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (-[1+ 0 ])))
sourceEntry z (Fin.suc (Fin.suc Fin.zero)) (Fin.suc Fin.zero) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 0)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 0)))
sourceEntry z (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc Fin.zero)) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 1)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 1)))
sourceEntry z (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (-[1+ 0 ])))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (-[1+ 0 ])))
sourceEntry z (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 2)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 2)))
sourceEntry z (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 0)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 0)))
sourceEntry z (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (-[1+ 0 ])))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (-[1+ 0 ])))
sourceEntry z (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 2)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 2)))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc Fin.zero))) Fin.zero =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (-[1+ 0 ])))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (-[1+ 0 ])))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc Fin.zero) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 2)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 2)))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc Fin.zero)) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (-[1+ 0 ])))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (-[1+ 0 ])))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (-[1+ 0 ])))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (-[1+ 0 ])))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 2)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 2)))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (-[1+ 1 ])))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (-[1+ 1 ])))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 1)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 1)))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 0)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 0)))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) Fin.zero =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 1)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 1)))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc Fin.zero) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (-[1+ 1 ])))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (-[1+ 1 ])))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc Fin.zero)) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 1)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 1)))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (-[1+ 0 ])))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (-[1+ 0 ])))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 0)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 0)))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 0)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 0)))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (-[1+ 0 ])))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (-[1+ 0 ])))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 0)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 0)))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) Fin.zero =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (-[1+ 0 ])))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (-[1+ 0 ])))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc Fin.zero) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 0)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 0)))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc Fin.zero)) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (-[1+ 0 ])))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (-[1+ 0 ])))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 1)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 1)))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 0)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 0)))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (-[1+ 1 ])))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (-[1+ 1 ])))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 1)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 1)))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 0)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 0)))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) Fin.zero =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (-[1+ 0 ])))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (-[1+ 0 ])))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc Fin.zero) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 0)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 0)))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc Fin.zero)) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 1)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 1)))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (-[1+ 0 ])))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (-[1+ 0 ])))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 0)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 0)))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 0)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 0)))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 1)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 1)))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 0)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 0)))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) Fin.zero =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (-[1+ 0 ])))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (-[1+ 0 ])))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc Fin.zero) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 0)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 0)))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc Fin.zero)) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 1)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 1)))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (-[1+ 0 ])))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (-[1+ 0 ])))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 0)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 0)))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 0)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 0)))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (-[1+ 0 ])))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (-[1+ 0 ])))
sourceEntry z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) =
  ≈C-trans (addCongruent (≈C-refl (T.embedZ (+ 2)))
    (≈C-trans (mulCongruent (≈C-refl z) (R.zeroRead z 7)) (A.mulZeroR z)))
    (A.addZeroR (T.embedZ (+ 2)))

sourceIntegerRead : ∀ x i → T.intCoeff (Source.sourceFromCyclotomic x) i ≡ T.sumZ 8 (λ j → sourceInt i j * T.intCoeff x j)
sourceIntegerRead (E.v8 a b c d e f g h) Fin.zero =
  let open IS in solve 8 (λ a b c d e f g h → (((((con (-[1+ 0 ])) :* ((((a :+ ((con (-[1+ 0 ])) :* b)) :+ ((con (-[1+ 0 ])) :* e)) :+ ((con (-[1+ 0 ])) :* g)) :+ ((con (-[1+ 0 ])) :* h))) :+ ((con (-[1+ 0 ])) :* ((((((((con (-[1+ 0 ])) :* b) :+ ((con (-[1+ 0 ])) :* c)) :+ ((con (-[1+ 0 ])) :* d)) :+ ((con (-[1+ 1 ])) :* e)) :+ ((con (-[1+ 1 ])) :* f)) :+ ((con (-[1+ 1 ])) :* g)) :+ ((con (-[1+ 1 ])) :* h)))) :+ ((((((((con (-[1+ 0 ])) :* b) :+ ((con (-[1+ 0 ])) :* c)) :+ ((con (-[1+ 0 ])) :* d)) :+ ((con (-[1+ 1 ])) :* e)) :+ ((con (-[1+ 0 ])) :* f)) :+ ((con (-[1+ 1 ])) :* g)) :+ ((con (-[1+ 1 ])) :* h))) :+ ((((((((con (-[1+ 0 ])) :* b) :+ ((con (-[1+ 0 ])) :* c)) :+ ((con (-[1+ 0 ])) :* d)) :+ ((con (-[1+ 0 ])) :* e)) :+ ((con (-[1+ 0 ])) :* f)) :+ ((con (-[1+ 1 ])) :* g)) :+ ((con (-[1+ 0 ])) :* h))) := ((con (-[1+ 0 ]) :* a) :+ ((con (+ 0) :* b) :+ ((con (-[1+ 0 ]) :* c) :+ ((con (-[1+ 0 ]) :* d) :+ ((con (+ 0) :* e) :+ ((con (+ 0) :* f) :+ ((con (-[1+ 0 ]) :* g) :+ ((con (+ 0) :* h) :+ con (+ 0)))))))))) refl a b c d e f g h
sourceIntegerRead (E.v8 a b c d e f g h) (Fin.suc Fin.zero) =
  let open IS in solve 8 (λ a b c d e f g h → ((((((((a :+ ((con (-[1+ 0 ])) :* b)) :+ ((con (-[1+ 0 ])) :* e)) :+ ((con (-[1+ 0 ])) :* g)) :+ ((con (-[1+ 0 ])) :* h)) :+ ((con (-[1+ 1 ])) :* (((((((con (-[1+ 0 ])) :* b) :+ ((con (-[1+ 0 ])) :* d)) :+ ((con (-[1+ 0 ])) :* e)) :+ ((con (-[1+ 0 ])) :* f)) :+ ((con (-[1+ 1 ])) :* g)) :+ ((con (-[1+ 0 ])) :* h)))) :+ ((((((((con (-[1+ 0 ])) :* b) :+ ((con (-[1+ 0 ])) :* c)) :+ ((con (-[1+ 0 ])) :* d)) :+ ((con (-[1+ 1 ])) :* e)) :+ ((con (-[1+ 1 ])) :* f)) :+ ((con (-[1+ 1 ])) :* g)) :+ ((con (-[1+ 1 ])) :* h))) :+ ((con (-[1+ 0 ])) :* ((((((((con (-[1+ 0 ])) :* b) :+ ((con (-[1+ 0 ])) :* c)) :+ ((con (-[1+ 0 ])) :* d)) :+ ((con (-[1+ 1 ])) :* e)) :+ ((con (-[1+ 0 ])) :* f)) :+ ((con (-[1+ 1 ])) :* g)) :+ ((con (-[1+ 1 ])) :* h)))) :+ ((((((((con (-[1+ 0 ])) :* b) :+ ((con (-[1+ 0 ])) :* c)) :+ ((con (-[1+ 0 ])) :* d)) :+ ((con (-[1+ 0 ])) :* e)) :+ ((con (-[1+ 0 ])) :* f)) :+ ((con (-[1+ 1 ])) :* g)) :+ ((con (-[1+ 0 ])) :* h))) := ((con (+ 1) :* a) :+ ((con (+ 0) :* b) :+ ((con (-[1+ 0 ]) :* c) :+ ((con (+ 1) :* d) :+ ((con (+ 0) :* e) :+ ((con (+ 0) :* f) :+ ((con (+ 1) :* g) :+ ((con (+ 0) :* h) :+ con (+ 0)))))))))) refl a b c d e f g h
sourceIntegerRead (E.v8 a b c d e f g h) (Fin.suc (Fin.suc Fin.zero)) =
  let open IS in solve 8 (λ a b c d e f g h → ((((((con (-[1+ 0 ])) :* ((((a :+ ((con (-[1+ 0 ])) :* b)) :+ ((con (-[1+ 0 ])) :* e)) :+ ((con (-[1+ 0 ])) :* g)) :+ ((con (-[1+ 0 ])) :* h))) :+ ((con (+ 2)) :* (((((((con (-[1+ 0 ])) :* b) :+ ((con (-[1+ 0 ])) :* d)) :+ ((con (-[1+ 0 ])) :* e)) :+ ((con (-[1+ 0 ])) :* f)) :+ ((con (-[1+ 1 ])) :* g)) :+ ((con (-[1+ 0 ])) :* h)))) :+ ((con (-[1+ 0 ])) :* ((((((((con (-[1+ 0 ])) :* b) :+ ((con (-[1+ 0 ])) :* c)) :+ ((con (-[1+ 0 ])) :* d)) :+ ((con (-[1+ 1 ])) :* e)) :+ ((con (-[1+ 1 ])) :* f)) :+ ((con (-[1+ 1 ])) :* g)) :+ ((con (-[1+ 1 ])) :* h)))) :+ ((con (-[1+ 0 ])) :* ((((((((con (-[1+ 0 ])) :* b) :+ ((con (-[1+ 0 ])) :* c)) :+ ((con (-[1+ 0 ])) :* d)) :+ ((con (-[1+ 1 ])) :* e)) :+ ((con (-[1+ 0 ])) :* f)) :+ ((con (-[1+ 1 ])) :* g)) :+ ((con (-[1+ 1 ])) :* h)))) :+ ((((((((con (-[1+ 0 ])) :* b) :+ ((con (-[1+ 0 ])) :* c)) :+ ((con (-[1+ 0 ])) :* d)) :+ ((con (-[1+ 0 ])) :* e)) :+ ((con (-[1+ 0 ])) :* f)) :+ ((con (-[1+ 1 ])) :* g)) :+ ((con (-[1+ 0 ])) :* h))) := ((con (-[1+ 0 ]) :* a) :+ ((con (+ 0) :* b) :+ ((con (+ 1) :* c) :+ ((con (-[1+ 0 ]) :* d) :+ ((con (+ 2) :* e) :+ ((con (+ 0) :* f) :+ ((con (-[1+ 0 ]) :* g) :+ ((con (+ 2) :* h) :+ con (+ 0)))))))))) refl a b c d e f g h
sourceIntegerRead (E.v8 a b c d e f g h) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) =
  let open IS in solve 8 (λ a b c d e f g h → ((((((con (-[1+ 0 ])) :* ((((a :+ ((con (-[1+ 0 ])) :* b)) :+ ((con (-[1+ 0 ])) :* e)) :+ ((con (-[1+ 0 ])) :* g)) :+ ((con (-[1+ 0 ])) :* h))) :+ ((((((((con (-[1+ 0 ])) :* b) :+ ((con (-[1+ 0 ])) :* c)) :+ ((con (-[1+ 0 ])) :* d)) :+ ((con (-[1+ 1 ])) :* e)) :+ ((con (-[1+ 1 ])) :* f)) :+ ((con (-[1+ 1 ])) :* g)) :+ ((con (-[1+ 1 ])) :* h))) :+ ((con (-[1+ 0 ])) :* ((((((((con (-[1+ 0 ])) :* b) :+ ((con (-[1+ 0 ])) :* c)) :+ ((con (-[1+ 0 ])) :* d)) :+ ((con (-[1+ 1 ])) :* e)) :+ ((con (-[1+ 0 ])) :* f)) :+ ((con (-[1+ 1 ])) :* g)) :+ ((con (-[1+ 1 ])) :* h)))) :+ ((((((((con (-[1+ 0 ])) :* b) :+ ((con (-[1+ 0 ])) :* c)) :+ ((con (-[1+ 0 ])) :* d)) :+ ((con (-[1+ 0 ])) :* e)) :+ ((con (-[1+ 0 ])) :* f)) :+ ((con (-[1+ 1 ])) :* g)) :+ ((con (-[1+ 0 ])) :* h))) :+ ((con (-[1+ 1 ])) :* ((((con (-[1+ 0 ])) :* b) :+ ((con (-[1+ 0 ])) :* e)) :+ ((con (-[1+ 0 ])) :* g)))) := ((con (-[1+ 0 ]) :* a) :+ ((con (+ 2) :* b) :+ ((con (-[1+ 0 ]) :* c) :+ ((con (-[1+ 0 ]) :* d) :+ ((con (+ 2) :* e) :+ ((con (-[1+ 1 ]) :* f) :+ ((con (+ 1) :* g) :+ ((con (+ 0) :* h) :+ con (+ 0)))))))))) refl a b c d e f g h
sourceIntegerRead (E.v8 a b c d e f g h) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) =
  let open IS in solve 8 (λ a b c d e f g h → ((((((((a :+ ((con (-[1+ 0 ])) :* b)) :+ ((con (-[1+ 0 ])) :* e)) :+ ((con (-[1+ 0 ])) :* g)) :+ ((con (-[1+ 0 ])) :* h)) :+ ((con (-[1+ 0 ])) :* ((((((((con (-[1+ 0 ])) :* b) :+ ((con (-[1+ 0 ])) :* c)) :+ ((con (-[1+ 0 ])) :* d)) :+ ((con (-[1+ 1 ])) :* e)) :+ ((con (-[1+ 1 ])) :* f)) :+ ((con (-[1+ 1 ])) :* g)) :+ ((con (-[1+ 1 ])) :* h)))) :+ ((con (-[1+ 0 ])) :* ((((((((con (-[1+ 0 ])) :* b) :+ ((con (-[1+ 0 ])) :* c)) :+ ((con (-[1+ 0 ])) :* d)) :+ ((con (-[1+ 1 ])) :* e)) :+ ((con (-[1+ 0 ])) :* f)) :+ ((con (-[1+ 1 ])) :* g)) :+ ((con (-[1+ 1 ])) :* h)))) :+ ((((((((con (-[1+ 0 ])) :* b) :+ ((con (-[1+ 0 ])) :* c)) :+ ((con (-[1+ 0 ])) :* d)) :+ ((con (-[1+ 0 ])) :* e)) :+ ((con (-[1+ 0 ])) :* f)) :+ ((con (-[1+ 1 ])) :* g)) :+ ((con (-[1+ 0 ])) :* h))) :+ ((con (+ 2)) :* (((((((con (-[1+ 0 ])) :* b) :+ ((con (-[1+ 0 ])) :* d)) :+ ((con (-[1+ 0 ])) :* e)) :+ ((con (-[1+ 0 ])) :* f)) :+ ((con (-[1+ 0 ])) :* g)) :+ ((con (-[1+ 0 ])) :* h)))) := ((con (+ 1) :* a) :+ ((con (-[1+ 1 ]) :* b) :+ ((con (+ 1) :* c) :+ ((con (-[1+ 0 ]) :* d) :+ ((con (+ 0) :* e) :+ ((con (+ 0) :* f) :+ ((con (-[1+ 0 ]) :* g) :+ ((con (+ 0) :* h) :+ con (+ 0)))))))))) refl a b c d e f g h
sourceIntegerRead (E.v8 a b c d e f g h) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) =
  let open IS in solve 8 (λ a b c d e f g h → ((((((con (-[1+ 0 ])) :* ((((a :+ ((con (-[1+ 0 ])) :* b)) :+ ((con (-[1+ 0 ])) :* e)) :+ ((con (-[1+ 0 ])) :* g)) :+ ((con (-[1+ 0 ])) :* h))) :+ ((((((((con (-[1+ 0 ])) :* b) :+ ((con (-[1+ 0 ])) :* c)) :+ ((con (-[1+ 0 ])) :* d)) :+ ((con (-[1+ 1 ])) :* e)) :+ ((con (-[1+ 1 ])) :* f)) :+ ((con (-[1+ 1 ])) :* g)) :+ ((con (-[1+ 1 ])) :* h))) :+ ((con (-[1+ 0 ])) :* ((((((((con (-[1+ 0 ])) :* b) :+ ((con (-[1+ 0 ])) :* c)) :+ ((con (-[1+ 0 ])) :* d)) :+ ((con (-[1+ 1 ])) :* e)) :+ ((con (-[1+ 0 ])) :* f)) :+ ((con (-[1+ 1 ])) :* g)) :+ ((con (-[1+ 1 ])) :* h)))) :+ ((con (-[1+ 0 ])) :* ((((((((con (-[1+ 0 ])) :* b) :+ ((con (-[1+ 0 ])) :* c)) :+ ((con (-[1+ 0 ])) :* d)) :+ ((con (-[1+ 0 ])) :* e)) :+ ((con (-[1+ 0 ])) :* f)) :+ ((con (-[1+ 1 ])) :* g)) :+ ((con (-[1+ 0 ])) :* h)))) :+ ((con (+ 2)) :* (((((((con (-[1+ 0 ])) :* b) :+ ((con (-[1+ 0 ])) :* c)) :+ ((con (-[1+ 0 ])) :* e)) :+ ((con (-[1+ 0 ])) :* f)) :+ ((con (-[1+ 0 ])) :* g)) :+ ((con (-[1+ 0 ])) :* h)))) := ((con (-[1+ 0 ]) :* a) :+ ((con (+ 0) :* b) :+ ((con (-[1+ 0 ]) :* c) :+ ((con (+ 1) :* d) :+ ((con (+ 0) :* e) :+ ((con (-[1+ 1 ]) :* f) :+ ((con (+ 1) :* g) :+ ((con (+ 0) :* h) :+ con (+ 0)))))))))) refl a b c d e f g h
sourceIntegerRead (E.v8 a b c d e f g h) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) =
  let open IS in solve 8 (λ a b c d e f g h → ((((((con (-[1+ 0 ])) :* ((((a :+ ((con (-[1+ 0 ])) :* b)) :+ ((con (-[1+ 0 ])) :* e)) :+ ((con (-[1+ 0 ])) :* g)) :+ ((con (-[1+ 0 ])) :* h))) :+ ((con (-[1+ 0 ])) :* ((((((((con (-[1+ 0 ])) :* b) :+ ((con (-[1+ 0 ])) :* c)) :+ ((con (-[1+ 0 ])) :* d)) :+ ((con (-[1+ 1 ])) :* e)) :+ ((con (-[1+ 1 ])) :* f)) :+ ((con (-[1+ 1 ])) :* g)) :+ ((con (-[1+ 1 ])) :* h)))) :+ ((((((((con (-[1+ 0 ])) :* b) :+ ((con (-[1+ 0 ])) :* c)) :+ ((con (-[1+ 0 ])) :* d)) :+ ((con (-[1+ 1 ])) :* e)) :+ ((con (-[1+ 0 ])) :* f)) :+ ((con (-[1+ 1 ])) :* g)) :+ ((con (-[1+ 1 ])) :* h))) :+ ((con (-[1+ 0 ])) :* ((((((((con (-[1+ 0 ])) :* b) :+ ((con (-[1+ 0 ])) :* c)) :+ ((con (-[1+ 0 ])) :* d)) :+ ((con (-[1+ 0 ])) :* e)) :+ ((con (-[1+ 0 ])) :* f)) :+ ((con (-[1+ 1 ])) :* g)) :+ ((con (-[1+ 0 ])) :* h)))) :+ ((con (+ 2)) :* (((((((con (-[1+ 0 ])) :* b) :+ ((con (-[1+ 0 ])) :* d)) :+ ((con (-[1+ 0 ])) :* e)) :+ ((con (-[1+ 0 ])) :* f)) :+ ((con (-[1+ 0 ])) :* g)) :+ ((con (-[1+ 0 ])) :* h)))) := ((con (-[1+ 0 ]) :* a) :+ ((con (+ 0) :* b) :+ ((con (+ 1) :* c) :+ ((con (-[1+ 0 ]) :* d) :+ ((con (+ 0) :* e) :+ ((con (+ 0) :* f) :+ ((con (+ 1) :* g) :+ ((con (+ 0) :* h) :+ con (+ 0)))))))))) refl a b c d e f g h
sourceIntegerRead (E.v8 a b c d e f g h) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) =
  let open IS in solve 8 (λ a b c d e f g h → (((((((con (-[1+ 0 ])) :* ((((a :+ ((con (-[1+ 0 ])) :* b)) :+ ((con (-[1+ 0 ])) :* e)) :+ ((con (-[1+ 0 ])) :* g)) :+ ((con (-[1+ 0 ])) :* h))) :+ ((((((((con (-[1+ 0 ])) :* b) :+ ((con (-[1+ 0 ])) :* c)) :+ ((con (-[1+ 0 ])) :* d)) :+ ((con (-[1+ 1 ])) :* e)) :+ ((con (-[1+ 1 ])) :* f)) :+ ((con (-[1+ 1 ])) :* g)) :+ ((con (-[1+ 1 ])) :* h))) :+ ((con (-[1+ 0 ])) :* ((((((((con (-[1+ 0 ])) :* b) :+ ((con (-[1+ 0 ])) :* c)) :+ ((con (-[1+ 0 ])) :* d)) :+ ((con (-[1+ 1 ])) :* e)) :+ ((con (-[1+ 0 ])) :* f)) :+ ((con (-[1+ 1 ])) :* g)) :+ ((con (-[1+ 1 ])) :* h)))) :+ ((((((((con (-[1+ 0 ])) :* b) :+ ((con (-[1+ 0 ])) :* c)) :+ ((con (-[1+ 0 ])) :* d)) :+ ((con (-[1+ 0 ])) :* e)) :+ ((con (-[1+ 0 ])) :* f)) :+ ((con (-[1+ 1 ])) :* g)) :+ ((con (-[1+ 0 ])) :* h))) :+ ((con (-[1+ 1 ])) :* (((((((con (-[1+ 0 ])) :* b) :+ ((con (-[1+ 0 ])) :* c)) :+ ((con (-[1+ 0 ])) :* e)) :+ ((con (-[1+ 0 ])) :* f)) :+ ((con (-[1+ 0 ])) :* g)) :+ ((con (-[1+ 0 ])) :* h)))) :+ ((con (+ 2)) :* ((((con (-[1+ 0 ])) :* b) :+ ((con (-[1+ 0 ])) :* e)) :+ ((con (-[1+ 0 ])) :* g)))) := ((con (-[1+ 0 ]) :* a) :+ ((con (+ 0) :* b) :+ ((con (+ 1) :* c) :+ ((con (-[1+ 0 ]) :* d) :+ ((con (+ 0) :* e) :+ ((con (+ 0) :* f) :+ ((con (-[1+ 0 ]) :* g) :+ ((con (+ 2) :* h) :+ con (+ 0)))))))))) refl a b c d e f g h

literalSourceRead : ∀ z x i →
  M.act (M.evaluate z S.sourceChart) (R.coeffVector x) i ≈C R.coeffVector (Source.sourceFromCyclotomic x) i
literalSourceRead z x i =
  ≈C-trans (M.sumCong 8 (λ j →
    ≈C-trans (mulCongruent (sourceEntry z i j) (T.coeffRead x j))
      (≈C-sym (T.embedMul (sourceInt i j) (T.intCoeff x j)))))
    (≈C-trans (≈C-sym (T.sumEmbed 8 (λ j → sourceInt i j * T.intCoeff x j)))
      (≈C-trans (Emb.embedOriginalComplexCongruent (cong (λ k → P.real (Read.qZ k))
        (sym (sourceIntegerRead x i))))
        (≈C-sym (T.coeffRead (Source.sourceFromCyclotomic x) i))))

module Original (inputs : Round11.BishopCutset) where
  module N = Native inputs
  open N using (zeta)

  actualSourceProjection : ∀ b x i →
    M.act (M.evaluate zeta S.sourceChart) (M.inverseMap zeta (keep b (N.NRead.originalRead x))) i
    ≈C sourceDirect zeta b (R.coeffVector (Source.sourceFromCyclotomic (Chart.fromLattice x))) i
  actualSourceProjection b x i =
    ≈C-trans (actCong (M.evaluate zeta S.sourceChart)
      (λ j → mulCongruent (≈C-refl M.inv15)
        (actCong (M.evaluate zeta D.inverse15)
          (keepCong b (λ k → ≈C-sym (N.NRead.actualRead (Chart.fromLattice x) k))) j)) i)
      (≈C-trans (N.spectralSourceWeld b (R.coeffVector (Chart.fromLattice x)) i)
        (mulCongruent (≈C-refl inv10)
          (actCong (M.evaluate zeta (sourceN b)) (literalSourceRead zeta (Chart.fromLattice x)) i)))
