module DASHI.Cognition.Teleodynamics.T5E8NativeBishopTraceExact where

-- Johl Brown / DASHI: original trace metric on the actual eight native
-- modes. Classical trace lattice and cyclotomic geometry retain credit.
-- Conjugate modes are the original opposite exponent involution.
-- Source-written; kernel acceptance pending.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Integer using (ℤ; +_; -[1+_]; _+_; _*_)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; con; _:+_; _:*_; _:=_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym)
import Data.Fin.Base as Fin
import DASHI.Analysis.BishopSetoidComplexExact as C
import DASHI.Analysis.BishopMachinFiniteCompositionPolynomialExact as P
import DASHI.Analysis.BishopMachinRationalCayleyToOriginalComplexExact as Emb
import DASHI.Analysis.BishopRationalPolynomialEvaluationExact as A
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopMetricDataExact as D
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopMatrixExact as M
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopReadbackExact as R
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopCoxeterReadExact as Read
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopCyclotomicModesExact as Modes
import DASHI.Cognition.Teleodynamics.T5E8CoxeterCyclotomicChartExact as Chart
import DASHI.Cognition.Teleodynamics.T5E8DirectionalLatticeExact as E
import DASHI.Physics.YangMills.YangMillsSubmissionBishopCutsetExact as Round11
open C using (BishopComplex; zeroC; _+C_; _*C_; _≈C_; ≈C-refl; ≈C-sym; ≈C-trans; mulCongruent; addCongruent)

dot : M.Vector → M.Vector → BishopComplex
dot x y = M.sumN 8 (λ i → x i *C y i)

transpose : M.Matrix → M.Matrix
transpose a i j = a j i

dotTranspose : ∀ a x y → dot x (M.act a y) ≈C dot (M.act (transpose a) x) y
dotTranspose a x y =
  ≈C-trans (M.sumCong 8 (λ i → M.sumMulL 8 (x i) (λ j → a i j *C y j)))
    (≈C-trans (M.sumCong 8 (λ i → M.sumCong 8 (λ j →
      ≈C-trans (≈C-sym (A.mulAssoc (x i) (a i j) (y j)))
        (mulCongruent (A.mulComm (x i) (a i j)) (≈C-refl (y j))))))
      (≈C-trans (M.sumSwap 8 8 (λ i j → (a i j *C x i) *C y j))
        (M.sumCong 8 (λ j → ≈C-sym (M.sumMulR 8 (y j) (λ i → a i j *C x i))))))

weightB : BishopComplex → D.I → BishopComplex
weightB z k = A.eval (D.weight k) z

weightedAdjoint : BishopComplex → M.Matrix
weightedAdjoint z i k = weightB z k *C M.evaluate z D.forward k i

weightedModes : BishopComplex → M.Vector → M.Vector → BishopComplex
weightedModes z x y = M.sumN 8 (λ k → (weightB z k *C M.act (M.evaluate z D.forward) x k) *C
  M.act (M.evaluate z D.conjugateForward) y k)

weightedExpansion : ∀ z x y →
  dot (M.act (transpose (weightedAdjoint z)) x) (M.act (M.evaluate z D.conjugateForward) y) ≈C weightedModes z x y
weightedExpansion z x y =
  M.sumCong 8 (λ k → mulCongruent
    (≈C-trans (M.sumCong 8 (λ i → A.mulAssoc (weightB z k) (M.evaluate z D.forward k i) (x i)))
      (≈C-sym (M.sumMulL 8 (weightB z k) (λ i → M.evaluate z D.forward k i *C x i))))
    (≈C-refl _))

weightedForm : ∀ z → A.eval Modes.phi30 z ≈C zeroC → ∀ x y →
  weightedModes z x y ≈C dot x (M.act (M.evaluate z D.metricTarget) y)
weightedForm z root x y =
  ≈C-trans (≈C-sym (weightedExpansion z x y))
    (≈C-trans (≈C-sym (dotTranspose (weightedAdjoint z) x (M.act (M.evaluate z D.conjugateForward) y)))
      (M.sumCong 8 (λ i → mulCongruent (≈C-refl (x i))
        (≈C-trans (M.compose (weightedAdjoint z) (M.evaluate z D.conjugateForward) y i)
          (M.sumCong 8 (λ j → mulCongruent (M.metricEntry z root i j) (≈C-refl (y j))))))))

opposite : D.I → D.I
opposite Fin.zero = (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))
opposite (Fin.suc Fin.zero) = (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))
opposite (Fin.suc (Fin.suc Fin.zero)) = (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))
opposite (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))
opposite (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = (Fin.suc (Fin.suc (Fin.suc Fin.zero)))
opposite (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = (Fin.suc (Fin.suc Fin.zero))
opposite (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = (Fin.suc Fin.zero)
opposite (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = Fin.zero

conjugateMatrix : ∀ i j → D.conjugateForward i j ≡ D.forward (opposite i) j
conjugateMatrix Fin.zero Fin.zero = refl
conjugateMatrix Fin.zero (Fin.suc Fin.zero) = refl
conjugateMatrix Fin.zero (Fin.suc (Fin.suc Fin.zero)) = refl
conjugateMatrix Fin.zero (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl
conjugateMatrix Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = refl
conjugateMatrix Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = refl
conjugateMatrix Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = refl
conjugateMatrix Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = refl
conjugateMatrix (Fin.suc Fin.zero) Fin.zero = refl
conjugateMatrix (Fin.suc Fin.zero) (Fin.suc Fin.zero) = refl
conjugateMatrix (Fin.suc Fin.zero) (Fin.suc (Fin.suc Fin.zero)) = refl
conjugateMatrix (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl
conjugateMatrix (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = refl
conjugateMatrix (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = refl
conjugateMatrix (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = refl
conjugateMatrix (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = refl
conjugateMatrix (Fin.suc (Fin.suc Fin.zero)) Fin.zero = refl
conjugateMatrix (Fin.suc (Fin.suc Fin.zero)) (Fin.suc Fin.zero) = refl
conjugateMatrix (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc Fin.zero)) = refl
conjugateMatrix (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl
conjugateMatrix (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = refl
conjugateMatrix (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = refl
conjugateMatrix (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = refl
conjugateMatrix (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc Fin.zero))) Fin.zero = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc Fin.zero) = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc Fin.zero)) = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) Fin.zero = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc Fin.zero) = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc Fin.zero)) = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) Fin.zero = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc Fin.zero) = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc Fin.zero)) = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) Fin.zero = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc Fin.zero) = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc Fin.zero)) = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) Fin.zero = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc Fin.zero) = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc Fin.zero)) = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = refl
conjugateMatrix (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = refl

oppositeRead : ∀ z x i → M.act (M.evaluate z D.conjugateForward) x i ≈C M.forwardMap z x (opposite i)
oppositeRead z x i = M.sumCong 8 (λ j → mulCongruent (Modes.evalCong z (conjugateMatrix i j)) (≈C-refl (x j)))

embedZ : ℤ → BishopComplex
embedZ x = Emb.embedOriginalComplex (P.real (Read.qZ x))

embedAdd : ∀ a b → embedZ (a + b) ≈C embedZ a +C embedZ b
embedAdd a b =
  ≈C-trans (Emb.embedOriginalComplexCongruent (cong P.real (Read.qZAdd a b)))
    (Emb.embedOriginalComplexAdd (P.real (Read.qZ a)) (P.real (Read.qZ b)))

embedMul : ∀ a b → embedZ (a * b) ≈C embedZ a *C embedZ b
embedMul a b =
  ≈C-trans (Emb.embedOriginalComplexCongruent (cong P.real (Read.qZMul a b)))
    (Emb.embedOriginalComplexMultiply (P.real (Read.qZ a)) (P.real (Read.qZ b)))

sumZ : ∀ n → (Fin.Fin n → ℤ) → ℤ
sumZ zero f = + 0
sumZ (suc n) f = f Fin.zero + sumZ n (λ i → f (Fin.suc i))

sumEmbed : ∀ n f → embedZ (sumZ n f) ≈C M.sumN n (λ i → embedZ (f i))
sumEmbed zero f = ≈C-refl zeroC
sumEmbed (suc n) f =
  ≈C-trans (embedAdd (f Fin.zero) (sumZ n (λ i → f (Fin.suc i))))
    (addCongruent (≈C-refl _) (sumEmbed n (λ i → f (Fin.suc i))))

intCoeff : Chart.Lattice → D.I → ℤ
intCoeff (E.v8 a b c d e f g h) Fin.zero = a
intCoeff (E.v8 a b c d e f g h) (Fin.suc Fin.zero) = b
intCoeff (E.v8 a b c d e f g h) (Fin.suc (Fin.suc Fin.zero)) = c
intCoeff (E.v8 a b c d e f g h) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = d
intCoeff (E.v8 a b c d e f g h) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = e
intCoeff (E.v8 a b c d e f g h) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = f
intCoeff (E.v8 a b c d e f g h) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = g
intCoeff (E.v8 a b c d e f g h) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = h

coeffRead : ∀ x i → R.coeffVector x i ≈C embedZ (intCoeff x i)
coeffRead (E.v8 a b c d e f g h) Fin.zero = ≈C-refl (embedZ a)
coeffRead (E.v8 a b c d e f g h) (Fin.suc Fin.zero) = ≈C-refl (embedZ b)
coeffRead (E.v8 a b c d e f g h) (Fin.suc (Fin.suc Fin.zero)) = ≈C-refl (embedZ c)
coeffRead (E.v8 a b c d e f g h) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = ≈C-refl (embedZ d)
coeffRead (E.v8 a b c d e f g h) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = ≈C-refl (embedZ e)
coeffRead (E.v8 a b c d e f g h) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = ≈C-refl (embedZ f)
coeffRead (E.v8 a b c d e f g h) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = ≈C-refl (embedZ g)
coeffRead (E.v8 a b c d e f g h) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = ≈C-refl (embedZ h)

gram15 : D.I → D.I → ℤ
gram15 Fin.zero Fin.zero = (+ 30)
gram15 Fin.zero (Fin.suc Fin.zero) = (-[1+ 14 ])
gram15 Fin.zero (Fin.suc (Fin.suc Fin.zero)) = (+ 0)
gram15 Fin.zero (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = (+ 15)
gram15 Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = (-[1+ 14 ])
gram15 Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = (+ 15)
gram15 Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = (+ 0)
gram15 Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = (-[1+ 14 ])
gram15 (Fin.suc Fin.zero) Fin.zero = (-[1+ 14 ])
gram15 (Fin.suc Fin.zero) (Fin.suc Fin.zero) = (+ 30)
gram15 (Fin.suc Fin.zero) (Fin.suc (Fin.suc Fin.zero)) = (-[1+ 14 ])
gram15 (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = (+ 0)
gram15 (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = (+ 15)
gram15 (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = (-[1+ 14 ])
gram15 (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = (+ 15)
gram15 (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = (+ 0)
gram15 (Fin.suc (Fin.suc Fin.zero)) Fin.zero = (+ 0)
gram15 (Fin.suc (Fin.suc Fin.zero)) (Fin.suc Fin.zero) = (-[1+ 14 ])
gram15 (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc Fin.zero)) = (+ 30)
gram15 (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = (-[1+ 14 ])
gram15 (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = (+ 0)
gram15 (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = (+ 15)
gram15 (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = (-[1+ 14 ])
gram15 (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = (+ 15)
gram15 (Fin.suc (Fin.suc (Fin.suc Fin.zero))) Fin.zero = (+ 15)
gram15 (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc Fin.zero) = (+ 0)
gram15 (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc Fin.zero)) = (-[1+ 14 ])
gram15 (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = (+ 30)
gram15 (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = (-[1+ 14 ])
gram15 (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = (+ 0)
gram15 (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = (+ 15)
gram15 (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = (-[1+ 14 ])
gram15 (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) Fin.zero = (-[1+ 14 ])
gram15 (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc Fin.zero) = (+ 15)
gram15 (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc Fin.zero)) = (+ 0)
gram15 (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = (-[1+ 14 ])
gram15 (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = (+ 30)
gram15 (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = (-[1+ 14 ])
gram15 (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = (+ 0)
gram15 (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = (+ 15)
gram15 (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) Fin.zero = (+ 15)
gram15 (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc Fin.zero) = (-[1+ 14 ])
gram15 (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc Fin.zero)) = (+ 15)
gram15 (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = (+ 0)
gram15 (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = (-[1+ 14 ])
gram15 (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = (+ 30)
gram15 (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = (-[1+ 14 ])
gram15 (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = (+ 0)
gram15 (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) Fin.zero = (+ 0)
gram15 (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc Fin.zero) = (+ 15)
gram15 (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc Fin.zero)) = (-[1+ 14 ])
gram15 (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = (+ 15)
gram15 (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = (+ 0)
gram15 (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = (-[1+ 14 ])
gram15 (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = (+ 30)
gram15 (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = (-[1+ 14 ])
gram15 (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) Fin.zero = (-[1+ 14 ])
gram15 (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc Fin.zero) = (+ 0)
gram15 (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc Fin.zero)) = (+ 15)
gram15 (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = (-[1+ 14 ])
gram15 (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = (+ 15)
gram15 (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = (+ 0)
gram15 (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = (-[1+ 14 ])
gram15 (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = (+ 30)

metricTargetRead : ∀ z i j → M.evaluate z D.metricTarget i j ≈C embedZ (gram15 i j)
metricTargetRead z Fin.zero Fin.zero = A.evalConstant (P.real (Read.qZ (+ 30))) z
metricTargetRead z Fin.zero (Fin.suc Fin.zero) = A.evalConstant (P.real (Read.qZ (-[1+ 14 ]))) z
metricTargetRead z Fin.zero (Fin.suc (Fin.suc Fin.zero)) = A.evalConstant (P.real (Read.qZ (+ 0))) z
metricTargetRead z Fin.zero (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = A.evalConstant (P.real (Read.qZ (+ 15))) z
metricTargetRead z Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = A.evalConstant (P.real (Read.qZ (-[1+ 14 ]))) z
metricTargetRead z Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = A.evalConstant (P.real (Read.qZ (+ 15))) z
metricTargetRead z Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = A.evalConstant (P.real (Read.qZ (+ 0))) z
metricTargetRead z Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = A.evalConstant (P.real (Read.qZ (-[1+ 14 ]))) z
metricTargetRead z (Fin.suc Fin.zero) Fin.zero = A.evalConstant (P.real (Read.qZ (-[1+ 14 ]))) z
metricTargetRead z (Fin.suc Fin.zero) (Fin.suc Fin.zero) = A.evalConstant (P.real (Read.qZ (+ 30))) z
metricTargetRead z (Fin.suc Fin.zero) (Fin.suc (Fin.suc Fin.zero)) = A.evalConstant (P.real (Read.qZ (-[1+ 14 ]))) z
metricTargetRead z (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = A.evalConstant (P.real (Read.qZ (+ 0))) z
metricTargetRead z (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = A.evalConstant (P.real (Read.qZ (+ 15))) z
metricTargetRead z (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = A.evalConstant (P.real (Read.qZ (-[1+ 14 ]))) z
metricTargetRead z (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = A.evalConstant (P.real (Read.qZ (+ 15))) z
metricTargetRead z (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = A.evalConstant (P.real (Read.qZ (+ 0))) z
metricTargetRead z (Fin.suc (Fin.suc Fin.zero)) Fin.zero = A.evalConstant (P.real (Read.qZ (+ 0))) z
metricTargetRead z (Fin.suc (Fin.suc Fin.zero)) (Fin.suc Fin.zero) = A.evalConstant (P.real (Read.qZ (-[1+ 14 ]))) z
metricTargetRead z (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc Fin.zero)) = A.evalConstant (P.real (Read.qZ (+ 30))) z
metricTargetRead z (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = A.evalConstant (P.real (Read.qZ (-[1+ 14 ]))) z
metricTargetRead z (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = A.evalConstant (P.real (Read.qZ (+ 0))) z
metricTargetRead z (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = A.evalConstant (P.real (Read.qZ (+ 15))) z
metricTargetRead z (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = A.evalConstant (P.real (Read.qZ (-[1+ 14 ]))) z
metricTargetRead z (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = A.evalConstant (P.real (Read.qZ (+ 15))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc Fin.zero))) Fin.zero = A.evalConstant (P.real (Read.qZ (+ 15))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc Fin.zero) = A.evalConstant (P.real (Read.qZ (+ 0))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc Fin.zero)) = A.evalConstant (P.real (Read.qZ (-[1+ 14 ]))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = A.evalConstant (P.real (Read.qZ (+ 30))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = A.evalConstant (P.real (Read.qZ (-[1+ 14 ]))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = A.evalConstant (P.real (Read.qZ (+ 0))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = A.evalConstant (P.real (Read.qZ (+ 15))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = A.evalConstant (P.real (Read.qZ (-[1+ 14 ]))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) Fin.zero = A.evalConstant (P.real (Read.qZ (-[1+ 14 ]))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc Fin.zero) = A.evalConstant (P.real (Read.qZ (+ 15))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc Fin.zero)) = A.evalConstant (P.real (Read.qZ (+ 0))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = A.evalConstant (P.real (Read.qZ (-[1+ 14 ]))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = A.evalConstant (P.real (Read.qZ (+ 30))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = A.evalConstant (P.real (Read.qZ (-[1+ 14 ]))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = A.evalConstant (P.real (Read.qZ (+ 0))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = A.evalConstant (P.real (Read.qZ (+ 15))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) Fin.zero = A.evalConstant (P.real (Read.qZ (+ 15))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc Fin.zero) = A.evalConstant (P.real (Read.qZ (-[1+ 14 ]))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc Fin.zero)) = A.evalConstant (P.real (Read.qZ (+ 15))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = A.evalConstant (P.real (Read.qZ (+ 0))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = A.evalConstant (P.real (Read.qZ (-[1+ 14 ]))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = A.evalConstant (P.real (Read.qZ (+ 30))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = A.evalConstant (P.real (Read.qZ (-[1+ 14 ]))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = A.evalConstant (P.real (Read.qZ (+ 0))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) Fin.zero = A.evalConstant (P.real (Read.qZ (+ 0))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc Fin.zero) = A.evalConstant (P.real (Read.qZ (+ 15))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc Fin.zero)) = A.evalConstant (P.real (Read.qZ (-[1+ 14 ]))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = A.evalConstant (P.real (Read.qZ (+ 15))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = A.evalConstant (P.real (Read.qZ (+ 0))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = A.evalConstant (P.real (Read.qZ (-[1+ 14 ]))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = A.evalConstant (P.real (Read.qZ (+ 30))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = A.evalConstant (P.real (Read.qZ (-[1+ 14 ]))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) Fin.zero = A.evalConstant (P.real (Read.qZ (-[1+ 14 ]))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc Fin.zero) = A.evalConstant (P.real (Read.qZ (+ 0))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc Fin.zero)) = A.evalConstant (P.real (Read.qZ (+ 15))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = A.evalConstant (P.real (Read.qZ (-[1+ 14 ]))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = A.evalConstant (P.real (Read.qZ (+ 15))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = A.evalConstant (P.real (Read.qZ (+ 0))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = A.evalConstant (P.real (Read.qZ (-[1+ 14 ]))) z
metricTargetRead z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = A.evalConstant (P.real (Read.qZ (+ 30))) z

intForm : Chart.Lattice → Chart.Lattice → ℤ
intForm x y = sumZ 8 (λ i → intCoeff x i * sumZ 8 (λ j → gram15 i j * intCoeff y j))

intFormRead : ∀ z x y → embedZ (intForm x y) ≈C dot (R.coeffVector x) (M.act (M.evaluate z D.metricTarget) (R.coeffVector y))
intFormRead z x y =
  ≈C-trans (sumEmbed 8 (λ i → intCoeff x i * sumZ 8 (λ j → gram15 i j * intCoeff y j)))
    (M.sumCong 8 (λ i →
      ≈C-trans (embedMul (intCoeff x i) (sumZ 8 (λ j → gram15 i j * intCoeff y j)))
        (mulCongruent (≈C-sym (coeffRead x i))
          (≈C-trans (sumEmbed 8 (λ j → gram15 i j * intCoeff y j))
            (M.sumCong 8 (λ j → ≈C-trans (embedMul (gram15 i j) (intCoeff y j))
              (mulCongruent (≈C-sym (metricTargetRead z i j)) (≈C-sym (coeffRead y j)))))))))

traceExact : ∀ x y → intForm x y ≡ Chart.trace15 x y
traceExact (E.v8 a b c d e f g h) (E.v8 i j k l m n o p) =
  solve 16 (λ a b c d e f g h i j k l m n o p →
    ((a :* ((con (+ 30) :* i) :+ ((con (-[1+ 14 ]) :* j) :+ ((con (+ 0) :* k) :+ ((con (+ 15) :* l) :+ ((con (-[1+ 14 ]) :* m) :+ ((con (+ 15) :* n) :+ ((con (+ 0) :* o) :+ ((con (-[1+ 14 ]) :* p) :+ con (+ 0)))))))))) :+ ((b :* ((con (-[1+ 14 ]) :* i) :+ ((con (+ 30) :* j) :+ ((con (-[1+ 14 ]) :* k) :+ ((con (+ 0) :* l) :+ ((con (+ 15) :* m) :+ ((con (-[1+ 14 ]) :* n) :+ ((con (+ 15) :* o) :+ ((con (+ 0) :* p) :+ con (+ 0)))))))))) :+ ((c :* ((con (+ 0) :* i) :+ ((con (-[1+ 14 ]) :* j) :+ ((con (+ 30) :* k) :+ ((con (-[1+ 14 ]) :* l) :+ ((con (+ 0) :* m) :+ ((con (+ 15) :* n) :+ ((con (-[1+ 14 ]) :* o) :+ ((con (+ 15) :* p) :+ con (+ 0)))))))))) :+ ((d :* ((con (+ 15) :* i) :+ ((con (+ 0) :* j) :+ ((con (-[1+ 14 ]) :* k) :+ ((con (+ 30) :* l) :+ ((con (-[1+ 14 ]) :* m) :+ ((con (+ 0) :* n) :+ ((con (+ 15) :* o) :+ ((con (-[1+ 14 ]) :* p) :+ con (+ 0)))))))))) :+ ((e :* ((con (-[1+ 14 ]) :* i) :+ ((con (+ 15) :* j) :+ ((con (+ 0) :* k) :+ ((con (-[1+ 14 ]) :* l) :+ ((con (+ 30) :* m) :+ ((con (-[1+ 14 ]) :* n) :+ ((con (+ 0) :* o) :+ ((con (+ 15) :* p) :+ con (+ 0)))))))))) :+ ((f :* ((con (+ 15) :* i) :+ ((con (-[1+ 14 ]) :* j) :+ ((con (+ 15) :* k) :+ ((con (+ 0) :* l) :+ ((con (-[1+ 14 ]) :* m) :+ ((con (+ 30) :* n) :+ ((con (-[1+ 14 ]) :* o) :+ ((con (+ 0) :* p) :+ con (+ 0)))))))))) :+ ((g :* ((con (+ 0) :* i) :+ ((con (+ 15) :* j) :+ ((con (-[1+ 14 ]) :* k) :+ ((con (+ 15) :* l) :+ ((con (+ 0) :* m) :+ ((con (-[1+ 14 ]) :* n) :+ ((con (+ 30) :* o) :+ ((con (-[1+ 14 ]) :* p) :+ con (+ 0)))))))))) :+ ((h :* ((con (-[1+ 14 ]) :* i) :+ ((con (+ 0) :* j) :+ ((con (+ 15) :* k) :+ ((con (-[1+ 14 ]) :* l) :+ ((con (+ 15) :* m) :+ ((con (+ 0) :* n) :+ ((con (-[1+ 14 ]) :* o) :+ ((con (+ 30) :* p) :+ con (+ 0)))))))))) :+ con (+ 0))))))))) := ((((((((a :* (((((((con (+ 30)) :* i) :+ ((con (-[1+ 14 ])) :* j)) :+ ((con (+ 15)) :* l)) :+ ((con (-[1+ 14 ])) :* m)) :+ ((con (+ 15)) :* n)) :+ ((con (-[1+ 14 ])) :* p))) :+ (b :* (((((((con (-[1+ 14 ])) :* i) :+ ((con (+ 30)) :* j)) :+ ((con (-[1+ 14 ])) :* k)) :+ ((con (+ 15)) :* m)) :+ ((con (-[1+ 14 ])) :* n)) :+ ((con (+ 15)) :* o)))) :+ (c :* (((((((con (-[1+ 14 ])) :* j) :+ ((con (+ 30)) :* k)) :+ ((con (-[1+ 14 ])) :* l)) :+ ((con (+ 15)) :* n)) :+ ((con (-[1+ 14 ])) :* o)) :+ ((con (+ 15)) :* p)))) :+ (d :* (((((((con (+ 15)) :* i) :+ ((con (-[1+ 14 ])) :* k)) :+ ((con (+ 30)) :* l)) :+ ((con (-[1+ 14 ])) :* m)) :+ ((con (+ 15)) :* o)) :+ ((con (-[1+ 14 ])) :* p)))) :+ (e :* (((((((con (-[1+ 14 ])) :* i) :+ ((con (+ 15)) :* j)) :+ ((con (-[1+ 14 ])) :* l)) :+ ((con (+ 30)) :* m)) :+ ((con (-[1+ 14 ])) :* n)) :+ ((con (+ 15)) :* p)))) :+ (f :* (((((((con (+ 15)) :* i) :+ ((con (-[1+ 14 ])) :* j)) :+ ((con (+ 15)) :* k)) :+ ((con (-[1+ 14 ])) :* m)) :+ ((con (+ 30)) :* n)) :+ ((con (-[1+ 14 ])) :* o)))) :+ (g :* (((((((con (+ 15)) :* j) :+ ((con (-[1+ 14 ])) :* k)) :+ ((con (+ 15)) :* l)) :+ ((con (-[1+ 14 ])) :* n)) :+ ((con (+ 30)) :* o)) :+ ((con (-[1+ 14 ])) :* p)))) :+ (h :* (((((((con (-[1+ 14 ])) :* i) :+ ((con (+ 15)) :* k)) :+ ((con (-[1+ 14 ])) :* l)) :+ ((con (+ 15)) :* m)) :+ ((con (-[1+ 14 ])) :* o)) :+ ((con (+ 30)) :* p))))) refl a b c d e f g h i j k l m n o p

module Native (inputs : Round11.BishopCutset) where
  module N = R.Native inputs
  zeta : BishopComplex
  zeta = N.B.Phase.zeta

  nativeTrace15 : Chart.Lattice → Chart.Lattice → BishopComplex
  nativeTrace15 x y = M.sumN 8 (λ k → (weightB zeta k *C N.originalRead x k) *C N.originalRead y (opposite k))

  actualTrace15 : ∀ x y → nativeTrace15 x y ≈C embedZ ((+ 15) * Chart.metric x y)
  actualTrace15 x y =
    let
      u = Chart.fromLattice x
      v = Chart.fromLattice y
      eq = trans (traceExact u v) (trans (sym (Chart.traceWeld u v))
        (cong (λ a → (+ 15) * a) (cong₂ Chart.metric (Chart.chartRight x) (Chart.chartRight y))))
    in ≈C-trans
      (M.sumCong 8 (λ k → mulCongruent
        (mulCongruent (≈C-refl _) (≈C-sym (N.actualRead u k)))
        (≈C-trans (≈C-sym (N.actualRead v (opposite k))) (≈C-sym (oppositeRead zeta (R.coeffVector v) k)))))
      (≈C-trans (weightedForm zeta N.root (R.coeffVector u) (R.coeffVector v))
        (≈C-trans (≈C-sym (intFormRead zeta u v)) (Emb.embedOriginalComplexCongruent (cong (λ a → P.real (Read.qZ a)) eq))))
