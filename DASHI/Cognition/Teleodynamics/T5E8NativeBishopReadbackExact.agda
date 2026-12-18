module DASHI.Cognition.Teleodynamics.T5E8NativeBishopReadbackExact where

-- Johl Brown / DASHI: literal readback between the reduced polynomial
-- matrix and the original Bishop Coxeter evaluation. Reuses exact
-- quotient certificates and the original Machin primitive phase.
-- Source-written; Agda acceptance pending.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Integer using (+_)
open import Data.Rational.Base using (_/_)
import Data.Fin.Base as Fin
import DASHI.Analysis.BishopSetoidComplexExact as C
import DASHI.Analysis.BishopMachinFiniteCompositionPolynomialExact as P
import DASHI.Analysis.BishopMachinRationalCayleyToOriginalComplexExact as Emb
import DASHI.Analysis.BishopRationalPolynomialEvaluationExact as A
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopCyclotomicModesExact as Modes
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopMetricDataExact as D
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopMatrixExact as M
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopCoxeterReadExact as Read
import DASHI.Cognition.Teleodynamics.T5E8CoxeterCyclotomicChartExact as Chart
import DASHI.Cognition.Teleodynamics.T5E8DirectionalLatticeExact as E
import DASHI.Mathematics.Algebra.CayleyDicksonRationalComplexQuaternionExact as Q
import DASHI.Physics.YangMills.YangMillsSubmissionBishopCutsetExact as Round11
open C using (BishopComplex; zeroC; oneC; powC; _+C_; _*C_; _≈C_; ≈C-trans; ≈C-sym; ≈C-refl; addCongruent; mulCongruent)

zeroPoly : Nat → P.Poly
zeroPoly zero = []
zeroPoly (suc n) = Q.zeroC ∷ zeroPoly n

zeroRead : ∀ z n → A.eval (zeroPoly n) z ≈C zeroC
zeroRead z zero = ≈C-refl zeroC
zeroRead z (suc n) =
  ≈C-trans (addCongruent (≈C-refl zeroC) (≈C-trans (mulCongruent (≈C-refl z) (zeroRead z n)) (A.mulZeroR z)))
    (A.addZeroL zeroC)

paddedPower : ∀ z n → A.eval (P.addP (P.monomial n Q.oneC) D.zero31) z ≈C powC z n
paddedPower z n =
  ≈C-trans (A.evalAdd (P.monomial n Q.oneC) D.zero31 z)
    (≈C-trans (addCongruent
      (≈C-trans (A.evalMonomial n Q.oneC z) (A.mulOneR (powC z n)))
      (zeroRead z 31)) (A.addZeroR (powC z n)))

entryRead : ∀ z → A.eval Modes.phi30 z ≈C zeroC → ∀ i j →
  M.evaluate z D.forward i j ≈C powC z (D.residue i j)
entryRead z root i j =
  ≈C-trans (≈C-sym (M.certificate z _ _ _ root (D.forwardPowerCertificate i j)))
    (paddedPower z (D.residue i j))

inverseEntryRead : ∀ z → A.eval Modes.phi30 z ≈C zeroC → ∀ i j →
  M.evaluate z D.conjugateForward i j ≈C powC z (D.inverseResidue i j)
inverseEntryRead z root i j =
  ≈C-trans (≈C-sym (M.certificate z _ _ _ root (D.conjugateForwardPowerCertificate i j)))
    (paddedPower z (D.inverseResidue i j))

-- Arbitrary finite Horner readback, independent of the selected modes.
tabulate : ∀ n → (Fin.Fin n → Q.RationalComplex) → P.Poly
tabulate zero f = []
tabulate (suc n) f = f Fin.zero ∷ tabulate n (λ j → f (Fin.suc j))

hornerRead : ∀ n z f → A.eval (tabulate n f) z ≈C
  M.sumN n (λ j → powC z (Fin.toℕ j) *C Emb.embedOriginalComplex (f j))
hornerRead zero z f = ≈C-refl zeroC
hornerRead (suc n) z f =
  ≈C-trans (addCongruent (≈C-sym (A.mulOneL (Emb.embedOriginalComplex (f Fin.zero))))
    (mulCongruent (≈C-refl z) (hornerRead n z (λ j → f (Fin.suc j)))))
    (addCongruent (≈C-refl _)
      (≈C-trans (M.sumMulL n z (λ j → powC z (Fin.toℕ j) *C Emb.embedOriginalComplex (f (Fin.suc j))))
        (M.sumCong n (λ j → ≈C-sym (A.mulAssoc z (powC z (Fin.toℕ j)) (Emb.embedOriginalComplex (f (Fin.suc j))))))))

coefficients : Chart.Lattice → D.I → Q.RationalComplex
coefficients (E.v8 a b c d e f g h) Fin.zero = P.real (Read.qZ a)
coefficients (E.v8 a b c d e f g h) (Fin.suc Fin.zero) = P.real (Read.qZ b)
coefficients (E.v8 a b c d e f g h) (Fin.suc (Fin.suc Fin.zero)) = P.real (Read.qZ c)
coefficients (E.v8 a b c d e f g h) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = P.real (Read.qZ d)
coefficients (E.v8 a b c d e f g h) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = P.real (Read.qZ e)
coefficients (E.v8 a b c d e f g h) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = P.real (Read.qZ f)
coefficients (E.v8 a b c d e f g h) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = P.real (Read.qZ g)
coefficients (E.v8 a b c d e f g h) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = P.real (Read.qZ h)

coeffVector : Chart.Lattice → M.Vector
coeffVector x j = Emb.embedOriginalComplex (coefficients x j)

modeIndex : D.I → Modes.Mode
modeIndex Fin.zero = Modes.m1
modeIndex (Fin.suc Fin.zero) = Modes.m7
modeIndex (Fin.suc (Fin.suc Fin.zero)) = Modes.m11
modeIndex (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = Modes.m13
modeIndex (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = Modes.m17
modeIndex (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = Modes.m19
modeIndex (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = Modes.m23
modeIndex (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = Modes.m29

module Native (inputs : Round11.BishopCutset) where
  module N = Read.Native inputs
  module B = N.M
  open B using (mode)

  root : A.eval Modes.phi30 B.Phase.zeta ≈C zeroC
  root = ≈C-trans (≈C-sym (evalCongRoot B.Phase.zeta)) (B.allModePhi30 Modes.m1)
    where
    polynomialCong : ∀ p {u v} → u ≈C v → A.eval p u ≈C A.eval p v
    polynomialCong [] e = ≈C-refl zeroC
    polynomialCong (a ∷ p) e = addCongruent (≈C-refl _) (mulCongruent e (polynomialCong p e))

    evalCongRoot : ∀ z → A.eval Modes.phi30 (powC z 1) ≈C A.eval Modes.phi30 z
    evalCongRoot z = polynomialCong Modes.phi30 (A.mulOneR z)

  actualPower : ∀ i j →
    powC (mode (modeIndex i)) (Fin.toℕ j) ≈C powC B.Phase.zeta (D.residue i j)
  actualPower Fin.zero Fin.zero = A.powerMul B.Phase.zeta 1 0
  actualPower Fin.zero (Fin.suc Fin.zero) = A.powerMul B.Phase.zeta 1 1
  actualPower Fin.zero (Fin.suc (Fin.suc Fin.zero)) = A.powerMul B.Phase.zeta 1 2
  actualPower Fin.zero (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = A.powerMul B.Phase.zeta 1 3
  actualPower Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = A.powerMul B.Phase.zeta 1 4
  actualPower Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = A.powerMul B.Phase.zeta 1 5
  actualPower Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = A.powerMul B.Phase.zeta 1 6
  actualPower Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = A.powerMul B.Phase.zeta 1 7
  actualPower (Fin.suc Fin.zero) Fin.zero = A.powerMul B.Phase.zeta 7 0
  actualPower (Fin.suc Fin.zero) (Fin.suc Fin.zero) = A.powerMul B.Phase.zeta 7 1
  actualPower (Fin.suc Fin.zero) (Fin.suc (Fin.suc Fin.zero)) = A.powerMul B.Phase.zeta 7 2
  actualPower (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = A.powerMul B.Phase.zeta 7 3
  actualPower (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = A.powerMul B.Phase.zeta 7 4
  actualPower (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = ≈C-trans (A.powerMul B.Phase.zeta 7 5) (B.reduce30 5)
  actualPower (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = ≈C-trans (A.powerMul B.Phase.zeta 7 6) (B.reduce30 12)
  actualPower (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = ≈C-trans (A.powerMul B.Phase.zeta 7 7) (B.reduce30 19)
  actualPower (Fin.suc (Fin.suc Fin.zero)) Fin.zero = A.powerMul B.Phase.zeta 11 0
  actualPower (Fin.suc (Fin.suc Fin.zero)) (Fin.suc Fin.zero) = A.powerMul B.Phase.zeta 11 1
  actualPower (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc Fin.zero)) = A.powerMul B.Phase.zeta 11 2
  actualPower (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = ≈C-trans (A.powerMul B.Phase.zeta 11 3) (B.reduce30 3)
  actualPower (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = ≈C-trans (A.powerMul B.Phase.zeta 11 4) (B.reduce30 14)
  actualPower (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = ≈C-trans (A.powerMul B.Phase.zeta 11 5) (B.reduce30 25)
  actualPower (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = ≈C-trans (≈C-trans (A.powerMul B.Phase.zeta 11 6) (B.reduce30 36)) (B.reduce30 6)
  actualPower (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = ≈C-trans (≈C-trans (A.powerMul B.Phase.zeta 11 7) (B.reduce30 47)) (B.reduce30 17)
  actualPower (Fin.suc (Fin.suc (Fin.suc Fin.zero))) Fin.zero = A.powerMul B.Phase.zeta 13 0
  actualPower (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc Fin.zero) = A.powerMul B.Phase.zeta 13 1
  actualPower (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc Fin.zero)) = A.powerMul B.Phase.zeta 13 2
  actualPower (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = ≈C-trans (A.powerMul B.Phase.zeta 13 3) (B.reduce30 9)
  actualPower (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = ≈C-trans (A.powerMul B.Phase.zeta 13 4) (B.reduce30 22)
  actualPower (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = ≈C-trans (≈C-trans (A.powerMul B.Phase.zeta 13 5) (B.reduce30 35)) (B.reduce30 5)
  actualPower (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = ≈C-trans (≈C-trans (A.powerMul B.Phase.zeta 13 6) (B.reduce30 48)) (B.reduce30 18)
  actualPower (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = ≈C-trans (≈C-trans (≈C-trans (A.powerMul B.Phase.zeta 13 7) (B.reduce30 61)) (B.reduce30 31)) (B.reduce30 1)
  actualPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) Fin.zero = A.powerMul B.Phase.zeta 17 0
  actualPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc Fin.zero) = A.powerMul B.Phase.zeta 17 1
  actualPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc Fin.zero)) = ≈C-trans (A.powerMul B.Phase.zeta 17 2) (B.reduce30 4)
  actualPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = ≈C-trans (A.powerMul B.Phase.zeta 17 3) (B.reduce30 21)
  actualPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = ≈C-trans (≈C-trans (A.powerMul B.Phase.zeta 17 4) (B.reduce30 38)) (B.reduce30 8)
  actualPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = ≈C-trans (≈C-trans (A.powerMul B.Phase.zeta 17 5) (B.reduce30 55)) (B.reduce30 25)
  actualPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = ≈C-trans (≈C-trans (≈C-trans (A.powerMul B.Phase.zeta 17 6) (B.reduce30 72)) (B.reduce30 42)) (B.reduce30 12)
  actualPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = ≈C-trans (≈C-trans (≈C-trans (A.powerMul B.Phase.zeta 17 7) (B.reduce30 89)) (B.reduce30 59)) (B.reduce30 29)
  actualPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) Fin.zero = A.powerMul B.Phase.zeta 19 0
  actualPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc Fin.zero) = A.powerMul B.Phase.zeta 19 1
  actualPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc Fin.zero)) = ≈C-trans (A.powerMul B.Phase.zeta 19 2) (B.reduce30 8)
  actualPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = ≈C-trans (A.powerMul B.Phase.zeta 19 3) (B.reduce30 27)
  actualPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = ≈C-trans (≈C-trans (A.powerMul B.Phase.zeta 19 4) (B.reduce30 46)) (B.reduce30 16)
  actualPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = ≈C-trans (≈C-trans (≈C-trans (A.powerMul B.Phase.zeta 19 5) (B.reduce30 65)) (B.reduce30 35)) (B.reduce30 5)
  actualPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = ≈C-trans (≈C-trans (≈C-trans (A.powerMul B.Phase.zeta 19 6) (B.reduce30 84)) (B.reduce30 54)) (B.reduce30 24)
  actualPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = ≈C-trans (≈C-trans (≈C-trans (≈C-trans (A.powerMul B.Phase.zeta 19 7) (B.reduce30 103)) (B.reduce30 73)) (B.reduce30 43)) (B.reduce30 13)
  actualPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) Fin.zero = A.powerMul B.Phase.zeta 23 0
  actualPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc Fin.zero) = A.powerMul B.Phase.zeta 23 1
  actualPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc Fin.zero)) = ≈C-trans (A.powerMul B.Phase.zeta 23 2) (B.reduce30 16)
  actualPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = ≈C-trans (≈C-trans (A.powerMul B.Phase.zeta 23 3) (B.reduce30 39)) (B.reduce30 9)
  actualPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = ≈C-trans (≈C-trans (≈C-trans (A.powerMul B.Phase.zeta 23 4) (B.reduce30 62)) (B.reduce30 32)) (B.reduce30 2)
  actualPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = ≈C-trans (≈C-trans (≈C-trans (A.powerMul B.Phase.zeta 23 5) (B.reduce30 85)) (B.reduce30 55)) (B.reduce30 25)
  actualPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = ≈C-trans (≈C-trans (≈C-trans (≈C-trans (A.powerMul B.Phase.zeta 23 6) (B.reduce30 108)) (B.reduce30 78)) (B.reduce30 48)) (B.reduce30 18)
  actualPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = ≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (A.powerMul B.Phase.zeta 23 7) (B.reduce30 131)) (B.reduce30 101)) (B.reduce30 71)) (B.reduce30 41)) (B.reduce30 11)
  actualPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) Fin.zero = A.powerMul B.Phase.zeta 29 0
  actualPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc Fin.zero) = A.powerMul B.Phase.zeta 29 1
  actualPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc Fin.zero)) = ≈C-trans (A.powerMul B.Phase.zeta 29 2) (B.reduce30 28)
  actualPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = ≈C-trans (≈C-trans (A.powerMul B.Phase.zeta 29 3) (B.reduce30 57)) (B.reduce30 27)
  actualPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = ≈C-trans (≈C-trans (≈C-trans (A.powerMul B.Phase.zeta 29 4) (B.reduce30 86)) (B.reduce30 56)) (B.reduce30 26)
  actualPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = ≈C-trans (≈C-trans (≈C-trans (≈C-trans (A.powerMul B.Phase.zeta 29 5) (B.reduce30 115)) (B.reduce30 85)) (B.reduce30 55)) (B.reduce30 25)
  actualPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = ≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (A.powerMul B.Phase.zeta 29 6) (B.reduce30 144)) (B.reduce30 114)) (B.reduce30 84)) (B.reduce30 54)) (B.reduce30 24)
  actualPower (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = ≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (≈C-trans (A.powerMul B.Phase.zeta 29 7) (B.reduce30 173)) (B.reduce30 143)) (B.reduce30 113)) (B.reduce30 83)) (B.reduce30 53)) (B.reduce30 23)

  actualEntry : ∀ i j → M.evaluate B.Phase.zeta D.forward i j ≈C powC (mode (modeIndex i)) (Fin.toℕ j)
  actualEntry i j = ≈C-trans (entryRead B.Phase.zeta root i j) (≈C-sym (actualPower i j))

  actualRead : ∀ x i → M.forwardMap B.Phase.zeta (coeffVector x) i ≈C Read.read (mode (modeIndex i)) x
  actualRead (E.v8 a b c d e f g h) i =
    ≈C-trans (M.sumCong 8 (λ j → mulCongruent (actualEntry i j) (≈C-refl (coeffVector (E.v8 a b c d e f g h) j))))
      (≈C-sym (hornerRead 8 (mode (modeIndex i)) (coefficients (E.v8 a b c d e f g h))))

  originalRead : Chart.Lattice → M.Vector
  originalRead x i = N.modeRead (modeIndex i) x

  originalReconstruction : ∀ x i →
    M.inverseMap B.Phase.zeta (originalRead x) i ≈C coeffVector (Chart.fromLattice x) i
  originalReconstruction x i =
    ≈C-trans (mulCongruent (≈C-refl M.inv15)
      (M.sumCong 8 (λ j → mulCongruent (≈C-refl _) (≈C-sym (actualRead (Chart.fromLattice x) j)))))
      (M.leftInverse B.Phase.zeta root (coeffVector (Chart.fromLattice x)) i)

  arbitraryModeReconstruction : ∀ x i → M.forwardMap B.Phase.zeta (M.inverseMap B.Phase.zeta x) i ≈C x i
  arbitraryModeReconstruction = M.rightInverse B.Phase.zeta root
