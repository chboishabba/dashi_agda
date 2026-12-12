module DASHI.Cognition.Teleodynamics.T5E8NativeBishopHermitianExact where

-- Johl Brown / DASHI, ChatGPT-assisted; original Machin/Bishop,
-- cyclotomic conjugation and weighted trace geometry retain credit.
-- The opposite exponent is shown to be actual Cartesian conjugation,
-- not just a symbolic row permutation. Source-written; kernel pending.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Integer using (+_; _*_)
open import Data.Rational.Unnormalised using (0ℚᵘ; 1ℚᵘ; _/_)
import Data.Rational.Base as Rat
import Data.Fin.Base as Fin
import Real as R
import RealProperties as RP
import DASHI.Analysis.BishopSetoidComplexExact as C
import DASHI.Analysis.BishopMachinFiniteCompositionPolynomialExact as P
import DASHI.Analysis.BishopRationalPolynomialEvaluationExact as A
import DASHI.Analysis.BishopMachinRationalCayleyToOriginalComplexExact as Emb
import DASHI.Analysis.BishopMachinPrimitiveThirtyPhaseExact as Thirty
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopCoxeterReadExact as Read
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopCyclotomicModesExact as Modes
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopMatrixExact as M
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopMetricDataExact as D
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopReadbackExact as B
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopTraceExact as T
import DASHI.Cognition.Teleodynamics.T5E8CoxeterCyclotomicChartExact as Chart
import DASHI.Cognition.Teleodynamics.T5E8DirectionalLatticeExact as E
import DASHI.Mathematics.Algebra.CayleyDicksonRationalComplexQuaternionExact as Q
import DASHI.Physics.YangMills.YangMillsSubmissionBishopCutsetExact as Round11
open C using (BishopComplex; complex; zeroC; _+C_; _*C_; _≈C_; ≈C-trans; ≈C-sym; ≈C-refl; addCongruent; mulCongruent; conjugate)

conjugateZero : conjugate zeroC ≈C zeroC
conjugateZero = C.complex-equivalent RP.≃-refl (RP.≃-symm RP.0≃-0)

conjugateAdd : ∀ x y → conjugate (x +C y) ≈C conjugate x +C conjugate y
conjugateAdd (complex a b) (complex c d) =
  C.complex-equivalent RP.≃-refl
    (let open RP.ℝ-Solver in solve 2 (λ b d → ⊝ (b ⊕ d) ⊜ (⊝ b) ⊕ (⊝ d)) RP.≃-refl b d)

conjugateMul : ∀ x y → conjugate (x *C y) ≈C conjugate x *C conjugate y
conjugateMul (complex a b) (complex c d) =
  let open RP.ℝ-Solver in C.complex-equivalent
    (solve 4 (λ a b c d → (a ⊗ c) ⊖ (b ⊗ d) ⊜ (a ⊗ c) ⊖ ((⊝ b) ⊗ (⊝ d))) RP.≃-refl a b c d)
    (solve 4 (λ a b c d → ⊝ ((a ⊗ d) ⊕ (b ⊗ c)) ⊜ (a ⊗ (⊝ d)) ⊕ ((⊝ b) ⊗ c)) RP.≃-refl a b c d)

conjugateReal : ∀ q → conjugate (Emb.embedOriginalComplex (P.real q)) ≈C Emb.embedOriginalComplex (P.real q)
conjugateReal q = C.complex-equivalent RP.≃-refl (RP.≃-symm RP.0≃-0)

conjugateHorner : ∀ n z w (f : Fin.Fin n → Q.RationalComplex) →
  conjugate z ≈C w →
  (∀ i → conjugate (Emb.embedOriginalComplex (f i)) ≈C Emb.embedOriginalComplex (f i)) →
  conjugate (A.eval (B.tabulate n f) z) ≈C A.eval (B.tabulate n f) w
conjugateHorner zero z w f e real = conjugateZero
conjugateHorner (suc n) z w f e real =
  ≈C-trans (conjugateAdd (Emb.embedOriginalComplex (f Fin.zero))
    (z *C A.eval (B.tabulate n (λ j → f (Fin.suc j))) z))
    (addCongruent (real Fin.zero)
      (≈C-trans (conjugateMul z (A.eval (B.tabulate n (λ j → f (Fin.suc j))) z))
        (mulCongruent e (conjugateHorner n z w (λ j → f (Fin.suc j)) e (λ j → real (Fin.suc j))))))

coeffReal : ∀ x i → conjugate (B.coeffVector x i) ≈C B.coeffVector x i
coeffReal (E.v8 a b c d e f g h) Fin.zero = conjugateReal (Read.qZ a)
coeffReal (E.v8 a b c d e f g h) (Fin.suc Fin.zero) = conjugateReal (Read.qZ b)
coeffReal (E.v8 a b c d e f g h) (Fin.suc (Fin.suc Fin.zero)) = conjugateReal (Read.qZ c)
coeffReal (E.v8 a b c d e f g h) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = conjugateReal (Read.qZ d)
coeffReal (E.v8 a b c d e f g h) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = conjugateReal (Read.qZ e)
coeffReal (E.v8 a b c d e f g h) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = conjugateReal (Read.qZ f)
coeffReal (E.v8 a b c d e f g h) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = conjugateReal (Read.qZ g)
coeffReal (E.v8 a b c d e f g h) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = conjugateReal (Read.qZ h)

module Native (inputs : Round11.BishopCutset) where
  module N = B.Native inputs
  module Phase = N.B
  module Trace = T.Native inputs

  actualPair : ∀ i → Phase.mode (B.modeIndex i) ≈C
    Phase.Phase.trigPair (Thirty.angle (Modes.exponent (B.modeIndex i)))
  actualPair i = ≈C-trans (Phase.modePhase (B.modeIndex i))
    (Phase.Phase.phaseRead (Thirty.angle (Modes.exponent (B.modeIndex i))))

  oppositePair : ∀ i → Phase.Phase.trigPair (Thirty.angle (Modes.exponent (B.modeIndex (T.opposite i)))) ≈C
    conjugate (Phase.Phase.trigPair (Thirty.angle (Modes.exponent (B.modeIndex i))))
  oppositePair Fin.zero = Phase.G.pairComplement (Thirty.angle 29) (Thirty.angle 1)
    (let open RP.ℝ-Solver in solve 1 (λ p → Κ (+ 29 / 15) ⊗ p ⊜ (⊝ (Κ (+ 1 / 15) ⊗ p)) ⊕ (p ⊕ p)) RP.≃-refl Thirty.piB)
  oppositePair (Fin.suc Fin.zero) = Phase.G.pairComplement (Thirty.angle 23) (Thirty.angle 7)
    (let open RP.ℝ-Solver in solve 1 (λ p → Κ (+ 23 / 15) ⊗ p ⊜ (⊝ (Κ (+ 7 / 15) ⊗ p)) ⊕ (p ⊕ p)) RP.≃-refl Thirty.piB)
  oppositePair (Fin.suc (Fin.suc Fin.zero)) = Phase.G.pairComplement (Thirty.angle 19) (Thirty.angle 11)
    (let open RP.ℝ-Solver in solve 1 (λ p → Κ (+ 19 / 15) ⊗ p ⊜ (⊝ (Κ (+ 11 / 15) ⊗ p)) ⊕ (p ⊕ p)) RP.≃-refl Thirty.piB)
  oppositePair (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = Phase.G.pairComplement (Thirty.angle 17) (Thirty.angle 13)
    (let open RP.ℝ-Solver in solve 1 (λ p → Κ (+ 17 / 15) ⊗ p ⊜ (⊝ (Κ (+ 13 / 15) ⊗ p)) ⊕ (p ⊕ p)) RP.≃-refl Thirty.piB)
  oppositePair (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = Phase.G.pairComplement (Thirty.angle 13) (Thirty.angle 17)
    (let open RP.ℝ-Solver in solve 1 (λ p → Κ (+ 13 / 15) ⊗ p ⊜ (⊝ (Κ (+ 17 / 15) ⊗ p)) ⊕ (p ⊕ p)) RP.≃-refl Thirty.piB)
  oppositePair (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = Phase.G.pairComplement (Thirty.angle 11) (Thirty.angle 19)
    (let open RP.ℝ-Solver in solve 1 (λ p → Κ (+ 11 / 15) ⊗ p ⊜ (⊝ (Κ (+ 19 / 15) ⊗ p)) ⊕ (p ⊕ p)) RP.≃-refl Thirty.piB)
  oppositePair (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = Phase.G.pairComplement (Thirty.angle 7) (Thirty.angle 23)
    (let open RP.ℝ-Solver in solve 1 (λ p → Κ (+ 7 / 15) ⊗ p ⊜ (⊝ (Κ (+ 23 / 15) ⊗ p)) ⊕ (p ⊕ p)) RP.≃-refl Thirty.piB)
  oppositePair (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = Phase.G.pairComplement (Thirty.angle 1) (Thirty.angle 29)
    (let open RP.ℝ-Solver in solve 1 (λ p → Κ (+ 1 / 15) ⊗ p ⊜ (⊝ (Κ (+ 29 / 15) ⊗ p)) ⊕ (p ⊕ p)) RP.≃-refl Thirty.piB)

  actualOpposite : ∀ i → conjugate (Phase.mode (B.modeIndex i)) ≈C Phase.mode (B.modeIndex (T.opposite i))
  actualOpposite i = ≈C-trans (C.conjugateCongruent (actualPair i))
    (≈C-trans (≈C-sym (oppositePair i)) (≈C-sym (actualPair (T.opposite i))))

  cyclicReadOpposite : ∀ x i →
    conjugate (Read.read (Phase.mode (B.modeIndex i)) x) ≈C Read.read (Phase.mode (B.modeIndex (T.opposite i))) x
  cyclicReadOpposite (E.v8 a b c d e f g h) i =
    conjugateHorner 8 (Phase.mode (B.modeIndex i)) (Phase.mode (B.modeIndex (T.opposite i)))
      (B.coefficients (E.v8 a b c d e f g h)) (actualOpposite i) (coeffReal (E.v8 a b c d e f g h))

  originalReadOpposite : ∀ x i → conjugate (N.originalRead x i) ≈C N.originalRead x (T.opposite i)
  originalReadOpposite x i = cyclicReadOpposite (Chart.fromLattice x) i

  hermitianTrace15 : Chart.Lattice → Chart.Lattice → BishopComplex
  hermitianTrace15 x y = M.sumN 8 (λ i →
    (T.weightB Trace.zeta i *C N.originalRead x i) *C conjugate (N.originalRead y i))

  actualHermitianTrace15 : ∀ x y → hermitianTrace15 x y ≈C T.embedZ ((+ 15) * Chart.metric x y)
  actualHermitianTrace15 x y =
    ≈C-trans (M.sumCong 8 (λ i → mulCongruent (≈C-refl _) (originalReadOpposite y i)))
      (Trace.actualTrace15 x y)
