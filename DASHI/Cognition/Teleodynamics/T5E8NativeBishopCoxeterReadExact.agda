module DASHI.Cognition.Teleodynamics.T5E8NativeBishopCoxeterReadExact where

-- Johl Brown / DASHI: original integral companion -> actual Bishop
-- primitive eigenmode evaluation, using the existing chart and its
-- exact cyclotomic polynomial. No numerical eigenvectors.
-- Source-written, exact-head Agda acceptance outstanding.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Integer using (ℤ; +_; -[1+_])
import Data.Integer as Z
import Data.Integer.Properties as ZP
import Data.Rational.Base as Q
import Data.Rational.Properties as QP
import Data.Rational.Unnormalised as U
open import Data.Rational.Tactic.RingSolver using (solve)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
import DASHI.Analysis.BishopSetoidComplexExact as C
import DASHI.Analysis.BishopMachinFiniteCompositionPolynomialExact as P
import DASHI.Analysis.BishopRationalPolynomialEvaluationExact as A
import DASHI.Analysis.BishopMachinPositiveCompositionCoefficientsExact as Normalize
import DASHI.Cognition.Teleodynamics.T5E8DirectionalLatticeExact as E
import DASHI.Cognition.Teleodynamics.T5E8CoxeterCyclotomicChartExact as Chart
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopCyclotomicModesExact as Modes
import DASHI.Mathematics.Algebra.CayleyDicksonRationalComplexQuaternionExact as QComplex
import DASHI.Physics.YangMills.YangMillsSubmissionBishopCutsetExact as Round11
open C using (BishopComplex; _≈C_; _+C_; _*C_; zeroC; oneC; powC; ≈C-refl; ≈C-sym; ≈C-trans; mulCongruent; addCongruent)
open E using (v8)

qZ : ℤ → Q.ℚ
qZ x = Q.fromℚᵘ (U._/_ x 1)

qZAdd : ∀ a b → qZ (Z._+_ a b) ≡ Q._+_ (qZ a) (qZ b)
qZAdd a b =
  trans (QP.fromℚᵘ-cong (U.*≡*
    (trans (ZP.*-identityʳ (Z._+_ a b))
      (sym (trans (ZP.*-identityʳ (Z._+_ (Z._*_ a (+ 1)) (Z._*_ b (+ 1))))
        (cong₂ Z._+_ (ZP.*-identityʳ a) (ZP.*-identityʳ b)))))))
    (Normalize.normAdd (U._/_ a 1) (U._/_ b 1))

qZMul : ∀ a b → qZ (Z._*_ a b) ≡ Q._*_ (qZ a) (qZ b)
qZMul a b = Normalize.normMul (U._/_ a 1) (U._/_ b 1)

polyQ : Q.ℚ → Q.ℚ → Q.ℚ → Q.ℚ → Q.ℚ → Q.ℚ → Q.ℚ → Q.ℚ → P.Poly
polyQ a b c d e f g h =
  P.real a ∷ P.real b ∷ P.real c ∷ P.real d ∷ P.real e ∷ P.real f ∷ P.real g ∷ P.real h ∷ []

polyZ : Chart.Lattice → P.Poly
polyZ (v8 a b c d e f g h) = polyQ (qZ a) (qZ b) (qZ c) (qZ d) (qZ e) (qZ f) (qZ g) (qZ h)

reducedQ : Q.ℚ → Q.ℚ → Q.ℚ → Q.ℚ → Q.ℚ → Q.ℚ → Q.ℚ → Q.ℚ → P.Poly
reducedQ a b c d e f g h =
  polyQ (Q._*_ (qZ (-[1+ 0 ])) h)
    (Q._+_ a (Q._*_ (qZ (-[1+ 0 ])) h)) b (Q._+_ c h)
    (Q._+_ d h) (Q._+_ e h) f (Q._+_ g (Q._*_ (qZ (-[1+ 0 ])) h))

chartReduced : ∀ a b c d e f g h →
  polyZ (Chart.zetaStep (v8 a b c d e f g h)) ≡ reducedQ (qZ a) (qZ b) (qZ c) (qZ d) (qZ e) (qZ f) (qZ g) (qZ h)
chartReduced a b c d e f g h
  rewrite qZMul (-[1+ 0 ]) h
        | qZAdd a (Z._*_ (-[1+ 0 ]) h)
        | qZAdd c h | qZAdd d h | qZAdd e h
        | qZAdd g (Z._*_ (-[1+ 0 ]) h)
        | qZMul (-[1+ 0 ]) h = refl

-- Finite coefficient identity X p = p_reduced + h Phi30.
-- Every coefficient is proved over arbitrary rational a,...,h.
shiftIdentity : ∀ a b c d e f g h →
  QComplex.zeroC ∷ polyQ a b c d e f g h
  ≡ P.addP (reducedQ a b c d e f g h) (P.scaleP (P.real h) Modes.phi30)
shiftIdentity a b c d e f g h =
  cong₂ _∷_ (QComplex.complexExt (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ []))
    (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ [])))
    (cong₂ _∷_ (QComplex.complexExt (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ []))
    (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ [])))
    (cong₂ _∷_ (QComplex.complexExt (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ []))
    (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ [])))
    (cong₂ _∷_ (QComplex.complexExt (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ []))
    (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ [])))
    (cong₂ _∷_ (QComplex.complexExt (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ []))
    (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ [])))
    (cong₂ _∷_ (QComplex.complexExt (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ []))
    (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ [])))
    (cong₂ _∷_ (QComplex.complexExt (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ []))
    (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ [])))
    (cong₂ _∷_ (QComplex.complexExt (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ []))
    (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ [])))
    (cong₂ _∷_ (QComplex.complexExt (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ []))
    (solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ [])))
    (refl)))))))))

read : BishopComplex → Chart.Lattice → BishopComplex
read z x = A.eval (polyZ x) z

companionRead : ∀ z → A.eval Modes.phi30 z ≈C zeroC →
  ∀ x → read z (Chart.zetaStep x) ≈C z *C read z x
companionRead z root (v8 a b c d e f g h) =
  let
    p = polyZ (v8 a b c d e f g h)
    r = reducedQ (qZ a) (qZ b) (qZ c) (qZ d) (qZ e) (qZ f) (qZ g) (qZ h)
    scaled = P.scaleP (P.real (qZ h)) Modes.phi30
    eq = shiftIdentity (qZ a) (qZ b) (qZ c) (qZ d) (qZ e) (qZ f) (qZ g) (qZ h)
    scaledZero = ≈C-trans (A.evalScale (P.real (qZ h)) Modes.phi30 z)
      (≈C-trans (mulCongruent (≈C-refl _) root) (A.mulZeroR _))
    reduced = ≈C-trans (A.evalAdd r scaled z)
      (≈C-trans (addCongruent (≈C-refl (A.eval r z)) scaledZero) (A.addZeroR (A.eval r z)))
  in ≈C-trans (Modes.evalCong z (chartReduced a b c d e f g h))
    (≈C-trans (≈C-sym reduced)
      (≈C-trans (Modes.evalCong z (sym eq)) (A.addZeroL (z *C A.eval p z))))

readPower : ∀ z → A.eval Modes.phi30 z ≈C zeroC →
  ∀ n x → read z (Chart.stepPower n x) ≈C powC z n *C read z x
readPower z root zero x = ≈C-sym (A.mulOneL (read z x))
readPower z root (suc n) x =
  ≈C-trans (companionRead z root (Chart.stepPower n x))
    (≈C-trans (mulCongruent (≈C-refl z) (readPower z root n x))
      (≈C-sym (A.mulAssoc z (powC z n) (read z x))))

readOriginal : BishopComplex → Chart.Lattice → BishopComplex
readOriginal z x = read z (Chart.fromLattice x)

coxeterRead : ∀ z → A.eval Modes.phi30 z ≈C zeroC →
  ∀ x → readOriginal z (Chart.coxeter x) ≈C z *C readOriginal z x
coxeterRead z root x =
  ≈C-trans
    (Modes.evalCong z (cong (λ y → polyZ (Chart.fromLattice (Chart.coxeter y))) (sym (Chart.chartRight x))))
    (≈C-trans
      (Modes.evalCong z (cong (λ y → polyZ (Chart.fromLattice y)) (Chart.coxeterWeld (Chart.fromLattice x))))
      (≈C-trans (Modes.evalCong z (cong polyZ (Chart.chartLeft (Chart.zetaStep (Chart.fromLattice x)))))
        (companionRead z root (Chart.fromLattice x))))

module Native (inputs : Round11.BishopCutset) where
  module M = Modes.Native inputs

  modeRead : Modes.Mode → Chart.Lattice → BishopComplex
  modeRead m = readOriginal (M.mode m)

  actualCoxeterEigenmode : ∀ m x → modeRead m (Chart.coxeter x) ≈C M.mode m *C modeRead m x
  actualCoxeterEigenmode m = coxeterRead (M.mode m) (M.allModePhi30 m)
