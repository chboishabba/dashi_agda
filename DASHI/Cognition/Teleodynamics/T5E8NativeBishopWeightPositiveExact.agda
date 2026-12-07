module DASHI.Cognition.Teleodynamics.T5E8NativeBishopWeightPositiveExact where

-- Johl Brown / DASHI, ChatGPT-assisted. Original cyclotomic trace weights,
-- classical sums of squares and Bishop order retain attribution.
-- Exact source polynomial certificates; no numerical root selection.
-- Source-written, not kernel accepted.
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.Rational.Unnormalised as U using (ℚᵘ; 0ℚᵘ; 1ℚᵘ; _/_)
import Data.Rational.Unnormalised.Properties as UP
import Data.Rational.Base as Q
open import Relation.Nullary.Decidable.Core using (toWitness)
import Data.Fin.Base as Fin
import Real as R
import RealProperties as RP
import DASHI.Analysis.BishopSetoidComplexExact as C
import DASHI.Analysis.BishopMachinFiniteCompositionPolynomialExact as P
import DASHI.Analysis.BishopRationalPolynomialEvaluationExact as A
import DASHI.Analysis.BishopMachinRationalCayleyToOriginalComplexExact as Emb
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopMetricDataExact as D
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopMatrixExact as M
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopReadbackExact as B
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopTraceExact as T
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopHermitianExact as H
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopCoxeterReadExact as Read
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopCyclotomicModesExact as Modes
import DASHI.Cognition.Teleodynamics.T5E8DirectionalLatticeExact as E
import DASHI.Cognition.Teleodynamics.T5E8CoxeterCyclotomicChartExact as Chart
import DASHI.Foundations.BishopSquareNonnegativeExact as Sq
import DASHI.Physics.YangMills.YangMillsSubmissionBishopCutsetExact as Round11
open C using (BishopComplex; complex; zeroC; _≈C_; _+C_; _*C_; ≈C-trans; ≈C-sym; ≈C-refl; addCongruent; mulCongruent)
open R using (ℝ; _≃_; _≤_; _<_; _+_; _-_; _*_; 0ℝ; 1ℝ)

realZ : ℤ → ℝ
realZ n = C.re (T.embedZ n)

factorPoly : Chart.Lattice → D.I → P.Poly
factorPoly x i = D.sum8 (λ j → P.scaleP (B.coefficients x j) (D.forward i j))

normPoly : Chart.Lattice → D.I → P.Poly
normPoly x i = P.mulP (factorPoly x i) (factorPoly x (T.opposite i))

record Term : Set where
  constructor term
  field
    coefficient : ℚᵘ
    vector : Chart.Lattice
    nonnegative : 0ℚᵘ U.≤ coefficient
open Term

sumPoly : List Term → D.I → P.Poly
sumPoly [] i = []
sumPoly (t ∷ ts) i = P.addP
  (P.scaleP (P.real (Q.fromℚᵘ (coefficient t))) (normPoly (vector t) i))
  (sumPoly ts i)

positivePoly : ℤ → List Term → D.I → P.Poly
positivePoly c ts i = P.addP (P.real (Read.qZ c) ∷ []) (sumPoly ts i)

gapPoly : ℤ → ℤ → D.I → P.Poly
gapPoly a b i = P.addP (P.real (Read.qZ a) ∷ [])
  (P.scaleP (P.real (Read.qZ b)) (D.weight i))

lowerTerms : List Term
lowerTerms = term ((+ 264) / 1) (E.v8 (-[1+ 0 ]) (+ 1) (+ 0) (+ 0) (+ 1) (+ 0) (-[1+ 0 ]) (+ 0)) (toWitness {a? = UP._≤?_ 0ℚᵘ ((+ 264) / 1)} _) ∷ term ((+ 1) / 1) (E.v8 (+ 3) (-[1+ 1 ]) (+ 0) (+ 0) (-[1+ 1 ]) (+ 0) (+ 2) (+ 0)) (toWitness {a? = UP._≤?_ 0ℚᵘ ((+ 1) / 1)} _) ∷ term ((+ 4) / 1) (E.v8 (+ 3) (-[1+ 2 ]) (-[1+ 0 ]) (+ 0) (-[1+ 0 ]) (+ 1) (+ 2) (-[1+ 0 ])) (toWitness {a? = UP._≤?_ 0ℚᵘ ((+ 4) / 1)} _) ∷ []

upperTerms : List Term
upperTerms = term ((+ 6285) / 1) (E.v8 (-[1+ 1 ]) (+ 2) (+ 3) (+ 4) (+ 4) (+ 1) (-[1+ 2 ]) (-[1+ 4 ])) (toWitness {a? = UP._≤?_ 0ℚᵘ ((+ 6285) / 1)} _) ∷ term ((+ 14521) / 1) (E.v8 (+ 0) (+ 0) (+ 0) (+ 1) (+ 2) (+ 1) (-[1+ 0 ]) (-[1+ 1 ])) (toWitness {a? = UP._≤?_ 0ℚᵘ ((+ 14521) / 1)} _) ∷ term ((+ 3471) / 1) (E.v8 (-[1+ 3 ]) (+ 1) (+ 2) (+ 4) (+ 5) (+ 2) (-[1+ 2 ]) (-[1+ 5 ])) (toWitness {a? = UP._≤?_ 0ℚᵘ ((+ 3471) / 1)} _) ∷ term ((+ 1851) / 1) (E.v8 (-[1+ 1 ]) (-[1+ 0 ]) (-[1+ 0 ]) (+ 1) (+ 3) (+ 2) (-[1+ 0 ]) (-[1+ 2 ])) (toWitness {a? = UP._≤?_ 0ℚᵘ ((+ 1851) / 1)} _) ∷ []

lowerQuotient : D.I → P.Poly
lowerQuotient Fin.zero = (P.real ((-[1+ 287 ]) / 1) ∷ P.real ((+ 576) / 1) ∷ P.real ((-[1+ 295 ]) / 1) ∷ P.real ((-[1+ 267 ]) / 1) ∷ P.real ((+ 296) / 1) ∷ P.real ((-[1+ 19 ]) / 1) ∷ P.real ((+ 4) / 1) ∷ [])
lowerQuotient (Fin.suc Fin.zero) = (P.real ((-[1+ 291 ]) / 1) ∷ P.real ((+ 580) / 1) ∷ P.real ((+ 280) / 1) ∷ P.real ((-[1+ 19 ]) / 1) ∷ P.real ((-[1+ 299 ]) / 1) ∷ P.real ((-[1+ 279 ]) / 1) ∷ P.real ((+ 304) / 1) ∷ [])
lowerQuotient (Fin.suc (Fin.suc Fin.zero)) = (P.real ((-[1+ 559 ]) / 1) ∷ P.real ((-[1+ 263 ]) / 1) ∷ P.real ((-[1+ 279 ]) / 1) ∷ P.real ((-[1+ 267 ]) / 1) ∷ P.real ((+ 16) / 1) ∷ P.real ((+ 268) / 1) ∷ P.real ((+ 268) / 1) ∷ [])
lowerQuotient (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = (P.real ((-[1+ 571 ]) / 1) ∷ P.real ((+ 1396) / 1) ∷ P.real ((-[1+ 823 ]) / 1) ∷ P.real ((-[1+ 19 ]) / 1) ∷ P.real ((-[1+ 27 ]) / 1) ∷ P.real ((-[1+ 1103 ]) / 1) ∷ P.real ((+ 1136) / 1) ∷ [])
lowerQuotient (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = (P.real ((-[1+ 571 ]) / 1) ∷ P.real ((+ 1396) / 1) ∷ P.real ((-[1+ 823 ]) / 1) ∷ P.real ((-[1+ 19 ]) / 1) ∷ P.real ((-[1+ 27 ]) / 1) ∷ P.real ((-[1+ 1103 ]) / 1) ∷ P.real ((+ 1136) / 1) ∷ [])
lowerQuotient (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = (P.real ((-[1+ 559 ]) / 1) ∷ P.real ((-[1+ 263 ]) / 1) ∷ P.real ((-[1+ 279 ]) / 1) ∷ P.real ((-[1+ 267 ]) / 1) ∷ P.real ((+ 16) / 1) ∷ P.real ((+ 268) / 1) ∷ P.real ((+ 268) / 1) ∷ [])
lowerQuotient (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = (P.real ((-[1+ 291 ]) / 1) ∷ P.real ((+ 580) / 1) ∷ P.real ((+ 280) / 1) ∷ P.real ((-[1+ 19 ]) / 1) ∷ P.real ((-[1+ 299 ]) / 1) ∷ P.real ((-[1+ 279 ]) / 1) ∷ P.real ((+ 304) / 1) ∷ [])
lowerQuotient (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = (P.real ((-[1+ 287 ]) / 1) ∷ P.real ((+ 576) / 1) ∷ P.real ((-[1+ 295 ]) / 1) ∷ P.real ((-[1+ 267 ]) / 1) ∷ P.real ((+ 296) / 1) ∷ P.real ((-[1+ 19 ]) / 1) ∷ P.real ((+ 4) / 1) ∷ [])

upperQuotient : D.I → P.Poly
upperQuotient Fin.zero = (P.real ((-[1+ 318737 ]) / 1) ∷ P.real ((+ 73494) / 1) ∷ P.real ((-[1+ 166583 ]) / 1) ∷ P.real ((-[1+ 219983 ]) / 1) ∷ P.real ((-[1+ 148145 ]) / 1) ∷ P.real ((+ 25872) / 1) ∷ P.real ((+ 356824) / 1) ∷ [])
upperQuotient (Fin.suc Fin.zero) = (P.real ((-[1+ 218569 ]) / 1) ∷ P.real ((+ 632068) / 1) ∷ P.real ((-[1+ 407479 ]) / 1) ∷ P.real ((+ 73714) / 1) ∷ P.real ((+ 184100) / 1) ∷ P.real ((-[1+ 501437 ]) / 1) ∷ P.real ((+ 327556) / 1) ∷ [])
upperQuotient (Fin.suc (Fin.suc Fin.zero)) = (P.real ((-[1+ 171665 ]) / 1) ∷ P.real ((+ 261126) / 1) ∷ P.real ((+ 2472) / 1) ∷ P.real ((-[1+ 219983 ]) / 1) ∷ P.real ((-[1+ 85601 ]) / 1) ∷ P.real ((+ 47856) / 1) ∷ P.real ((+ 125224) / 1) ∷ [])
upperQuotient (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = (P.real ((-[1+ 156025 ]) / 1) ∷ P.real ((+ 190852) / 1) ∷ P.real ((+ 11752) / 1) ∷ P.real ((+ 73714) / 1) ∷ P.real ((+ 37028) / 1) ∷ P.real ((-[1+ 144749 ]) / 1) ∷ P.real ((+ 55396) / 1) ∷ [])
upperQuotient (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = (P.real ((-[1+ 156025 ]) / 1) ∷ P.real ((+ 190852) / 1) ∷ P.real ((+ 11752) / 1) ∷ P.real ((+ 73714) / 1) ∷ P.real ((+ 37028) / 1) ∷ P.real ((-[1+ 144749 ]) / 1) ∷ P.real ((+ 55396) / 1) ∷ [])
upperQuotient (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = (P.real ((-[1+ 171665 ]) / 1) ∷ P.real ((+ 261126) / 1) ∷ P.real ((+ 2472) / 1) ∷ P.real ((-[1+ 219983 ]) / 1) ∷ P.real ((-[1+ 85601 ]) / 1) ∷ P.real ((+ 47856) / 1) ∷ P.real ((+ 125224) / 1) ∷ [])
upperQuotient (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = (P.real ((-[1+ 218569 ]) / 1) ∷ P.real ((+ 632068) / 1) ∷ P.real ((-[1+ 407479 ]) / 1) ∷ P.real ((+ 73714) / 1) ∷ P.real ((+ 184100) / 1) ∷ P.real ((-[1+ 501437 ]) / 1) ∷ P.real ((+ 327556) / 1) ∷ [])
upperQuotient (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = (P.real ((-[1+ 318737 ]) / 1) ∷ P.real ((+ 73494) / 1) ∷ P.real ((-[1+ 166583 ]) / 1) ∷ P.real ((-[1+ 219983 ]) / 1) ∷ P.real ((-[1+ 148145 ]) / 1) ∷ P.real ((+ 25872) / 1) ∷ P.real ((+ 356824) / 1) ∷ [])

lowerCertificate : ∀ i → positivePoly ((+ 3)) lowerTerms i ≡ P.addP (gapPoly ((-[1+ 299 ])) ((+ 300)) i) (P.mulP (lowerQuotient i) Modes.phi30)
lowerCertificate Fin.zero = refl
lowerCertificate (Fin.suc Fin.zero) = refl
lowerCertificate (Fin.suc (Fin.suc Fin.zero)) = refl
lowerCertificate (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl
lowerCertificate (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = refl
lowerCertificate (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = refl
lowerCertificate (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = refl
lowerCertificate (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = refl

upperCertificate : ∀ i → positivePoly ((+ 582)) upperTerms i ≡ P.addP (gapPoly ((+ 582000)) ((-[1+ 58199 ])) i) (P.mulP (upperQuotient i) Modes.phi30)
upperCertificate Fin.zero = refl
upperCertificate (Fin.suc Fin.zero) = refl
upperCertificate (Fin.suc (Fin.suc Fin.zero)) = refl
upperCertificate (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl
upperCertificate (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = refl
upperCertificate (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = refl
upperCertificate (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = refl
upperCertificate (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = refl


-- Cartesian norm readback on the original setoid.
norm : BishopComplex → ℝ
norm z = C.re z * C.re z + C.im z * C.im z

normRead : ∀ z → z *C C.conjugate z ≈C complex (norm z) 0ℝ
normRead (complex a b) =
  let open RP.ℝ-Solver in C.complex-equivalent
    (solve 2 (λ a b → (a ⊗ a) ⊖ (b ⊗ (⊝ b)) ⊜ (a ⊗ a) ⊕ (b ⊗ b)) RP.≃-refl a b)
    (solve 2 (λ a b → (a ⊗ (⊝ b)) ⊕ (b ⊗ a) ⊜ Κ 0ℚᵘ) RP.≃-refl a b)

addNN : ∀ a b → 0ℝ ≤ a → 0ℝ ≤ b → 0ℝ ≤ a + b
addNN a b an bn = RP.≤-trans an
  (RP.≤-respˡ-≃ (RP.+-identityʳ a) (RP.+-monoʳ-≤ a bn))

normNN : ∀ z → 0ℝ ≤ norm z
normNN z = addNN _ _
  (RP.nonNegx⇒0≤x (Sq.bishopSquareNonnegative (C.re z)))
  (RP.nonNegx⇒0≤x (Sq.bishopSquareNonnegative (C.im z)))

realAdd : ∀ a b → complex a 0ℝ +C complex b 0ℝ ≈C complex (a + b) 0ℝ
realAdd a b = C.complex-equivalent RP.≃-refl (RP.+-identityˡ 0ℝ)

realMul : ∀ a b → complex a 0ℝ *C complex b 0ℝ ≈C complex (a * b) 0ℝ
realMul a b =
  let open RP.ℝ-Solver in C.complex-equivalent
    (solve 2 (λ a b → (a ⊗ b) ⊖ (Κ 0ℚᵘ ⊗ Κ 0ℚᵘ) ⊜ a ⊗ b) RP.≃-refl a b)
    (solve 2 (λ a b → (a ⊗ Κ 0ℚᵘ) ⊕ (Κ 0ℚᵘ ⊗ b) ⊜ Κ 0ℚᵘ) RP.≃-refl a b)

module Native (inputs : Round11.BishopCutset) where
  module N = B.Native inputs
  module Herm = H.Native inputs
  zeta : BishopComplex
  zeta = N.B.Phase.zeta

  factorRead : ∀ x i → A.eval (factorPoly x i) zeta ≈C Read.read (N.B.mode (B.modeIndex i)) x
  factorRead x i =
    ≈C-trans (M.evalSum8 zeta (λ j → P.scaleP (B.coefficients x j) (D.forward i j)))
      (≈C-trans (M.sumCong 8 (λ j → ≈C-trans (A.evalScale (B.coefficients x j) (D.forward i j) zeta)
        (A.mulComm (B.coeffVector x j) (A.eval (D.forward i j) zeta))))
        (N.actualRead x i))

  factorValue : Chart.Lattice → D.I → BishopComplex
  factorValue x i = Read.read (N.B.mode (B.modeIndex i)) x

  actualNorm : ∀ x i → A.eval (normPoly x i) zeta ≈C complex (norm (factorValue x i)) 0ℝ
  actualNorm x i = ≈C-trans (A.evalMul (factorPoly x i) (factorPoly x (T.opposite i)) zeta)
    (≈C-trans (mulCongruent (factorRead x i)
      (≈C-trans (factorRead x (T.opposite i)) (≈C-sym (Herm.cyclicReadOpposite x i))))
      (normRead (factorValue x i)))

  termReal : Term → D.I → ℝ
  termReal t i = Emb.embedQ (Q.fromℚᵘ (coefficient t)) * norm (factorValue (vector t) i)

  sumReal : List Term → D.I → ℝ
  sumReal [] i = 0ℝ
  sumReal (t ∷ ts) i = termReal t i + sumReal ts i

  sumRead : ∀ ts i → A.eval (sumPoly ts i) zeta ≈C complex (sumReal ts i) 0ℝ
  sumRead [] i = ≈C-refl zeroC
  sumRead (t ∷ ts) i =
    ≈C-trans (A.evalAdd (P.scaleP (P.real (Q.fromℚᵘ (coefficient t))) (normPoly (vector t) i)) (sumPoly ts i) zeta)
      (≈C-trans (addCongruent
        (≈C-trans (A.evalScale (P.real (Q.fromℚᵘ (coefficient t))) (normPoly (vector t) i) zeta)
          (≈C-trans (mulCongruent (≈C-refl _) (actualNorm (vector t) i))
            (realMul _ _)))
        (sumRead ts i)) (realAdd _ _))

  -- Read the original native metric weight itself, not a replacement.
  weight : D.I → BishopComplex
  weight i = T.weightB zeta i

  positiveRead : ∀ c ts i →
    A.eval (positivePoly c ts i) zeta ≈C complex (realZ c + sumReal ts i) 0ℝ
  positiveRead c ts i =
    ≈C-trans (A.evalAdd (P.real (Read.qZ c) ∷ []) (sumPoly ts i) zeta)
      (≈C-trans (addCongruent (A.evalConstant (P.real (Read.qZ c)) zeta) (sumRead ts i))
        (realAdd _ _))

  gapRead : ∀ a b i →
    C.re (A.eval (gapPoly a b i) zeta) ≃ realZ a + realZ b * C.re (weight i)
  gapRead a b i = RP.≃-trans
    (C.reEquivalent (≈C-trans (A.evalAdd (P.real (Read.qZ a) ∷ []) (P.scaleP (P.real (Read.qZ b)) (D.weight i)) zeta)
      (addCongruent (A.evalConstant (P.real (Read.qZ a)) zeta) (A.evalScale (P.real (Read.qZ b)) (D.weight i) zeta))))
    (let open RP.ℝ-Solver in
      solve 3 (λ a b w → a ⊕ ((b ⊗ w) ⊖ (Κ 0ℚᵘ ⊗ Κ 0ℚᵘ)) ⊜ a ⊕ (b ⊗ w))
        RP.≃-refl (realZ a) (realZ b) (C.re (weight i)))

  -- The real arithmetic identities explicitly include a positive constant,
  -- so even the smallest spectral weight has a strict rational margin.
  lowerIdentity : ∀ i →
    realZ (-[1+ 299 ]) + realZ (+ 300) * C.re (weight i) ≃ realZ (+ 3) + sumReal lowerTerms i
  lowerIdentity i = RP.≃-trans (RP.≃-symm (gapRead (-[1+ 299 ]) (+ 300) i))
    (RP.≃-trans (C.reEquivalent (≈C-sym (M.certificate zeta _ _ _ N.root (lowerCertificate i))))
      (C.reEquivalent (positiveRead (+ 3) lowerTerms i)))

  upperIdentity : ∀ i →
    realZ (+ 582000) + realZ (-[1+ 58199 ]) * C.re (weight i) ≃ realZ (+ 582) + sumReal upperTerms i
  upperIdentity i = RP.≃-trans (RP.≃-symm (gapRead (+ 582000) (-[1+ 58199 ]) i))
    (RP.≃-trans (C.reEquivalent (≈C-sym (M.certificate zeta _ _ _ N.root (upperCertificate i))))
      (C.reEquivalent (positiveRead (+ 582) upperTerms i)))
