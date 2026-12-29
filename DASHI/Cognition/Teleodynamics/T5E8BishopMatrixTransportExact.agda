module DASHI.Cognition.Teleodynamics.T5E8BishopMatrixTransportExact where

-- Johl Brown / DASHI, ChatGPT-assisted. Consume the parallel reduced
-- polynomial certificates and original Bishop arithmetic; classical
-- cyclotomic trace geometry and Elser--Sloane retain attribution.
-- Source-written; kernel and normalization acceptance outstanding.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Integer.Base using (+_)
open import Data.Rational.Unnormalised using (0ℚᵘ; 1ℚᵘ; _/_)
import Data.Fin.Base as Fin
import Real as R
import RealProperties as RP
import DASHI.Analysis.BishopSetoidComplexExact as C
import DASHI.Analysis.BishopRationalPolynomialEvaluationExact as A
import DASHI.Analysis.BishopMachinFiniteCompositionPolynomialExact as P
import DASHI.Mathematics.Algebra.CayleyDicksonRationalComplexQuaternionExact as Q
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopCyclotomicModesExact as M
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopMetricDataExact as D
import DASHI.Physics.YangMills.YangMillsSubmissionBishopCutsetExact as Round11
open C using (BishopComplex; complex; _≈C_; _+C_; _*C_; zeroC; oneC; powC; ≈C-trans; ≈C-sym; ≈C-refl; addCongruent; mulCongruent)
open D using (I)

indices : List I
indices = Fin.zero ∷ (Fin.suc Fin.zero) ∷ (Fin.suc (Fin.suc Fin.zero)) ∷ (Fin.suc (Fin.suc (Fin.suc Fin.zero))) ∷ (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) ∷ (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) ∷ (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) ∷ (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) ∷ []

sumL : List I → (I → BishopComplex) → BishopComplex
sumL [] f = zeroC
sumL (i ∷ is) f = f i +C sumL is f

polySumL : List I → (I → P.Poly) → P.Poly
polySumL [] f = []
polySumL (i ∷ is) f = P.addP (f i) (polySumL is f)

evalSumL : ∀ is f z → A.eval (polySumL is f) z ≈C sumL is (λ i → A.eval (f i) z)
evalSumL [] f z = ≈C-refl zeroC
evalSumL (i ∷ is) f z = ≈C-trans (A.evalAdd (f i) (polySumL is f) z)
  (addCongruent (≈C-refl (A.eval (f i) z)) (evalSumL is f z))

sum8 : (I → BishopComplex) → BishopComplex
sum8 = sumL indices

evalSum8 : ∀ f z → A.eval (D.sum8 f) z ≈C sum8 (λ i → A.eval (f i) z)
evalSum8 f z = evalSumL indices f z

sumCong : ∀ is f g → (∀ i → f i ≈C g i) → sumL is f ≈C sumL is g
sumCong [] f g p = ≈C-refl zeroC
sumCong (i ∷ is) f g p = addCongruent (p i) (sumCong is f g p)

addAssoc : ∀ a b c → (a +C b) +C c ≈C a +C (b +C c)
addAssoc (complex a b) (complex c d) (complex e f) = C.complex-equivalent
  (RP.+-assoc a c e) (RP.+-assoc b d f)

sumInterchange : ∀ a b c d → (a +C b) +C (c +C d) ≈C (a +C c) +C (b +C d)
sumInterchange (complex a b) (complex c d) (complex e f) (complex g h) =
  let open RP.ℝ-Solver in C.complex-equivalent
    (solve 4 (λ a c e g → (a ⊕ c) ⊕ (e ⊕ g) ⊜ (a ⊕ e) ⊕ (c ⊕ g)) RP.≃-refl a c e g)
    (solve 4 (λ b d f h → (b ⊕ d) ⊕ (f ⊕ h) ⊜ (b ⊕ f) ⊕ (d ⊕ h)) RP.≃-refl b d f h)

distributeL : ∀ a b c → a *C (b +C c) ≈C (a *C b) +C (a *C c)
distributeL (complex a b) (complex c d) (complex e f) =
  let open RP.ℝ-Solver in C.complex-equivalent
    (solve 6 (λ a b c d e f → (a ⊗ (c ⊕ e)) ⊖ (b ⊗ (d ⊕ f))
      ⊜ ((a ⊗ c) ⊖ (b ⊗ d)) ⊕ ((a ⊗ e) ⊖ (b ⊗ f))) RP.≃-refl a b c d e f)
    (solve 6 (λ a b c d e f → (a ⊗ (d ⊕ f)) ⊕ (b ⊗ (c ⊕ e))
      ⊜ ((a ⊗ d) ⊕ (b ⊗ c)) ⊕ ((a ⊗ f) ⊕ (b ⊗ e))) RP.≃-refl a b c d e f)

distributeR : ∀ a b c → (a +C b) *C c ≈C (a *C c) +C (b *C c)
distributeR a b c = ≈C-trans (A.mulComm (a +C b) c)
  (≈C-trans (distributeL c a b) (addCongruent (A.mulComm c a) (A.mulComm c b)))

sumAdd : ∀ is f g → sumL is (λ i → f i +C g i) ≈C sumL is f +C sumL is g
sumAdd [] f g = ≈C-sym (A.addZeroL zeroC)
sumAdd (i ∷ is) f g = ≈C-trans
  (addCongruent (≈C-refl (f i +C g i)) (sumAdd is f g))
  (sumInterchange (f i) (g i) (sumL is f) (sumL is g))

sumZero : ∀ is → sumL is (λ _ → zeroC) ≈C zeroC
sumZero [] = ≈C-refl zeroC
sumZero (i ∷ is) = ≈C-trans (A.addZeroL (sumL is (λ _ → zeroC))) (sumZero is)

sumScaleL : ∀ is a f → a *C sumL is f ≈C sumL is (λ i → a *C f i)
sumScaleL [] a f = A.mulZeroR a
sumScaleL (i ∷ is) a f = ≈C-trans (distributeL a (f i) (sumL is f))
  (addCongruent (≈C-refl (a *C f i)) (sumScaleL is a f))

sumScaleR : ∀ is f a → sumL is f *C a ≈C sumL is (λ i → f i *C a)
sumScaleR [] f a = A.mulZeroL a
sumScaleR (i ∷ is) f a = ≈C-trans (distributeR (f i) (sumL is f) a)
  (addCongruent (≈C-refl (f i *C a)) (sumScaleR is f a))

sumSwap : ∀ is js f → sumL is (λ i → sumL js (f i)) ≈C sumL js (λ j → sumL is (λ i → f i j))
sumSwap [] js f = ≈C-sym (sumZero js)
sumSwap (i ∷ is) js f =
  ≈C-trans (addCongruent (≈C-refl (sumL js (f i))) (sumSwap is js f))
    (≈C-sym (sumAdd js (f i) (λ j → sumL is (λ k → f k j))))

Matrix : Set
Matrix = I → I → BishopComplex

Vector : Set
Vector = I → BishopComplex

readMatrix : BishopComplex → D.Matrix → Matrix
readMatrix z a i j = A.eval (a i j) z

multiply : Matrix → Matrix → Matrix
multiply a b i j = sum8 (λ k → a i k *C b k j)

apply : Matrix → Vector → Vector
apply a x i = sum8 (λ j → a i j *C x j)

applyProduct : ∀ a b x i → apply a (apply b x) i ≈C apply (multiply a b) x i
applyProduct a b x i =
  ≈C-trans
    (sumCong indices _ _ (λ j → sumScaleL indices (a i j) (λ k → b j k *C x k)))
    (≈C-trans (sumSwap indices indices (λ j k → a i j *C (b j k *C x k)))
      (sumCong indices _ _ (λ k → ≈C-trans
        (sumCong indices _ _ (λ j → ≈C-sym (A.mulAssoc (a i j) (b j k) (x k))))
        (≈C-sym (sumScaleR indices (λ j → a i j *C b j k) (x k))))))

productRead : ∀ z a b i j → A.eval (D.product a b i j) z ≈C multiply (readMatrix z a) (readMatrix z b) i j
productRead z a b i j =
  ≈C-trans (evalSum8 (λ k → P.mulP (a i k) (b k j)) z)
    (sumCong indices _ _ (λ k → A.evalMul (a i k) (b k j) z))

momentRead : ∀ z a w b i j → A.eval (D.moment a w b i j) z ≈C
  sum8 (λ k → (A.eval (w k) z *C A.eval (a k i) z) *C A.eval (b k j) z)
momentRead z a w b i j = ≈C-trans (evalSum8 (λ k → P.mulP (P.mulP (w k) (a k i)) (b k j)) z)
  (sumCong indices _ _ (λ k → ≈C-trans (A.evalMul (P.mulP (w k) (a k i)) (b k j) z)
    (mulCongruent (A.evalMul (w k) (a k i) z) (≈C-refl (A.eval (b k j) z)))))

reduceCertificate : ∀ z p target quotient →
  A.eval M.phi30 z ≈C zeroC →
  p ≡ P.addP target (P.mulP quotient M.phi30) →
  A.eval p z ≈C A.eval target z
reduceCertificate z p target quotient root eq =
  ≈C-trans (M.evalCong z eq)
    (≈C-trans (A.evalAdd target (P.mulP quotient M.phi30) z)
      (≈C-trans (addCongruent (≈C-refl (A.eval target z))
        (≈C-trans (A.evalMul quotient M.phi30 z)
          (≈C-trans (mulCongruent (≈C-refl (A.eval quotient z)) root)
            (A.mulZeroR (A.eval quotient z)))))
        (A.addZeroR (A.eval target z))))

leftEntries : ∀ z → A.eval M.phi30 z ≈C zeroC → ∀ i j →
  multiply (readMatrix z D.inverse15) (readMatrix z D.forward) i j ≈C A.eval (D.leftTarget i j) z
leftEntries z root i j = ≈C-trans (≈C-sym (productRead z D.inverse15 D.forward i j))
  (reduceCertificate z _ _ _ root (D.leftCertificate i j))

rightEntries : ∀ z → A.eval M.phi30 z ≈C zeroC → ∀ i j →
  multiply (readMatrix z D.forward) (readMatrix z D.inverse15) i j ≈C A.eval (D.rightTarget i j) z
rightEntries z root i j = ≈C-trans (≈C-sym (productRead z D.forward D.inverse15 i j))
  (reduceCertificate z _ _ _ root (D.rightCertificate i j))

metricEntries : ∀ z → A.eval M.phi30 z ≈C zeroC → ∀ i j →
  sum8 (λ k → (A.eval (D.weight k) z *C A.eval (D.forward k i) z) *C A.eval (D.conjugateForward k j) z)
    ≈C A.eval (D.metricTarget i j) z
metricEntries z root i j = ≈C-trans (≈C-sym (momentRead z D.forward D.weight D.conjugateForward i j))
  (reduceCertificate z _ _ _ root (D.metricCertificate i j))

-- Literal finite matrix composition, before dividing by 15.
leftScaled : ∀ z → A.eval M.phi30 z ≈C zeroC → ∀ x i →
  apply (readMatrix z D.inverse15) (apply (readMatrix z D.forward) x) i ≈C apply (readMatrix z D.leftTarget) x i
leftScaled z root x i = ≈C-trans (applyProduct (readMatrix z D.inverse15) (readMatrix z D.forward) x i)
  (sumCong indices _ _ (λ j → mulCongruent (leftEntries z root i j) (≈C-refl (x j))))

rightScaled : ∀ z → A.eval M.phi30 z ≈C zeroC → ∀ x i →
  apply (readMatrix z D.forward) (apply (readMatrix z D.inverse15) x) i ≈C apply (readMatrix z D.rightTarget) x i
rightScaled z root x i = ≈C-trans (applyProduct (readMatrix z D.forward) (readMatrix z D.inverse15) x i)
  (sumCong indices _ _ (λ j → mulCongruent (rightEntries z root i j) (≈C-refl (x j))))

module Native (inputs : Round11.BishopCutset) where
  module Phase = M.Native inputs
  zeta : BishopComplex
  zeta = Phase.Phase.zeta

  root : A.eval M.phi30 zeta ≈C zeroC
  root = M.rootPhi30 zeta Phase.Phase.halfOrder Phase.apart3 Phase.apart5

  forward = apply (readMatrix zeta D.forward)
  inverse15 = apply (readMatrix zeta D.inverse15)

  actualLeft = leftScaled zeta root
  actualRight = rightScaled zeta root
  actualMetric = metricEntries zeta root
