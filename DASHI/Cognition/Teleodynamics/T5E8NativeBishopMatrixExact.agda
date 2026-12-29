module DASHI.Cognition.Teleodynamics.T5E8NativeBishopMatrixExact where

-- Johl Brown / DASHI. Finite matrix composition on the original Bishop
-- setoid. All arithmetic is Cartesian; no new field or matrix axiom.
-- Source-written; kernel acceptance outstanding.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Integer using (+_)
open import Data.Rational.Unnormalised using (0ℚᵘ; 1ℚᵘ; _/_)
import Data.Fin.Base as Fin
import Data.Rational.Base as Q
import Real as R
import RealProperties as RP
import DASHI.Analysis.BishopSetoidComplexExact as C
import DASHI.Analysis.BishopRationalPolynomialEvaluationExact as A
import DASHI.Analysis.BishopMachinFiniteCompositionPolynomialExact as P
import DASHI.Analysis.BishopMachinRationalCayleyToOriginalComplexExact as Emb
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopMetricDataExact as D
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopCyclotomicModesExact as Modes
open C using (BishopComplex; complex; zeroC; oneC; _+C_; _*C_; _≈C_; ≈C-refl; ≈C-trans; ≈C-sym; addCongruent; mulCongruent)

addInterchange : ∀ w x y z → (w +C x) +C (y +C z) ≈C (w +C y) +C (x +C z)
addInterchange (complex a b) (complex c d) (complex e f) (complex g h) =
  let open RP.ℝ-Solver in C.complex-equivalent
    (solve 8 (λ a b c d e f g h → ((a ⊕ c) ⊕ (e ⊕ g)) ⊜ ((a ⊕ e) ⊕ (c ⊕ g))) RP.≃-refl a b c d e f g h)
    (solve 8 (λ a b c d e f g h → ((b ⊕ d) ⊕ (f ⊕ h)) ⊜ ((b ⊕ f) ⊕ (d ⊕ h))) RP.≃-refl a b c d e f g h)

distL : ∀ x y z → x *C (y +C z) ≈C x *C y +C x *C z
distL (complex a b) (complex c d) (complex e f) =
  let open RP.ℝ-Solver in C.complex-equivalent
    (solve 6 (λ a b c d e f → ((a ⊗ (c ⊕ e)) ⊖ (b ⊗ (d ⊕ f))) ⊜ (((a ⊗ c) ⊖ (b ⊗ d)) ⊕ ((a ⊗ e) ⊖ (b ⊗ f)))) RP.≃-refl a b c d e f)
    (solve 6 (λ a b c d e f → ((a ⊗ (d ⊕ f)) ⊕ (b ⊗ (c ⊕ e))) ⊜ (((a ⊗ d) ⊕ (b ⊗ c)) ⊕ ((a ⊗ f) ⊕ (b ⊗ e)))) RP.≃-refl a b c d e f)

distR : ∀ x y z → (x +C y) *C z ≈C x *C z +C y *C z
distR (complex a b) (complex c d) (complex e f) =
  let open RP.ℝ-Solver in C.complex-equivalent
    (solve 6 (λ a b c d e f → (((a ⊕ c) ⊗ e) ⊖ ((b ⊕ d) ⊗ f)) ⊜ (((a ⊗ e) ⊖ (b ⊗ f)) ⊕ ((c ⊗ e) ⊖ (d ⊗ f)))) RP.≃-refl a b c d e f)
    (solve 6 (λ a b c d e f → (((a ⊕ c) ⊗ f) ⊕ ((b ⊕ d) ⊗ e)) ⊜ (((a ⊗ f) ⊕ (b ⊗ e)) ⊕ ((c ⊗ f) ⊕ (d ⊗ e)))) RP.≃-refl a b c d e f)

sumN : ∀ n → (Fin.Fin n → BishopComplex) → BishopComplex
sumN zero f = zeroC
sumN (suc n) f = f Fin.zero +C sumN n (λ i → f (Fin.suc i))

sumCong : ∀ n {f g : Fin.Fin n → BishopComplex} →
  (∀ i → f i ≈C g i) → sumN n f ≈C sumN n g
sumCong zero eq = ≈C-refl zeroC
sumCong (suc n) eq = addCongruent (eq Fin.zero) (sumCong n (λ i → eq (Fin.suc i)))

sumAdd : ∀ n (f g : Fin.Fin n → BishopComplex) →
  sumN n (λ i → f i +C g i) ≈C sumN n f +C sumN n g
sumAdd zero f g = ≈C-sym (A.addZeroL zeroC)
sumAdd (suc n) f g =
  ≈C-trans (addCongruent (≈C-refl _) (sumAdd n (λ i → f (Fin.suc i)) (λ i → g (Fin.suc i))))
    (addInterchange (f Fin.zero) (g Fin.zero) (sumN n (λ i → f (Fin.suc i))) (sumN n (λ i → g (Fin.suc i))))

sumMulL : ∀ n a (f : Fin.Fin n → BishopComplex) →
  a *C sumN n f ≈C sumN n (λ i → a *C f i)
sumMulL zero a f = A.mulZeroR a
sumMulL (suc n) a f =
  ≈C-trans (distL a (f Fin.zero) (sumN n (λ i → f (Fin.suc i))))
    (addCongruent (≈C-refl _) (sumMulL n a (λ i → f (Fin.suc i))))

sumMulR : ∀ n a (f : Fin.Fin n → BishopComplex) →
  sumN n f *C a ≈C sumN n (λ i → f i *C a)
sumMulR zero a f = A.mulZeroL a
sumMulR (suc n) a f =
  ≈C-trans (distR (f Fin.zero) (sumN n (λ i → f (Fin.suc i))) a)
    (addCongruent (≈C-refl _) (sumMulR n a (λ i → f (Fin.suc i))))

sumZero : ∀ n → sumN n (λ _ → zeroC) ≈C zeroC
sumZero zero = ≈C-refl zeroC
sumZero (suc n) = ≈C-trans (addCongruent (≈C-refl zeroC) (sumZero n)) (A.addZeroL zeroC)

sumSwap : ∀ n m (f : Fin.Fin n → Fin.Fin m → BishopComplex) →
  sumN n (λ i → sumN m (f i)) ≈C sumN m (λ j → sumN n (λ i → f i j))
sumSwap zero m f = ≈C-sym (sumZero m)
sumSwap (suc n) m f =
  ≈C-trans (addCongruent (≈C-refl _) (sumSwap n m (λ i → f (Fin.suc i))))
    (≈C-sym (sumAdd m (f Fin.zero) (λ j → sumN n (λ i → f (Fin.suc i) j))))

Matrix : Set
Matrix = D.I → D.I → BishopComplex

Vector : Set
Vector = D.I → BishopComplex

act : Matrix → Vector → Vector
act a x i = sumN 8 (λ j → a i j *C x j)

mul : Matrix → Matrix → Matrix
mul a b i j = sumN 8 (λ k → a i k *C b k j)

compose : ∀ a b x i → act a (act b x) i ≈C act (mul a b) x i
compose a b x i =
  ≈C-trans (sumCong 8 (λ k → sumMulL 8 (a i k) (λ j → b k j *C x j)))
    (≈C-trans (sumCong 8 (λ k → sumCong 8 (λ j → ≈C-sym (A.mulAssoc (a i k) (b k j) (x j)))))
      (≈C-trans (sumSwap 8 8 (λ k j → (a i k *C b k j) *C x j))
        (sumCong 8 (λ j → ≈C-sym (sumMulR 8 (x j) (λ k → a i k *C b k j))))))

evaluate : BishopComplex → D.Matrix → Matrix
evaluate z a i j = A.eval (a i j) z

evalSum8 : ∀ z f → A.eval (D.sum8 f) z ≈C sumN 8 (λ i → A.eval (f i) z)
evalSum8 z f =
  ≈C-trans (A.evalAdd (f Fin.zero) (P.addP (f (Fin.suc Fin.zero)) (P.addP (f (Fin.suc (Fin.suc Fin.zero))) (P.addP (f (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (P.addP (f (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (P.addP (f (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (P.addP (f (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (P.addP (f (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))) ([])))))))) z)
      (addCongruent (≈C-refl _) (≈C-trans (A.evalAdd (f (Fin.suc Fin.zero)) (P.addP (f (Fin.suc (Fin.suc Fin.zero))) (P.addP (f (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (P.addP (f (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (P.addP (f (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (P.addP (f (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (P.addP (f (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))) ([]))))))) z)
      (addCongruent (≈C-refl _) (≈C-trans (A.evalAdd (f (Fin.suc (Fin.suc Fin.zero))) (P.addP (f (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (P.addP (f (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (P.addP (f (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (P.addP (f (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (P.addP (f (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))) ([])))))) z)
      (addCongruent (≈C-refl _) (≈C-trans (A.evalAdd (f (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (P.addP (f (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (P.addP (f (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (P.addP (f (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (P.addP (f (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))) ([]))))) z)
      (addCongruent (≈C-refl _) (≈C-trans (A.evalAdd (f (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (P.addP (f (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (P.addP (f (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (P.addP (f (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))) ([])))) z)
      (addCongruent (≈C-refl _) (≈C-trans (A.evalAdd (f (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (P.addP (f (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (P.addP (f (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))) ([]))) z)
      (addCongruent (≈C-refl _) (≈C-trans (A.evalAdd (f (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (P.addP (f (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))) ([])) z)
      (addCongruent (≈C-refl _) (≈C-trans (A.evalAdd (f (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))) ([]) z)
      (addCongruent (≈C-refl _) (≈C-refl zeroC))))))))))))))))

evalProduct : ∀ z a b i j → evaluate z (D.product a b) i j ≈C mul (evaluate z a) (evaluate z b) i j
evalProduct z a b i j =
  ≈C-trans (evalSum8 z (λ k → P.mulP (a i k) (b k j)))
    (sumCong 8 (λ k → A.evalMul (a i k) (b k j) z))

-- Read an exact polynomial divisibility certificate at a native root.
certificate : ∀ z p t q → A.eval Modes.phi30 z ≈C zeroC →
  p ≡ P.addP t (P.mulP q Modes.phi30) → A.eval p z ≈C A.eval t z
certificate z p t q root refl =
  ≈C-trans (A.evalAdd t (P.mulP q Modes.phi30) z)
    (≈C-trans (addCongruent (≈C-refl _) (≈C-trans (A.evalMul q Modes.phi30 z)
      (≈C-trans (mulCongruent (≈C-refl _) root) (A.mulZeroR _))))
      (A.addZeroR _))

leftEntry : ∀ z → A.eval Modes.phi30 z ≈C zeroC →
  ∀ i j → mul (evaluate z D.inverse15) (evaluate z D.forward) i j ≈C evaluate z D.leftTarget i j
leftEntry z root i j =
  ≈C-trans (≈C-sym (evalProduct z D.inverse15 D.forward i j))
    (certificate z _ _ _ root (D.leftCertificate i j))

rightEntry : ∀ z → A.eval Modes.phi30 z ≈C zeroC →
  ∀ i j → mul (evaluate z D.forward) (evaluate z D.inverse15) i j ≈C evaluate z D.rightTarget i j
rightEntry z root i j =
  ≈C-trans (≈C-sym (evalProduct z D.forward D.inverse15 i j))
    (certificate z _ _ _ root (D.rightCertificate i j))

metricEntry : ∀ z → A.eval Modes.phi30 z ≈C zeroC → ∀ i j →
  sumN 8 (λ k → (A.eval (D.weight k) z *C evaluate z D.forward k i) *C evaluate z D.conjugateForward k j)
  ≈C evaluate z D.metricTarget i j
metricEntry z root i j =
  ≈C-trans
    (≈C-sym (≈C-trans (evalSum8 z (λ k → P.mulP (P.mulP (D.weight k) (D.forward k i)) (D.conjugateForward k j)))
      (sumCong 8 (λ k → ≈C-trans (A.evalMul (P.mulP (D.weight k) (D.forward k i)) (D.conjugateForward k j) z)
        (mulCongruent (A.evalMul (D.weight k) (D.forward k i) z) (≈C-refl _))))))
    (certificate z _ _ _ root (D.metricCertificate i j))

fifteen inv15 : BishopComplex
fifteen = Emb.embedOriginalComplex (P.real (Q._/_ (+ 15) 1))
inv15 = Emb.embedOriginalComplex (P.real (Q._/_ (+ 1) 15))

unit15 : inv15 *C fifteen ≈C oneC
unit15 = ≈C-trans (≈C-sym (Emb.embedOriginalComplexMultiply
  (P.real (Q._/_ (+ 1) 15)) (P.real (Q._/_ (+ 15) 1))))
  (≈C-refl oneC)

targetAction : ∀ z x i → act (evaluate z D.leftTarget) x i ≈C fifteen *C x i
targetAction z x Fin.zero = ≈C-trans (addCongruent (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 15) 1)) z) (≈C-refl (x Fin.zero))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc Fin.zero)))) (A.mulZeroL (x (Fin.suc Fin.zero)))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc Fin.zero))))) (A.mulZeroL (x (Fin.suc (Fin.suc Fin.zero))))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (A.mulZeroL (x (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (A.mulZeroL (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))) (A.mulZeroL (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))) (A.mulZeroL (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))) (A.mulZeroL (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))) (≈C-refl zeroC)) (A.addZeroL (zeroC)))) (A.addZeroL (zeroC)))) (A.addZeroL (zeroC)))) (A.addZeroL (zeroC)))) (A.addZeroL (zeroC)))) (A.addZeroL (zeroC)))) (A.addZeroL (zeroC)))) (A.addZeroR (fifteen *C (x Fin.zero)))
targetAction z x (Fin.suc Fin.zero) = ≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x Fin.zero))) (A.mulZeroL (x Fin.zero))) (≈C-trans (addCongruent (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 15) 1)) z) (≈C-refl (x (Fin.suc Fin.zero)))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc Fin.zero))))) (A.mulZeroL (x (Fin.suc (Fin.suc Fin.zero))))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (A.mulZeroL (x (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (A.mulZeroL (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))) (A.mulZeroL (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))) (A.mulZeroL (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))) (A.mulZeroL (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))) (≈C-refl zeroC)) (A.addZeroL (zeroC)))) (A.addZeroL (zeroC)))) (A.addZeroL (zeroC)))) (A.addZeroL (zeroC)))) (A.addZeroL (zeroC)))) (A.addZeroL (zeroC)))) (A.addZeroR (fifteen *C (x (Fin.suc Fin.zero)))))) (A.addZeroL (fifteen *C (x (Fin.suc Fin.zero))))
targetAction z x (Fin.suc (Fin.suc Fin.zero)) = ≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x Fin.zero))) (A.mulZeroL (x Fin.zero))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc Fin.zero)))) (A.mulZeroL (x (Fin.suc Fin.zero)))) (≈C-trans (addCongruent (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 15) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc Fin.zero))))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (A.mulZeroL (x (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (A.mulZeroL (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))) (A.mulZeroL (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))) (A.mulZeroL (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))) (A.mulZeroL (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))) (≈C-refl zeroC)) (A.addZeroL (zeroC)))) (A.addZeroL (zeroC)))) (A.addZeroL (zeroC)))) (A.addZeroL (zeroC)))) (A.addZeroL (zeroC)))) (A.addZeroR (fifteen *C (x (Fin.suc (Fin.suc Fin.zero))))))) (A.addZeroL (fifteen *C (x (Fin.suc (Fin.suc Fin.zero))))))) (A.addZeroL (fifteen *C (x (Fin.suc (Fin.suc Fin.zero)))))
targetAction z x (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = ≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x Fin.zero))) (A.mulZeroL (x Fin.zero))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc Fin.zero)))) (A.mulZeroL (x (Fin.suc Fin.zero)))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc Fin.zero))))) (A.mulZeroL (x (Fin.suc (Fin.suc Fin.zero))))) (≈C-trans (addCongruent (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 15) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (A.mulZeroL (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))) (A.mulZeroL (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))) (A.mulZeroL (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))) (A.mulZeroL (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))) (≈C-refl zeroC)) (A.addZeroL (zeroC)))) (A.addZeroL (zeroC)))) (A.addZeroL (zeroC)))) (A.addZeroL (zeroC)))) (A.addZeroR (fifteen *C (x (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))) (A.addZeroL (fifteen *C (x (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))) (A.addZeroL (fifteen *C (x (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))) (A.addZeroL (fifteen *C (x (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))
targetAction z x (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = ≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x Fin.zero))) (A.mulZeroL (x Fin.zero))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc Fin.zero)))) (A.mulZeroL (x (Fin.suc Fin.zero)))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc Fin.zero))))) (A.mulZeroL (x (Fin.suc (Fin.suc Fin.zero))))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (A.mulZeroL (x (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (≈C-trans (addCongruent (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 15) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))) (A.mulZeroL (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))) (A.mulZeroL (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))) (A.mulZeroL (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))) (≈C-refl zeroC)) (A.addZeroL (zeroC)))) (A.addZeroL (zeroC)))) (A.addZeroL (zeroC)))) (A.addZeroR (fifteen *C (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))) (A.addZeroL (fifteen *C (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))) (A.addZeroL (fifteen *C (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))) (A.addZeroL (fifteen *C (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))) (A.addZeroL (fifteen *C (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))
targetAction z x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = ≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x Fin.zero))) (A.mulZeroL (x Fin.zero))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc Fin.zero)))) (A.mulZeroL (x (Fin.suc Fin.zero)))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc Fin.zero))))) (A.mulZeroL (x (Fin.suc (Fin.suc Fin.zero))))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (A.mulZeroL (x (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (A.mulZeroL (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (≈C-trans (addCongruent (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 15) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))) (A.mulZeroL (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))) (A.mulZeroL (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))) (≈C-refl zeroC)) (A.addZeroL (zeroC)))) (A.addZeroL (zeroC)))) (A.addZeroR (fifteen *C (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))) (A.addZeroL (fifteen *C (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))) (A.addZeroL (fifteen *C (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))) (A.addZeroL (fifteen *C (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))) (A.addZeroL (fifteen *C (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))) (A.addZeroL (fifteen *C (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))
targetAction z x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = ≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x Fin.zero))) (A.mulZeroL (x Fin.zero))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc Fin.zero)))) (A.mulZeroL (x (Fin.suc Fin.zero)))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc Fin.zero))))) (A.mulZeroL (x (Fin.suc (Fin.suc Fin.zero))))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (A.mulZeroL (x (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (A.mulZeroL (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))) (A.mulZeroL (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))) (≈C-trans (addCongruent (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 15) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))) (A.mulZeroL (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))) (≈C-refl zeroC)) (A.addZeroL (zeroC)))) (A.addZeroR (fifteen *C (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))))) (A.addZeroL (fifteen *C (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))))) (A.addZeroL (fifteen *C (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))))) (A.addZeroL (fifteen *C (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))))) (A.addZeroL (fifteen *C (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))))) (A.addZeroL (fifteen *C (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))))) (A.addZeroL (fifteen *C (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))
targetAction z x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = ≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x Fin.zero))) (A.mulZeroL (x Fin.zero))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc Fin.zero)))) (A.mulZeroL (x (Fin.suc Fin.zero)))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc Fin.zero))))) (A.mulZeroL (x (Fin.suc (Fin.suc Fin.zero))))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (A.mulZeroL (x (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (A.mulZeroL (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))) (A.mulZeroL (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))) (≈C-trans (addCongruent (≈C-trans (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 0) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))) (A.mulZeroL (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))) (≈C-trans (addCongruent (mulCongruent (A.evalConstant (P.real (Q._/_ (+ 15) 1)) z) (≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))) (≈C-refl zeroC)) (A.addZeroR (fifteen *C (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))))) (A.addZeroL (fifteen *C (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))))) (A.addZeroL (fifteen *C (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))))) (A.addZeroL (fifteen *C (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))))) (A.addZeroL (fifteen *C (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))))) (A.addZeroL (fifteen *C (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))))) (A.addZeroL (fifteen *C (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))))))) (A.addZeroL (fifteen *C (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))))

rightTargetSame : ∀ i j → D.rightTarget i j ≡ D.leftTarget i j
rightTargetSame Fin.zero Fin.zero = refl
rightTargetSame Fin.zero (Fin.suc Fin.zero) = refl
rightTargetSame Fin.zero (Fin.suc (Fin.suc Fin.zero)) = refl
rightTargetSame Fin.zero (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl
rightTargetSame Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = refl
rightTargetSame Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = refl
rightTargetSame Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = refl
rightTargetSame Fin.zero (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = refl
rightTargetSame (Fin.suc Fin.zero) Fin.zero = refl
rightTargetSame (Fin.suc Fin.zero) (Fin.suc Fin.zero) = refl
rightTargetSame (Fin.suc Fin.zero) (Fin.suc (Fin.suc Fin.zero)) = refl
rightTargetSame (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl
rightTargetSame (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = refl
rightTargetSame (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = refl
rightTargetSame (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = refl
rightTargetSame (Fin.suc Fin.zero) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = refl
rightTargetSame (Fin.suc (Fin.suc Fin.zero)) Fin.zero = refl
rightTargetSame (Fin.suc (Fin.suc Fin.zero)) (Fin.suc Fin.zero) = refl
rightTargetSame (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc Fin.zero)) = refl
rightTargetSame (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl
rightTargetSame (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = refl
rightTargetSame (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = refl
rightTargetSame (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = refl
rightTargetSame (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc Fin.zero))) Fin.zero = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc Fin.zero) = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc Fin.zero)) = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc Fin.zero))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) Fin.zero = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc Fin.zero) = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc Fin.zero)) = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) Fin.zero = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc Fin.zero) = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc Fin.zero)) = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) Fin.zero = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc Fin.zero) = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc Fin.zero)) = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) Fin.zero = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc Fin.zero) = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc Fin.zero)) = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = refl
rightTargetSame (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = refl

forwardMap : BishopComplex → Vector → Vector
forwardMap z = act (evaluate z D.forward)

inverseMap : BishopComplex → Vector → Vector
inverseMap z x i = inv15 *C act (evaluate z D.inverse15) x i

leftInverse : ∀ z → A.eval Modes.phi30 z ≈C zeroC → ∀ x i →
  inverseMap z (forwardMap z x) i ≈C x i
leftInverse z root x i =
  ≈C-trans (mulCongruent (≈C-refl inv15)
    (≈C-trans (compose (evaluate z D.inverse15) (evaluate z D.forward) x i)
      (≈C-trans (sumCong 8 (λ j → mulCongruent (leftEntry z root i j) (≈C-refl (x j))))
        (targetAction z x i))))
    (≈C-trans (≈C-sym (A.mulAssoc inv15 fifteen (x i)))
      (≈C-trans (mulCongruent unit15 (≈C-refl (x i))) (A.mulOneL (x i))))

scalarSwap : ∀ a b c → a *C (b *C c) ≈C b *C (a *C c)
scalarSwap a b c =
  ≈C-trans (≈C-sym (A.mulAssoc a b c))
    (≈C-trans (mulCongruent (A.mulComm a b) (≈C-refl c)) (A.mulAssoc b a c))

rightInverse : ∀ z → A.eval Modes.phi30 z ≈C zeroC → ∀ x i →
  forwardMap z (inverseMap z x) i ≈C x i
rightInverse z root x i =
  ≈C-trans (sumCong 8 (λ j → scalarSwap (evaluate z D.forward i j) inv15 (act (evaluate z D.inverse15) x j)))
    (≈C-trans (≈C-sym (sumMulL 8 inv15 (λ j → evaluate z D.forward i j *C act (evaluate z D.inverse15) x j)))
      (≈C-trans (mulCongruent (≈C-refl inv15)
        (≈C-trans (compose (evaluate z D.forward) (evaluate z D.inverse15) x i)
          (≈C-trans (sumCong 8 (λ j → mulCongruent
            (≈C-trans (rightEntry z root i j) (Modes.evalCong z (rightTargetSame i j))) (≈C-refl (x j))))
            (targetAction z x i))))
        (≈C-trans (≈C-sym (A.mulAssoc inv15 fifteen (x i)))
          (≈C-trans (mulCongruent unit15 (≈C-refl (x i))) (A.mulOneL (x i))))))
