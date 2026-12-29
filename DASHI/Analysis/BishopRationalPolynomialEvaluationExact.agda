module DASHI.Analysis.BishopRationalPolynomialEvaluationExact where

-- Johl Brown / DASHI: evaluate the existing finite rational complex
-- polynomial operations into the original Bishop complex setoid.
-- The classical Horner and complex ring laws are retained as prior art.
-- No analytic series or new field introduced. Source-written.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Rational.Unnormalised using (0ℚᵘ; 1ℚᵘ)
open import Data.Sum.Base using (inj₂)
import Real as R
import RealProperties as RP
import DASHI.Analysis.BishopSetoidComplexExact as C
import DASHI.Analysis.BishopMachinFiniteCompositionPolynomialExact as P
import DASHI.Analysis.BishopMachinRationalCayleyToOriginalComplexExact as Emb
import DASHI.Analysis.BishopNonzeroMultiplicationCancellationExact as Cancel
import DASHI.Analysis.BishopComplexNonzeroFromComponentExact as Nonzero
import DASHI.Moonshine.AbelBishopOriginalComplexCarrierWeldExact as Weld
import DASHI.Mathematics.Algebra.CayleyDicksonRationalComplexQuaternionExact as Q
open C using (BishopComplex; complex; zeroC; oneC; _+C_; _-C_; _*C_; _≈C_; powC)
open C using (≈C-trans; ≈C-sym; ≈C-refl; addCongruent; mulCongruent)

addZeroL : ∀ x → zeroC +C x ≈C x
addZeroL (complex a b) =
  let open RP.ℝ-Solver in C.complex-equivalent
    (solve 2 (λ a b → (Κ 0ℚᵘ ⊕ a) ⊜ a) RP.≃-refl a b)
    (solve 2 (λ a b → (Κ 0ℚᵘ ⊕ b) ⊜ b) RP.≃-refl a b)

addZeroR : ∀ x → x +C zeroC ≈C x
addZeroR (complex a b) =
  let open RP.ℝ-Solver in C.complex-equivalent
    (solve 2 (λ a b → (a ⊕ Κ 0ℚᵘ) ⊜ a) RP.≃-refl a b)
    (solve 2 (λ a b → (b ⊕ Κ 0ℚᵘ) ⊜ b) RP.≃-refl a b)

mulZeroL : ∀ x → zeroC *C x ≈C zeroC
mulZeroL (complex a b) =
  let open RP.ℝ-Solver in C.complex-equivalent
    (solve 2 (λ a b → ((Κ 0ℚᵘ ⊗ a) ⊖ (Κ 0ℚᵘ ⊗ b)) ⊜ Κ 0ℚᵘ) RP.≃-refl a b)
    (solve 2 (λ a b → ((Κ 0ℚᵘ ⊗ b) ⊕ (Κ 0ℚᵘ ⊗ a)) ⊜ Κ 0ℚᵘ) RP.≃-refl a b)

mulZeroR : ∀ x → x *C zeroC ≈C zeroC
mulZeroR (complex a b) =
  let open RP.ℝ-Solver in C.complex-equivalent
    (solve 2 (λ a b → ((a ⊗ Κ 0ℚᵘ) ⊖ (b ⊗ Κ 0ℚᵘ)) ⊜ Κ 0ℚᵘ) RP.≃-refl a b)
    (solve 2 (λ a b → ((a ⊗ Κ 0ℚᵘ) ⊕ (b ⊗ Κ 0ℚᵘ)) ⊜ Κ 0ℚᵘ) RP.≃-refl a b)

mulOneL : ∀ x → oneC *C x ≈C x
mulOneL (complex a b) =
  let open RP.ℝ-Solver in C.complex-equivalent
    (solve 2 (λ a b → ((Κ 1ℚᵘ ⊗ a) ⊖ (Κ 0ℚᵘ ⊗ b)) ⊜ a) RP.≃-refl a b)
    (solve 2 (λ a b → ((Κ 1ℚᵘ ⊗ b) ⊕ (Κ 0ℚᵘ ⊗ a)) ⊜ b) RP.≃-refl a b)

mulOneR : ∀ x → x *C oneC ≈C x
mulOneR (complex a b) =
  let open RP.ℝ-Solver in C.complex-equivalent
    (solve 2 (λ a b → ((a ⊗ Κ 1ℚᵘ) ⊖ (b ⊗ Κ 0ℚᵘ)) ⊜ a) RP.≃-refl a b)
    (solve 2 (λ a b → ((a ⊗ Κ 0ℚᵘ) ⊕ (b ⊗ Κ 1ℚᵘ)) ⊜ b) RP.≃-refl a b)

addNegOne : ∀ x → x +C C.negC x ≈C zeroC
addNegOne (complex a b) =
  let open RP.ℝ-Solver in C.complex-equivalent
    (solve 2 (λ a b → (a ⊕ (⊝ a)) ⊜ Κ 0ℚᵘ) RP.≃-refl a b)
    (solve 2 (λ a b → (b ⊕ (⊝ b)) ⊜ Κ 0ℚᵘ) RP.≃-refl a b)

negOnePlusOne : ∀ x → C.negC x +C x ≈C zeroC
negOnePlusOne (complex a b) =
  let open RP.ℝ-Solver in C.complex-equivalent
    (solve 2 (λ a b → ((⊝ a) ⊕ a) ⊜ Κ 0ℚᵘ) RP.≃-refl a b)
    (solve 2 (λ a b → ((⊝ b) ⊕ b) ⊜ Κ 0ℚᵘ) RP.≃-refl a b)

mulAssoc : ∀ x y z → (x *C y) *C z ≈C x *C (y *C z)
mulAssoc (complex a b) (complex c d) (complex e f) =
  let open RP.ℝ-Solver in C.complex-equivalent
    (solve 6 (λ a b c d e f → ((((a ⊗ c) ⊖ (b ⊗ d)) ⊗ e) ⊖ (((a ⊗ d) ⊕ (b ⊗ c)) ⊗ f)) ⊜ ((a ⊗ ((c ⊗ e) ⊖ (d ⊗ f))) ⊖ (b ⊗ ((c ⊗ f) ⊕ (d ⊗ e))))) RP.≃-refl a b c d e f)
    (solve 6 (λ a b c d e f → ((((a ⊗ c) ⊖ (b ⊗ d)) ⊗ f) ⊕ (((a ⊗ d) ⊕ (b ⊗ c)) ⊗ e)) ⊜ ((a ⊗ ((c ⊗ f) ⊕ (d ⊗ e))) ⊕ (b ⊗ ((c ⊗ e) ⊖ (d ⊗ f))))) RP.≃-refl a b c d e f)

mulComm : ∀ x y → x *C y ≈C y *C x
mulComm (complex a b) (complex c d) =
  let open RP.ℝ-Solver in C.complex-equivalent
    (solve 4 (λ a b c d → ((a ⊗ c) ⊖ (b ⊗ d)) ⊜ ((c ⊗ a) ⊖ (d ⊗ b))) RP.≃-refl a b c d)
    (solve 4 (λ a b c d → ((a ⊗ d) ⊕ (b ⊗ c)) ⊜ ((c ⊗ b) ⊕ (d ⊗ a))) RP.≃-refl a b c d)

hornerAdd : ∀ a b x u v → ((a +C b) +C (x *C (u +C v))) ≈C ((a +C (x *C u)) +C (b +C (x *C v)))
hornerAdd (complex a b) (complex c d) (complex e f) (complex g h) (complex i j) =
  let open RP.ℝ-Solver in C.complex-equivalent
    (solve 10 (λ a b c d e f g h i j → ((a ⊕ c) ⊕ ((e ⊗ (g ⊕ i)) ⊖ (f ⊗ (h ⊕ j)))) ⊜ ((a ⊕ ((e ⊗ g) ⊖ (f ⊗ h))) ⊕ (c ⊕ ((e ⊗ i) ⊖ (f ⊗ j))))) RP.≃-refl a b c d e f g h i j)
    (solve 10 (λ a b c d e f g h i j → ((b ⊕ d) ⊕ ((e ⊗ (h ⊕ j)) ⊕ (f ⊗ (g ⊕ i)))) ⊜ ((b ⊕ ((e ⊗ h) ⊕ (f ⊗ g))) ⊕ (d ⊕ ((e ⊗ j) ⊕ (f ⊗ i))))) RP.≃-refl a b c d e f g h i j)

hornerScale : ∀ a b x u → ((a *C b) +C (x *C (a *C u))) ≈C (a *C (b +C (x *C u)))
hornerScale (complex a b) (complex c d) (complex e f) (complex g h) =
  let open RP.ℝ-Solver in C.complex-equivalent
    (solve 8 (λ a b c d e f g h → (((a ⊗ c) ⊖ (b ⊗ d)) ⊕ ((e ⊗ ((a ⊗ g) ⊖ (b ⊗ h))) ⊖ (f ⊗ ((a ⊗ h) ⊕ (b ⊗ g))))) ⊜ ((a ⊗ (c ⊕ ((e ⊗ g) ⊖ (f ⊗ h)))) ⊖ (b ⊗ (d ⊕ ((e ⊗ h) ⊕ (f ⊗ g)))))) RP.≃-refl a b c d e f g h)
    (solve 8 (λ a b c d e f g h → (((a ⊗ d) ⊕ (b ⊗ c)) ⊕ ((e ⊗ ((a ⊗ h) ⊕ (b ⊗ g))) ⊕ (f ⊗ ((a ⊗ g) ⊖ (b ⊗ h))))) ⊜ ((a ⊗ (d ⊕ ((e ⊗ h) ⊕ (f ⊗ g)))) ⊕ (b ⊗ (c ⊕ ((e ⊗ g) ⊖ (f ⊗ h)))))) RP.≃-refl a b c d e f g h)

hornerMul : ∀ a x u v → ((a *C v) +C (zeroC +C (x *C (u *C v)))) ≈C ((a +C (x *C u)) *C v)
hornerMul (complex a b) (complex c d) (complex e f) (complex g h) =
  let open RP.ℝ-Solver in C.complex-equivalent
    (solve 8 (λ a b c d e f g h → (((a ⊗ g) ⊖ (b ⊗ h)) ⊕ (Κ 0ℚᵘ ⊕ ((c ⊗ ((e ⊗ g) ⊖ (f ⊗ h))) ⊖ (d ⊗ ((e ⊗ h) ⊕ (f ⊗ g)))))) ⊜ (((a ⊕ ((c ⊗ e) ⊖ (d ⊗ f))) ⊗ g) ⊖ ((b ⊕ ((c ⊗ f) ⊕ (d ⊗ e))) ⊗ h))) RP.≃-refl a b c d e f g h)
    (solve 8 (λ a b c d e f g h → (((a ⊗ h) ⊕ (b ⊗ g)) ⊕ (Κ 0ℚᵘ ⊕ ((c ⊗ ((e ⊗ h) ⊕ (f ⊗ g))) ⊕ (d ⊗ ((e ⊗ g) ⊖ (f ⊗ h)))))) ⊜ (((a ⊕ ((c ⊗ e) ⊖ (d ⊗ f))) ⊗ h) ⊕ ((b ⊕ ((c ⊗ f) ⊕ (d ⊗ e))) ⊗ g))) RP.≃-refl a b c d e f g h)

eval : P.Poly → BishopComplex → BishopComplex
eval [] z = zeroC
eval (a ∷ p) z = Emb.embedOriginalComplex a +C (z *C eval p z)

evalAdd : ∀ p q z → eval (P.addP p q) z ≈C eval p z +C eval q z
evalAdd [] q z = ≈C-sym (addZeroL (eval q z))
evalAdd (a ∷ p) [] z = ≈C-sym (addZeroR (eval (a ∷ p) z))
evalAdd (a ∷ p) (b ∷ q) z =
  ≈C-trans
    (addCongruent (Emb.embedOriginalComplexAdd a b)
      (mulCongruent (≈C-refl z) (evalAdd p q z)))
    (hornerAdd (Emb.embedOriginalComplex a) (Emb.embedOriginalComplex b) z (eval p z) (eval q z))

evalScale : ∀ a p z → eval (P.scaleP a p) z ≈C Emb.embedOriginalComplex a *C eval p z
evalScale a [] z = ≈C-sym (mulZeroR (Emb.embedOriginalComplex a))
evalScale a (b ∷ p) z =
  ≈C-trans
    (addCongruent (Emb.embedOriginalComplexMultiply a b)
      (mulCongruent (≈C-refl z) (evalScale a p z)))
    (hornerScale (Emb.embedOriginalComplex a) (Emb.embedOriginalComplex b) z (eval p z))

evalMul : ∀ p q z → eval (P.mulP p q) z ≈C eval p z *C eval q z
evalMul [] q z = ≈C-sym (mulZeroL (eval q z))
evalMul (a ∷ p) q z =
  ≈C-trans (evalAdd (P.scaleP a q) (Q.zeroC ∷ P.mulP p q) z)
    (≈C-trans
      (addCongruent (evalScale a q z)
        (addCongruent (≈C-refl zeroC) (mulCongruent (≈C-refl z) (evalMul p q z))))
      (hornerMul (Emb.embedOriginalComplex a) z (eval p z) (eval q z)))

evalConstant : ∀ a z → eval (a ∷ []) z ≈C Emb.embedOriginalComplex a
evalConstant a z = ≈C-trans
  (addCongruent (≈C-refl (Emb.embedOriginalComplex a)) (mulZeroR z))
  (addZeroR (Emb.embedOriginalComplex a))

evalMonomial : ∀ n a z → eval (P.monomial n a) z ≈C powC z n *C Emb.embedOriginalComplex a
evalMonomial zero a z = ≈C-trans (evalConstant a z) (≈C-sym (mulOneL (Emb.embedOriginalComplex a)))
evalMonomial (suc n) a z =
  ≈C-trans (addZeroL (z *C eval (P.monomial n a) z))
    (≈C-trans (mulCongruent (≈C-refl z) (evalMonomial n a z))
      (≈C-sym (mulAssoc z (powC z n) (Emb.embedOriginalComplex a))))

powerAdd : ∀ z m n → powC z (m + n) ≈C powC z m *C powC z n
powerAdd z zero n = ≈C-sym (mulOneL (powC z n))
powerAdd z (suc m) n =
  ≈C-trans (mulCongruent (≈C-refl z) (powerAdd z m n))
    (≈C-sym (mulAssoc z (powC z m) (powC z n)))

powerMul : ∀ z m n → powC (powC z m) n ≈C powC z (n * m)
powerMul z m zero = ≈C-refl oneC
powerMul z m (suc n) =
  ≈C-trans (mulCongruent (≈C-refl (powC z m)) (powerMul z m n))
    (≈C-sym (powerAdd z m (n * m)))

-- Reuse existing constructive complex norm apartness and real
-- cancellation. No classical excluded middle or zero-divisor axiom.
cancelImaginaryApart : ∀ a b → R._≄0 (C.im a) → a *C b ≈C zeroC → b ≈C zeroC
cancelImaginaryApart (complex a b) (complex c d) apart eq =
  let
    norm = R._+_ (R._*_ a a) (R._*_ b b)
    normApart = inj₂ (Nonzero.normSquarePositiveFromImagApart {z = Weld.toSeries (complex a b)} apart)
    er = C.reEquivalent eq
    ei = C.imEquivalent eq
    open RP.ℝ-Solver
    realZero = RP.≃-trans
      (solve 4 (λ a b c d → ((a ⊗ a) ⊕ (b ⊗ b)) ⊗ c
        ⊜ (a ⊗ ((a ⊗ c) ⊖ (b ⊗ d))) ⊕ (b ⊗ ((a ⊗ d) ⊕ (b ⊗ c)))) RP.≃-refl a b c d)
      (RP.≃-trans (RP.+-cong (RP.*-cong RP.≃-refl er) (RP.*-cong RP.≃-refl ei))
        (solve 2 (λ a b → (a ⊗ Κ 0ℚᵘ) ⊕ (b ⊗ Κ 0ℚᵘ) ⊜ Κ 0ℚᵘ) RP.≃-refl a b))
    imagZero = RP.≃-trans
      (solve 4 (λ a b c d → ((a ⊗ a) ⊕ (b ⊗ b)) ⊗ d
        ⊜ (a ⊗ ((a ⊗ d) ⊕ (b ⊗ c))) ⊖ (b ⊗ ((a ⊗ c) ⊖ (b ⊗ d)))) RP.≃-refl a b c d)
      (RP.≃-trans (RP.+-cong (RP.*-cong RP.≃-refl ei) (RP.-‿cong (RP.*-cong RP.≃-refl er)))
        (solve 2 (λ a b → (a ⊗ Κ 0ℚᵘ) ⊖ (b ⊗ Κ 0ℚᵘ) ⊜ Κ 0ℚᵘ) RP.≃-refl a b))
  in C.complex-equivalent
    (Cancel.nonzeroLeftFactorCancellationToZero norm c normApart realZero)
    (Cancel.nonzeroLeftFactorCancellationToZero norm d normApart imagZero)
