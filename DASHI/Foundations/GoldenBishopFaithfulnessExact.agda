module DASHI.Foundations.GoldenBishopFaithfulnessExact where

-- Pinned vendor/bishop 582c6afcdf805d06730c8c0aa970f4a6e033b611:
-- RealProperties.p⋆≤q⋆⇒p≤q reflects order of constant rational
-- embeddings. Use both directions, not a new irrationality axiom.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Integer.Base as Z using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Rational.Unnormalised as Q using (ℚᵘ; _/_; *≡*)
import Data.Rational.Unnormalised.Properties as QP
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (cong₂; sym; trans)
import Real as B
import RealProperties as P
import DASHI.Foundations.BishopGoldenRatioCarrierExact as Phi
import DASHI.Foundations.GoldenBishopCoefficientEmbeddingExact as E
import DASHI.Foundations.GoldenIntegerNormDescentExact as N
import DASHI.Foundations.IcosahedralSO3RestrictionJ0To35Exact as G
import DASHI.Foundations.GoldenIcosahedralAxisActionExact as A

rationalFaithful : (p q : ℚᵘ) → B._≃_ (B._⋆ p) (B._⋆ q) → Q._≃_ p q
rationalFaithful p q eq = QP.≤-antisym
  (P.p⋆≤q⋆⇒p≤q p q (P.≤-reflexive eq))
  (P.p⋆≤q⋆⇒p≤q q p (P.≤-reflexive (P.≃-symm eq)))

integerFaithful : (a b : ℤ) → B._≃_ (E.intReal a) (E.intReal b) → a ≡ b
integerFaithful a b eq with rationalFaithful (E.intQ a) (E.intQ b) eq
... | *≡* p = trans (sym (ZP.*-identityʳ a)) (trans p (ZP.*-identityʳ b))

evalInteger : (a : ℤ) → B._≃_ (E.eval (G.phi-int a (+ 0))) (E.intReal a)
evalInteger a = P.≃-trans
  (P.+-cong P.≃-refl (P.*-zeroˡ Phi.bishopPhi))
  (P.+-identityʳ (E.intReal a))

evalZero : B._≃_ (E.eval G.phiZero) B.0ℝ
evalZero = evalInteger (+ 0)

evalNorm : (a b : ℤ) →
  B._≃_ (E.intReal (N.norm a b))
    (B._*_ (E.eval (G.phi-int a b)) (E.conjugateCoordinate (G.phi-int a b)))
evalNorm a b =
  P.≃-trans (P.≃-symm (evalInteger (N.norm a b)))
    (P.≃-trans (evalEq (sym (N.normProduct a b)))
      (E.evalMul (G.phi-int a b) (A.conjugate (G.phi-int a b))))
  where
    evalEq : ∀ {x y : G.PhiInt} → x ≡ y → B._≃_ (E.eval x) (E.eval y)
    evalEq refl = P.≃-refl

zeroReflect : (x : G.PhiInt) → B._≃_ (E.eval x) B.0ℝ → x ≡ G.phiZero
zeroReflect (G.phi-int a b) eq with N.integerNormZero a b
  (integerFaithful (N.norm a b) (+ 0)
    (P.≃-trans (evalNorm a b)
      (P.≃-trans (P.*-cong eq P.≃-refl) (P.*-zeroˡ (E.conjugateCoordinate (G.phi-int a b))))))
... | u , v = cong₂ G.phi-int u v

intNeg : (a : ℤ) → B._≃_ (E.intReal (Z.- a)) (B.- (E.intReal a))
intNeg a = P.≃-trans (P.⋆-cong (intQNeg a)) (P.⋆-distrib-neg (E.intQ a))
  where
    intQNeg : (a : ℤ) → Q._≃_ (E.intQ (Z.- a)) (Q.- E.intQ a)
    intQNeg a = *≡* refl

evalNeg : (x : G.PhiInt) → B._≃_ (E.eval (A.negP x)) (B.- (E.eval x))
evalNeg (G.phi-int a b) =
  P.≃-trans (P.+-cong (intNeg a) (P.*-cong (intNeg b) P.≃-refl))
    (let open P.ℝ-Solver in
      solve 3 (λ a b p → ((⊝ a) ⊕ ((⊝ b) ⊗ p)) ⊜ (⊝ (a ⊕ (b ⊗ p))))
        P.≃-refl (E.intReal a) (E.intReal b) Phi.bishopPhi)

evalDifferenceZero : (x y : G.PhiInt) → B._≃_ (E.eval x) (E.eval y) →
  B._≃_ (E.eval (A.addP x (A.negP y))) B.0ℝ
evalDifferenceZero x y eq =
  P.≃-trans (E.evalAdd x (A.negP y))
    (P.≃-trans (P.+-cong eq (evalNeg y))
      (P.+-inverseʳ (E.eval y)))

cancelInteger : (a b : ℤ) → a Z.+ (Z.- b) ≡ + 0 → a ≡ b
cancelInteger a b eq = trans
  (sym (ZP.+-identityʳ a))
  (trans (cong₂ Z._+_ refl (sym (ZP.+-inverseˡ b)))
    (trans (sym (ZP.+-assoc a (Z.- b) b))
      (trans (cong₂ Z._+_ eq refl) (ZP.+-identityˡ b))))

differenceReflect : (x y : G.PhiInt) → A.addP x (A.negP y) ≡ G.phiZero → x ≡ y
differenceReflect (G.phi-int a b) (G.phi-int c d) eq =
  cong₂ G.phi-int (cancelInteger a c (first eq)) (cancelInteger b d (second eq))
  where
    first : ∀ {a b c d : ℤ} → G.phi-int a b ≡ G.phi-int c d → a ≡ c
    first refl = refl
    second : ∀ {a b c d : ℤ} → G.phi-int a b ≡ G.phi-int c d → b ≡ d
    second refl = refl

faithful : (x y : G.PhiInt) → B._≃_ (E.eval x) (E.eval y) → x ≡ y
faithful x y eq = differenceReflect x y (zeroReflect _ (evalDifferenceZero x y eq))
