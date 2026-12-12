module DASHI.Foundations.GoldenBishopCoefficientEmbeddingExact where

-- Evaluate the original Z[phi] carrier in the already-existing Bishop
-- golden real. This pays the same-object algebraic embedding law;
-- faithfulness/apartness and window boundedness are separate theorems.
open import Data.Integer.Base as Z using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Rational.Unnormalised as Q using (ℚᵘ; _/_; *≡*)
open import Relation.Binary.PropositionalEquality using (cong₂; sym; trans)
import Real as B
import RealProperties as P
import DASHI.Foundations.BishopGoldenRatioCarrierExact as Phi
import DASHI.Foundations.IcosahedralSO3RestrictionJ0To35Exact as G
import DASHI.Foundations.GoldenIcosahedralAxisActionExact as A

intQ : ℤ → ℚᵘ
intQ a = a / 1

intReal : ℤ → B.ℝ
intReal a = B._⋆ (intQ a)

intQAdd : (a b : ℤ) → Q._≃_ (intQ (a Z.+ b)) (intQ a Q.+ intQ b)
intQAdd a b = *≡*
  (trans (ZP.*-identityʳ (a Z.+ b))
    (trans (cong₂ Z._+_ (sym (ZP.*-identityʳ a)) (sym (ZP.*-identityʳ b)))
      (sym (ZP.*-identityʳ ((a Z.* + 1) Z.+ (b Z.* + 1))))))

intQMul : (a b : ℤ) → Q._≃_ (intQ (a Z.* b)) (intQ a Q.* intQ b)
intQMul a b = *≡*
  (trans (ZP.*-identityʳ (a Z.* b)) (sym (ZP.*-identityʳ (a Z.* b))))

intAdd : (a b : ℤ) → B._≃_ (intReal (a Z.+ b)) (B._+_ (intReal a) (intReal b))
intAdd a b = P.≃-trans (P.⋆-cong (intQAdd a b)) (P.⋆-distrib-+ (intQ a) (intQ b))

intMul : (a b : ℤ) → B._≃_ (intReal (a Z.* b)) (B._*_ (intReal a) (intReal b))
intMul a b = P.≃-trans (P.⋆-cong (intQMul a b)) (P.⋆-distrib-* (intQ a) (intQ b))

eval : G.PhiInt → B.ℝ
eval (G.phi-int a b) = B._+_ (intReal a) (B._*_ (intReal b) Phi.bishopPhi)

evalAdd : (x y : G.PhiInt) →
  B._≃_ (eval (A.addP x y)) (B._+_ (eval x) (eval y))
evalAdd (G.phi-int a b) (G.phi-int c d) =
  P.≃-trans (P.+-cong (intAdd a c) (P.*-cong (intAdd b d) P.≃-refl))
    (let open P.ℝ-Solver in
      solve 5 (λ a b c d p →
        ((a ⊕ c) ⊕ ((b ⊕ d) ⊗ p)) ⊜ ((a ⊕ (b ⊗ p)) ⊕ (c ⊕ (d ⊗ p))))
        P.≃-refl (intReal a) (intReal b) (intReal c) (intReal d) Phi.bishopPhi)

evalMul : (x y : G.PhiInt) →
  B._≃_ (eval (A.mulP x y)) (B._*_ (eval x) (eval y))
evalMul (G.phi-int a b) (G.phi-int c d) =
  let
    ar = intReal a
    br = intReal b
    cr = intReal c
    dr = intReal d
    p = Phi.bishopPhi
    constant = P.≃-trans (intAdd (a Z.* c) (b Z.* d))
      (P.+-cong (intMul a c) (intMul b d))
    coefficient = P.≃-trans (intAdd ((a Z.* d) Z.+ (b Z.* c)) (b Z.* d))
      (P.+-cong
        (P.≃-trans (intAdd (a Z.* d) (b Z.* c))
          (P.+-cong (intMul a d) (intMul b c)))
        (intMul b d))
  in P.≃-trans (P.+-cong constant (P.*-cong coefficient P.≃-refl))
    (P.≃-trans
      (let open P.ℝ-Solver in
        solve 5 (λ a b c d p →
          (((a ⊗ c) ⊕ (b ⊗ d)) ⊕ (((a ⊗ d) ⊕ (b ⊗ c) ⊕ (b ⊗ d)) ⊗ p))
          ⊜ (((a ⊗ c) ⊕ (((a ⊗ d) ⊕ (b ⊗ c)) ⊗ p))
            ⊕ ((b ⊗ d) ⊗ (p ⊕ Κ (+ 1 / 1)))))
          P.≃-refl ar br cr dr p)
      (P.≃-trans
        (P.+-cong P.≃-refl (P.*-cong P.≃-refl (P.≃-symm Phi.bishopPhiMinimalPolynomial)))
        (let open P.ℝ-Solver in
          solve 5 (λ a b c d p →
            (((a ⊗ c) ⊕ (((a ⊗ d) ⊕ (b ⊗ c)) ⊗ p)) ⊕ ((b ⊗ d) ⊗ (p ⊗ p)))
            ⊜ ((a ⊕ (b ⊗ p)) ⊗ (c ⊕ (d ⊗ p))))
            P.≃-refl ar br cr dr p)))

-- The actual physical and internal golden coefficients share the
-- same real carrier, rather than postulating a second real embedding.
conjugateCoordinate : G.PhiInt → B.ℝ
conjugateCoordinate p = eval (A.conjugate p)

-- Remaining: show that this homomorphism is faithful using the
-- irrationality/apartness of phi (norm a²+ab-b²), then use the original
-- zonotope facet support and Bishop Archimedean escape. No numerical
-- sqrt(5) approximation or postulated real equality is inserted here.
