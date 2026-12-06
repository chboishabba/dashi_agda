module DASHI.Physics.Electromagnetism.CartanHyperfabricFaceProjectionExact where

-- Scalar additive proof of the source-fibre face correction.
-- The four scalar terms come from a common oriented face:
-- a = u_i e_ij, b = u_i G_ij e_jk, c = u_i e_ik, d = u_j e_jk.
-- A physical Cartan model supplies these terms and the linearity of u_i.
-- This theorem is not a dynamical Maxwell/Einstein equivalence.

open import Agda.Builtin.Equality using (_≡_)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans)
open import Relation.Binary.PropositionalEquality as Eq using ()
import DASHI.Physics.Electromagnetism.KaluzaKleinGaugeShiftExact as KK

module Face (S : Set) (G : KK.AdditiveGroup S) where
  open KK.AdditiveGroup G
  open Eq.≡-Reasoning

  infixl 6 _⊕_
  _⊕_ : S → S → S
  _⊕_ = plus

  projectedTorsion : S → S → S → S
  projectedTorsion a b c = (a ⊕ b) ⊕ neg c

  transportResidual : S → S → S
  transportResidual b d = d ⊕ neg b

  scalarCurvature : S → S → S → S
  scalarCurvature a c d = (a ⊕ d) ⊕ neg c

  faceTransportWeld : ∀ a b c d →
    projectedTorsion a b c ⊕ transportResidual b d ≡
    scalarCurvature a c d
  faceTransportWeld a b c d =
    begin
      (((a ⊕ b) ⊕ neg c) ⊕ (d ⊕ neg b))
    ≡⟨ cong (λ x → ((a ⊕ b) ⊕ neg c) ⊕ x) (comm d (neg b)) ⟩
      (((a ⊕ b) ⊕ neg c) ⊕ (neg b ⊕ d))
    ≡⟨ sym (assoc ((a ⊕ b) ⊕ neg c) (neg b) d) ⟩
      ((((a ⊕ b) ⊕ neg c) ⊕ neg b) ⊕ d)
    ≡⟨ cong (λ x → x ⊕ d) (assoc (a ⊕ b) (neg c) (neg b)) ⟩
      (((a ⊕ b) ⊕ (neg c ⊕ neg b)) ⊕ d)
    ≡⟨ cong (λ x → ((a ⊕ b) ⊕ x) ⊕ d) (comm (neg c) (neg b)) ⟩
      (((a ⊕ b) ⊕ (neg b ⊕ neg c)) ⊕ d)
    ≡⟨ cong (λ x → x ⊕ d) (sym (assoc (a ⊕ b) (neg b) (neg c))) ⟩
      ((((a ⊕ b) ⊕ neg b) ⊕ neg c) ⊕ d)
    ≡⟨ cong (λ x → (x ⊕ neg c) ⊕ d) (assoc a b (neg b)) ⟩
      (((a ⊕ (b ⊕ neg b)) ⊕ neg c) ⊕ d)
    ≡⟨ cong (λ x → ((a ⊕ x) ⊕ neg c) ⊕ d) (rightInverse b) ⟩
      (((a ⊕ zero) ⊕ neg c) ⊕ d)
    ≡⟨ cong (λ x → (x ⊕ neg c) ⊕ d) (rightUnit a) ⟩
      ((a ⊕ neg c) ⊕ d)
    ≡⟨ assoc a (neg c) d ⟩
      (a ⊕ (neg c ⊕ d))
    ≡⟨ cong (λ x → a ⊕ x) (comm (neg c) d) ⟩
      (a ⊕ (d ⊕ neg c))
    ≡⟨ sym (assoc a d (neg c)) ⟩
      ((a ⊕ d) ⊕ neg c)
    ∎
