module DASHI.Cognition.Teleodynamics.T5E8NativeBishopPolynomialGuardExact where

-- Johl Brown / DASHI, ChatGPT-assisted. Reuse native Bishop absolute
-- order and finite Horner contraction from the original Machin work.
-- Classical polynomial tail domination retains attribution.
-- Generic native receiver, not yet the full serialized-window bridge.
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Rational.Unnormalised using (0ℚᵘ; 1ℚᵘ; _/_)
import Data.Rational.Unnormalised.Properties as QP
open import Relation.Nullary.Decidable.Core using (toWitness)
import Real as R
import RealProperties as RP
import DASHI.Analysis.MurrayBishopSetoidBackend as Order
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopQuadraticOrderExact as Quadratic
open R using (ℝ; _≃_; _≤_; _<_; _+_; _*_; 0ℝ; 1ℝ; ∣_∣)

half : ℝ
half = R._⋆ (+ 1 / 2)

halfPositive : 0ℝ < half
halfPositive = RP.p<q⇒p⋆<q⋆ 0ℚᵘ (+ 1 / 2)
  (toWitness {a? = QP._<?_ 0ℚᵘ (+ 1 / 2)} _)

mulPositive : ∀ x y → 0ℝ < x → 0ℝ < y → 0ℝ < x * y
mulPositive x y xp yp = RP.posx⇒0<x
  (RP.posx,y⇒posx*y (RP.0<x⇒posx xp) (RP.0<x⇒posx yp))

addNN : ∀ x y → 0ℝ ≤ x → 0ℝ ≤ y → 0ℝ ≤ x + y
addNN x y xp yp = RP.≤-trans xp
  (RP.≤-respˡ-≃ (RP.+-identityʳ x) (RP.+-monoʳ-≤ x yp))

horner : ℝ → List ℝ → ℝ
horner t [] = 0ℝ
horner t (a ∷ p) = a + t * horner t p

budget : List ℝ → ℝ
budget [] = 0ℝ
budget (a ∷ p) = ∣ a ∣ + budget p

budgetNN : ∀ p → 0ℝ ≤ budget p
budgetNN [] = RP.≤-refl
budgetNN (a ∷ p) = addNN _ _ (RP.nonNegx⇒0≤x (RP.nonNeg∣x∣ a)) (budgetNN p)

module AtScale (t : ℝ) (tp : 0ℝ < t) (small : t ≤ 1ℝ) where
  tn : R.NonNegative t
  tn = RP.0≤x⇒nonNegx (RP.<⇒≤ tp)

  mulAbs : ∀ v b → ∣ v ∣ ≤ b → ∣ t * v ∣ ≤ t * b
  mulAbs v b vb = RP.≤-respˡ-≃
    (RP.≃-symm (RP.≃-trans (RP.∣x*y∣≃∣x∣*∣y∣ t v)
      (RP.*-cong (RP.nonNegx⇒∣x∣≃x tn) RP.≃-refl)))
    (RP.*-monoˡ-≤-nonNeg vb tn)

  contract : ∀ p → t * budget p ≤ budget p
  contract p = RP.≤-respʳ-≃ (RP.*-identityˡ (budget p))
    (RP.*-monoʳ-≤-nonNeg small (RP.0≤x⇒nonNegx (budgetNN p)))

  tailBound : ∀ p → ∣ horner t p ∣ ≤ budget p
  tailBound [] = RP.≤-respˡ-≃
    (RP.≃-symm (RP.nonNegx⇒∣x∣≃x (RP.0≤x⇒nonNegx RP.≤-refl))) RP.≤-refl
  tailBound (a ∷ p) =
    RP.≤-trans (RP.∣x+y∣≤∣x∣+∣y∣ a (t * horner t p))
      (RP.+-mono-≤ RP.≤-refl
        (RP.≤-trans (mulAbs (horner t p) (budget p) (tailBound p)) (contract p)))

  -- The whole tail, not sampled values, is dominated by its coefficient
  -- budget. A caller pays the exact native comparison t*budget <= a/2.
  leadingPositive : ∀ a p → 0ℝ < a → t * budget p ≤ half * a →
    0ℝ < horner t (a ∷ p)
  leadingPositive a p ap paid =
    let
      tailLower : R.- (t * budget p) ≤ t * horner t p
      tailLower = RP.≤-trans
        (RP.neg-mono-≤ (mulAbs (horner t p) (budget p) (tailBound p)))
        (Order.negativeAbsoluteBelow (t * horner t p))
      lower : R.- (half * a) ≤ t * horner t p
      lower = RP.≤-trans (RP.neg-mono-≤ paid) tailLower
      halfBelow : half * a ≤ horner t (a ∷ p)
      halfBelow = RP.≤-respˡ-≃
        (let open RP.ℝ-Solver in solve 1 (λ a → a ⊕ (⊝ (Κ (+ 1 / 2) ⊗ a)) ⊜ Κ (+ 1 / 2) ⊗ a) RP.≃-refl a)
        (RP.+-monoʳ-≤ a lower)
    in RP.<-≤-trans (mulPositive half a halfPositive ap) halfBelow

zeroPrefix : Nat → List ℝ → List ℝ
zeroPrefix zero p = p
zeroPrefix (suc k) p = 0ℝ ∷ zeroPrefix k p

-- Uniform guard for any actual Bishop scale in (0,epsilon]. The exact
-- algebraic certificate only needs the positive leading coefficient
-- and one tail budget inequality at epsilon.
guardPositive : ∀ k a p ε t → 0ℝ < a → 0ℝ < t → t ≤ ε → ε ≤ 1ℝ →
  ε * budget p ≤ half * a →
  0ℝ < horner t (zeroPrefix k (a ∷ p))
guardPositive zero a p ε t ap tp te es paid =
  AtScale.leadingPositive t tp (RP.≤-trans te es) a p ap
    (RP.≤-trans (RP.*-monoʳ-≤-nonNeg te (RP.0≤x⇒nonNegx (budgetNN p))) paid)
guardPositive (suc k) a p ε t ap tp te es paid =
  RP.<-respʳ-≃ (RP.≃-symm (RP.+-identityˡ (t * horner t (zeroPrefix k (a ∷ p)))))
    (mulPositive t (horner t (zeroPrefix k (a ∷ p))) tp
      (guardPositive k a p ε t ap tp te es paid))
