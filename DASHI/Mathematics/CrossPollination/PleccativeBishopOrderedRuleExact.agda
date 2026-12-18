module DASHI.Mathematics.CrossPollination.PleccativeBishopOrderedRuleExact where

-- JMD/DASHI: six weak-order chambers of the original Bishop absolute
-- observer; conditional on supplied order evidence, not decidable order.
-- Uses the original half coefficient and constructive real setoid.
-- Source-written; kernel replay pending.

open import Data.Product using (_,_)
open import Data.Rational.Unnormalised using (0ℚᵘ)
import Real as R
import RealProperties as RP
import DASHI.Mathematics.CrossPollination.LoewnerBishopDirectionalObserverExact as D
import DASHI.Moonshine.AbelBishopLogQuadraticHalfCoefficientExact as Half

absNonneg : ∀ x → R._≤_ R.0ℝ x → R._≃_ (R.∣ x ∣) x
absNonneg x h = RP.nonNegx⇒∣x∣≃x (RP.0≤x⇒nonNegx h)

absDiffPos : ∀ a b → R._≤_ b a →
  R._≃_ (R.∣ R._-_ a b ∣) (R._-_ a b)
absDiffPos a b h = absNonneg (R._-_ a b) (RP.x≤y⇒0≤y-x h)

absDiffNeg : ∀ a b → R._≤_ a b →
  R._≃_ (R.∣ R._-_ a b ∣) (R._-_ b a)
absDiffNeg a b h =
  RP.≃-trans
    (RP.∣-∣-cong
      (let open RP.ℝ-Solver in
       solve 2 (λ x y → (x ⊖ y) ⊜ ⊝ (y ⊖ x)) RP.≃-refl a b))
    (RP.≃-trans RP.∣-x∣≃∣x∣ (absDiffPos b a h))

absNonpos : ∀ x → R._≤_ x R.0ℝ → R._≃_ (R.∣ x ∣) (R.- x)
absNonpos x h =
  RP.≃-trans
    (RP.∣-∣-cong
      (let open RP.ℝ-Solver in
       solve 1 (λ y → y ⊜ y ⊖ Κ 0ℚᵘ) RP.≃-refl x))
    (RP.≃-trans (absDiffNeg x R.0ℝ h)
      (let open RP.ℝ-Solver in
       solve 1 (λ y → Κ 0ℚᵘ ⊖ y ⊜ ⊝ y) RP.≃-refl x))

replaceAbs : ∀ a b d e →
  R._≃_ (R.∣ R._-_ a b ∣) d → R._≃_ (R.∣ b ∣) e →
  R._≃_ (D.scalar a b) (R._*_ Half.bishopHalf (R._-_ (R._+_ a d) e))
replaceAbs a b d e hd he = RP.*-cong RP.≃-refl
  (RP.+-cong (RP.+-cong RP.≃-refl hd) (RP.-‿cong he))

chamber-ab0 : ∀ a b → R._≤_ a b → R._≤_ b R.0ℝ → D._≈_ (D.observe (a , b)) (b , b)
chamber-ab0 a b ab bz =
  RP.≃-trans
    (replaceAbs a b (R._-_ b a) (R.- b)
      (absDiffNeg a b ab) (absNonpos b bz))
    (let open RP.ℝ-Solver in
     solve 2 (λ x y → (Κ Half.halfRational ⊗ ((x ⊕ (y ⊖ x)) ⊖ (⊝ y))) ⊜ (y))
       RP.≃-refl a b)
  ,
  RP.≃-trans
    (replaceAbs b a (R._-_ b a) (R.- a)
      (absDiffPos b a ab) (absNonpos a (RP.≤-trans ab bz)))
    (let open RP.ℝ-Solver in
     solve 2 (λ x y → (Κ Half.halfRational ⊗ ((y ⊕ (y ⊖ x)) ⊖ (⊝ x))) ⊜ (y))
       RP.≃-refl a b)

chamber-ba0 : ∀ a b → R._≤_ b a → R._≤_ a R.0ℝ → D._≈_ (D.observe (a , b)) (a , a)
chamber-ba0 a b ba az =
  RP.≃-trans
    (replaceAbs a b (R._-_ a b) (R.- b)
      (absDiffPos a b ba) (absNonpos b (RP.≤-trans ba az)))
    (let open RP.ℝ-Solver in
     solve 2 (λ x y → (Κ Half.halfRational ⊗ ((x ⊕ (x ⊖ y)) ⊖ (⊝ y))) ⊜ (x))
       RP.≃-refl a b)
  ,
  RP.≃-trans
    (replaceAbs b a (R._-_ a b) (R.- a)
      (absDiffNeg b a ba) (absNonpos a az))
    (let open RP.ℝ-Solver in
     solve 2 (λ x y → (Κ Half.halfRational ⊗ ((y ⊕ (x ⊖ y)) ⊖ (⊝ x))) ⊜ (x))
       RP.≃-refl a b)

chamber-a0b : ∀ a b → R._≤_ a R.0ℝ → R._≤_ R.0ℝ b → D._≈_ (D.observe (a , b)) (R.0ℝ , b)
chamber-a0b a b az zb =
  RP.≃-trans
    (replaceAbs a b (R._-_ b a) b
      (absDiffNeg a b (RP.≤-trans az zb)) (absNonneg b zb))
    (let open RP.ℝ-Solver in
     solve 2 (λ x y → (Κ Half.halfRational ⊗ ((x ⊕ (y ⊖ x)) ⊖ y)) ⊜ (Κ 0ℚᵘ))
       RP.≃-refl a b)
  ,
  RP.≃-trans
    (replaceAbs b a (R._-_ b a) (R.- a)
      (absDiffPos b a (RP.≤-trans az zb)) (absNonpos a az))
    (let open RP.ℝ-Solver in
     solve 2 (λ x y → (Κ Half.halfRational ⊗ ((y ⊕ (y ⊖ x)) ⊖ (⊝ x))) ⊜ (y))
       RP.≃-refl a b)

chamber-b0a : ∀ a b → R._≤_ b R.0ℝ → R._≤_ R.0ℝ a → D._≈_ (D.observe (a , b)) (a , R.0ℝ)
chamber-b0a a b bz za =
  RP.≃-trans
    (replaceAbs a b (R._-_ a b) (R.- b)
      (absDiffPos a b (RP.≤-trans bz za)) (absNonpos b bz))
    (let open RP.ℝ-Solver in
     solve 2 (λ x y → (Κ Half.halfRational ⊗ ((x ⊕ (x ⊖ y)) ⊖ (⊝ y))) ⊜ (x))
       RP.≃-refl a b)
  ,
  RP.≃-trans
    (replaceAbs b a (R._-_ a b) a
      (absDiffNeg b a (RP.≤-trans bz za)) (absNonneg a za))
    (let open RP.ℝ-Solver in
     solve 2 (λ x y → (Κ Half.halfRational ⊗ ((y ⊕ (x ⊖ y)) ⊖ x)) ⊜ (Κ 0ℚᵘ))
       RP.≃-refl a b)

chamber-0ab : ∀ a b → R._≤_ R.0ℝ a → R._≤_ a b → D._≈_ (D.observe (a , b)) (R.0ℝ , R._-_ b a)
chamber-0ab a b za ab =
  RP.≃-trans
    (replaceAbs a b (R._-_ b a) b
      (absDiffNeg a b ab) (absNonneg b (RP.≤-trans za ab)))
    (let open RP.ℝ-Solver in
     solve 2 (λ x y → (Κ Half.halfRational ⊗ ((x ⊕ (y ⊖ x)) ⊖ y)) ⊜ (Κ 0ℚᵘ))
       RP.≃-refl a b)
  ,
  RP.≃-trans
    (replaceAbs b a (R._-_ b a) a
      (absDiffPos b a ab) (absNonneg a za))
    (let open RP.ℝ-Solver in
     solve 2 (λ x y → (Κ Half.halfRational ⊗ ((y ⊕ (y ⊖ x)) ⊖ x)) ⊜ (y ⊖ x))
       RP.≃-refl a b)

chamber-0ba : ∀ a b → R._≤_ R.0ℝ b → R._≤_ b a → D._≈_ (D.observe (a , b)) (R._-_ a b , R.0ℝ)
chamber-0ba a b zb ba =
  RP.≃-trans
    (replaceAbs a b (R._-_ a b) b
      (absDiffPos a b ba) (absNonneg b zb))
    (let open RP.ℝ-Solver in
     solve 2 (λ x y → (Κ Half.halfRational ⊗ ((x ⊕ (x ⊖ y)) ⊖ y)) ⊜ (x ⊖ y))
       RP.≃-refl a b)
  ,
  RP.≃-trans
    (replaceAbs b a (R._-_ a b) a
      (absDiffNeg b a ba) (absNonneg a (RP.≤-trans zb ba)))
    (let open RP.ℝ-Solver in
     solve 2 (λ x y → (Κ Half.halfRational ⊗ ((y ⊕ (x ⊖ y)) ⊖ x)) ⊜ (Κ 0ℚᵘ))
       RP.≃-refl a b)

