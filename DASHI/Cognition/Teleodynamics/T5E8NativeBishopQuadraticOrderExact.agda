module DASHI.Cognition.Teleodynamics.T5E8NativeBishopQuadraticOrderExact where

-- Johl Brown / DASHI, ChatGPT-assisted. Consume the ORIGINAL canonical
-- Bishop sqrt(5), rational embedding and nonnegative-square reflection.
-- This provides a witness-based native order receiver, not an oracle
-- for arbitrary Bishop-real equality. Classical quadratic arithmetic
-- retains attribution. Source-written; kernel acceptance outstanding.
open import Data.Rational.Unnormalised as Q using (ℚᵘ; 0ℚᵘ; _/_; _+_; _*_; _≤_; _<_)
open import Data.Integer.Base using (+_)
import Real as R
import RealProperties as RP
import DASHI.Foundations.BishopGoldenRatioCarrierExact as Phi
import DASHI.Foundations.BishopNatSquareRootNonnegativeExact as RootNN
import DASHI.Foundations.BishopNonnegativeSquareReflectionExact as Square
open R using (ℝ)

embed : ℚᵘ → ℝ
embed = R._⋆

fiveQ : ℚᵘ
fiveQ = + 5 / 1

rootNN : R.NonNegative Phi.sqrtFive
rootNN = RootNN.canonicalFloorSquareRootNonnegative 5

embedNN : ∀ q → 0ℚᵘ Q.≤ q → R.NonNegative (embed q)
embedNN q p = RP.0≤x⇒nonNegx (RP.p≤q⇒p⋆≤q⋆ 0ℚᵘ q p)

embedSquare : ∀ q → R._≃_ (R._*_ (embed q) (embed q)) (embed (q Q.* q))
embedSquare q = RP.≃-symm (RP.⋆-distrib-* q q)

-- Rational square witnesses bracket the actual Bishop square root.
sqrtLower : ∀ q → 0ℚᵘ Q.≤ q → (q Q.* q) Q.≤ fiveQ →
  R._≤_ (embed q) Phi.sqrtFive
sqrtLower q nn sq =
  Square.squareReflectsOnNonnegative (embedNN q nn) rootNN
    (RP.≤-respˡ-≃ (RP.≃-symm (embedSquare q))
      (RP.≤-respʳ-≃ (RP.≃-symm Phi.sqrtFiveSquaresToFive)
        (RP.p≤q⇒p⋆≤q⋆ (q Q.* q) fiveQ sq)))

sqrtUpper : ∀ q → 0ℚᵘ Q.≤ q → fiveQ Q.≤ (q Q.* q) →
  R._≤_ Phi.sqrtFive (embed q)
sqrtUpper q nn sq =
  Square.squareReflectsOnNonnegative rootNN (embedNN q nn)
    (RP.≤-respˡ-≃ (RP.≃-symm Phi.sqrtFiveSquaresToFive)
      (RP.≤-respʳ-≃ (RP.≃-symm (embedSquare q))
        (RP.p≤q⇒p⋆≤q⋆ fiveQ (q Q.* q) sq)))

-- Positive and negative coefficient branches share the same exact
-- radical interval. For a negative coefficient use its nonnegative
-- magnitude and subtraction; no multiplication-order reversal axiom.
plusRadical minusRadical : ℚᵘ → ℚᵘ → ℝ
plusRadical a b = R._+_ (embed a) (R._*_ (embed b) Phi.sqrtFive)
minusRadical a b = R._-_ (embed a) (R._*_ (embed b) Phi.sqrtFive)

plusRead : ∀ a b q → R._≃_ (embed (a Q.+ (b Q.* q)))
  (R._+_ (embed a) (R._*_ (embed b) (embed q)))
plusRead a b q = RP.≃-trans (RP.⋆-distrib-+ a (b Q.* q))
  (RP.+-cong RP.≃-refl (RP.⋆-distrib-* b q))

minusRead : ∀ a b q → R._≃_
  (R._-_ (embed a) (embed (b Q.* q)))
  (R._-_ (embed a) (R._*_ (embed b) (embed q)))
minusRead a b q = RP.+-cong RP.≃-refl (RP.-‿cong (RP.⋆-distrib-* b q))

plusLower : ∀ a b l → 0ℚᵘ Q.≤ b → 0ℚᵘ Q.≤ l → (l Q.* l) Q.≤ fiveQ →
  R._≤_ (embed (a Q.+ (b Q.* l))) (plusRadical a b)
plusLower a b l bn ln ls =
  RP.≤-respˡ-≃ (RP.≃-symm (plusRead a b l))
    (RP.+-monoʳ-≤ (embed a)
      (RP.*-monoˡ-≤-nonNeg (sqrtLower l ln ls) (embedNN b bn)))

minusLower : ∀ a b u → 0ℚᵘ Q.≤ b → 0ℚᵘ Q.≤ u → fiveQ Q.≤ (u Q.* u) →
  R._≤_ (R._-_ (embed a) (embed (b Q.* u))) (minusRadical a b)
minusLower a b u bn un us =
  RP.≤-respˡ-≃ (RP.≃-symm (minusRead a b u))
    (RP.+-monoʳ-≤ (embed a)
      (RP.neg-mono-≤ (RP.*-monoˡ-≤-nonNeg (sqrtUpper u un us) (embedNN b bn))))

-- Strict rational endpoint witnesses imply strict native sign.
plusPositive : ∀ a b l → 0ℚᵘ Q.≤ b → 0ℚᵘ Q.≤ l → (l Q.* l) Q.≤ fiveQ →
  0ℚᵘ Q.< (a Q.+ (b Q.* l)) → R._<_ R.0ℝ (plusRadical a b)
plusPositive a b l bn ln ls pos =
  RP.<-≤-trans (RP.p<q⇒p⋆<q⋆ 0ℚᵘ (a Q.+ (b Q.* l)) pos)
    (plusLower a b l bn ln ls)

-- A strictly positive rational gap a - b*u supplies native apartness.
minusPositive : ∀ a b u → 0ℚᵘ Q.≤ b → 0ℚᵘ Q.≤ u → fiveQ Q.≤ (u Q.* u) →
  (b Q.* u) Q.< a → R._<_ R.0ℝ (minusRadical a b)
minusPositive a b u bn un us pos =
  RP.<-≤-trans
    (RP.x<y⇒0<y-x (embed (b Q.* u)) (embed a) (RP.p<q⇒p⋆<q⋆ (b Q.* u) a pos))
    (minusLower a b u bn un us)

-- The canonical native radical is 2*phi_B-1, not a chosen square-root
-- sign. This is the scalar readback used by the golden projector.
goldenRadical : R._≃_ (R._-_ (R._+_ Phi.bishopPhi Phi.bishopPhi) Phi.one) Phi.sqrtFive
goldenRadical =
  let open RP.ℝ-Solver in
  solve 1 (λ s → (((Κ (+ 1 / 2) ⊗ (Κ (+ 1 / 1) ⊕ s)) ⊕
    (Κ (+ 1 / 2) ⊗ (Κ (+ 1 / 1) ⊕ s))) ⊖ Κ (+ 1 / 1)) ⊜ s)
    RP.≃-refl Phi.sqrtFive
