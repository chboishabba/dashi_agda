module DASHI.Foundations.BishopPiNivenFiniteMeshExact where

-- Actual finite signed polynomial evaluation and finite mesh error.
-- Reuse original Bishop power quotients and their radius majorant.
-- Niven classical polynomial construction; source-written/kernel pending.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Integer.Base using (ℤ)
open import Data.Rational.Unnormalised using (0ℚᵘ; _/_)
import Real as R
open R using (ℝ; _≃_; _≤_; _+_; _-_; _*_; _⋆; ∣_∣)
import RealProperties as RP
import DASHI.Analysis.BishopPowerFirstOrderDifferenceFactorisationExact as Power
import DASHI.Analysis.BishopOriginalFiniteLogQuotientSecondOrderExact as Second
import DASHI.Analysis.BishopOriginalFiniteLogSecondQuotientPositiveExact as Positive
import DASHI.Analysis.BishopOriginalFiniteLogQuotientUniformModulusExact as Radius
import DASHI.Analysis.BishopOriginalFactorIncrementFiniteTelescopeExact as Walk
import DASHI.Foundations.BishopPiNivenFiniteCoefficientExact as Niven

embed : List ℤ → List ℝ
embed [] = []
embed (a ∷ cs) = ((a / 1) ⋆) ∷ embed cs

eval : Nat → List ℝ → ℝ → ℝ
eval k [] x = R.0ℝ
eval k (a ∷ cs) x = a * R.pow x k + eval (suc k) cs x

quotient : Nat → List ℝ → ℝ → ℝ → ℝ
quotient k [] x h = R.0ℝ
quotient k (a ∷ cs) x h =
  a * Power.powerDifferenceQuotient x h k + quotient (suc k) cs x h

second : Nat → List ℝ → ℝ → ℝ → ℝ
second k [] x h = R.0ℝ
second k (a ∷ cs) x h =
  a * Second.sourcePowerSecondQuotient x h k + second (suc k) cs x h

majorant : Nat → List ℝ → ℝ → ℝ
majorant k [] radius = R.0ℝ
majorant k (a ∷ cs) radius =
  ∣ a ∣ * Second.sourcePowerSecondQuotient radius R.0ℝ k +
    majorant (suc k) cs radius

factor : ∀ k cs x h → eval k cs (x + h) - eval k cs x ≃ h * quotient k cs x h
factor k [] x h = let open RP.ℝ-Solver in
  solve 1 (λ h → Κ 0ℚᵘ ⊖ Κ 0ℚᵘ ⊜ h ⊗ Κ 0ℚᵘ) RP.≃-refl h
factor k (a ∷ cs) x h =
  let y = R.pow (x + h) k
      p = R.pow x k
      v = eval (suc k) cs (x + h)
      w = eval (suc k) cs x
      q = Power.powerDifferenceQuotient x h k
      t = quotient (suc k) cs x h
      open RP.ℝ-Solver
  in RP.≃-trans
    (solve 5 (λ a y p v w → (a ⊗ y ⊕ v) ⊖ (a ⊗ p ⊕ w) ⊜
      a ⊗ (y ⊖ p) ⊕ (v ⊖ w)) RP.≃-refl a y p v w)
    (RP.≃-trans
      (RP.+-cong (RP.*-congˡ (Power.powerDifferenceFactorisation x h k))
        (factor (suc k) cs x h))
      (solve 4 (λ a h q t → a ⊗ (h ⊗ q) ⊕ h ⊗ t ⊜ h ⊗ (a ⊗ q ⊕ t))
        RP.≃-refl a h q t))

secondFactor : ∀ k cs x h → quotient k cs x h ≃
  quotient k cs x R.0ℝ + h * second k cs x h
secondFactor k [] x h = let open RP.ℝ-Solver in
  solve 1 (λ h → Κ 0ℚᵘ ⊜ Κ 0ℚᵘ ⊕ h ⊗ Κ 0ℚᵘ) RP.≃-refl h
secondFactor k (a ∷ cs) x h =
  let q = Power.powerDifferenceQuotient x R.0ℝ k
      s = Second.sourcePowerSecondQuotient x h k
      v = quotient (suc k) cs x R.0ℝ
      t = second (suc k) cs x h
      open RP.ℝ-Solver
  in RP.≃-trans
    (RP.+-cong (RP.*-congˡ (Second.originalPowerQuotientSecondOrder x h k))
      (secondFactor (suc k) cs x h))
    (solve 6 (λ a q h s v t → a ⊗ (q ⊕ h ⊗ s) ⊕ (v ⊕ h ⊗ t)
      ⊜ (a ⊗ q ⊕ v) ⊕ h ⊗ (a ⊗ s ⊕ t)) RP.≃-refl a q h s v t)

-- Division-free actual local remainder, including zero or negative h.
defect : ∀ k cs x h →
  (eval k cs (x + h) - eval k cs x) - h * quotient k cs x R.0ℝ
  ≃ (h * h) * second k cs x h
defect k cs x h =
  let d = eval k cs (x + h) - eval k cs x
      q = quotient k cs x R.0ℝ
      s = second k cs x h
      open RP.ℝ-Solver
  in RP.≃-trans
    (solve 3 (λ d h q → d ⊖ h ⊗ q ⊜ d ⊖ h ⊗ q) RP.≃-refl d h q)
    (RP.≃-trans
      (RP.+-cong (factor k cs x h) RP.≃-refl)
      (RP.≃-trans
        (RP.+-cong (RP.*-congˡ (secondFactor k cs x h)) RP.≃-refl)
        (solve 3 (λ h q s → h ⊗ (q ⊕ h ⊗ s) ⊖ h ⊗ q ⊜ (h ⊗ h) ⊗ s)
          RP.≃-refl h q s)))

secondBound : ∀ k cs x h radius →
  R.NonNegative x → R.NonNegative (x + h) → x ≤ radius → (x + h) ≤ radius →
  ∣ second k cs x h ∣ ≤ majorant k cs radius
secondBound k [] x h radius xn yn xr yr =
  RP.≤-reflexive (RP.nonNegx⇒∣x∣≃x RP.nonNeg0)
secondBound k (a ∷ cs) x h radius xn yn xr yr =
  let t = Second.sourcePowerSecondQuotient x h k
      tr = Second.sourcePowerSecondQuotient radius R.0ℝ k
      local : ∣ a * t ∣ ≤ ∣ a ∣ * tr
      local = RP.≤-respˡ-≃
        (RP.≃-trans (RP.∣x*y∣≃∣x∣*∣y∣ a t)
          (RP.*-cong RP.≃-refl (RP.nonNegx⇒∣x∣≃x
            (Positive.originalPowerSecondQuotientNonnegative x h xn yn k))))
        (RP.*-monoˡ-≤-nonNeg
          (Radius.sourcePowerSecondQuotientMonotone x h radius xn yn xr yr k)
          (RP.nonNeg∣x∣ a))
  in RP.≤-trans (RP.∣x+y∣≤∣x∣+∣y∣ (a * t) (second (suc k) cs x h))
    (RP.+-mono-≤ local (secondBound (suc k) cs x h radius xn yn xr yr))

localBound : ∀ k cs x h radius →
  R.NonNegative x → R.NonNegative (x + h) → x ≤ radius → (x + h) ≤ radius →
  ∣ (eval k cs (x + h) - eval k cs x) - h * quotient k cs x R.0ℝ ∣
    ≤ (∣ h ∣ * ∣ h ∣) * majorant k cs radius
localBound k cs x h radius xn yn xr yr =
  RP.≤-respˡ-≃
    (RP.≃-trans (RP.∣-∣-cong (defect k cs x h))
      (RP.≃-trans (RP.∣x*y∣≃∣x∣*∣y∣ (h * h) (second k cs x h))
        (RP.*-congʳ (RP.∣x*y∣≃∣x∣*∣y∣ h h))))
    (RP.*-monoˡ-≤-nonNeg (secondBound k cs x h radius xn yn xr yr)
      (RP.nonNegx,y⇒nonNegx*y (RP.nonNeg∣x∣ h) (RP.nonNeg∣x∣ h)))

sumSub : ∀ f g n → Walk.sumFinite f n - Walk.sumFinite g n ≃
  Walk.sumFinite (λ j → f j - g j) n
sumSub f g zero = let open RP.ℝ-Solver in
  solve 0 (Κ 0ℚᵘ ⊖ Κ 0ℚᵘ ⊜ Κ 0ℚᵘ) RP.≃-refl
sumSub f g (suc n) =
  let a = Walk.sumFinite f n
      b = Walk.sumFinite g n
      open RP.ℝ-Solver
  in RP.≃-trans
    (solve 4 (λ a b u v → (a ⊕ u) ⊖ (b ⊕ v) ⊜ (a ⊖ b) ⊕ (u ⊖ v))
      RP.≃-refl a b (f n) (g n))
    (RP.+-cong (sumSub f g n) RP.≃-refl)

sumLe : ∀ f g n → (∀ j → f j ≤ g j) → Walk.sumFinite f n ≤ Walk.sumFinite g n
sumLe f g zero le = RP.≤-refl
sumLe f g (suc n) le = RP.+-mono-≤ (sumLe f g n le) (le n)

-- A complete finite mesh endpoint budget. The mesh may be the original
-- clipped equal-step walk; no analytic integral is introduced.
meshBound : ∀ k cs start steps radius cells →
  (∀ j → R.NonNegative (Walk.finiteWalk start steps j)) →
  (∀ j → Walk.finiteWalk start steps j ≤ radius) →
  let v = Walk.finiteWalk start steps
      p = eval k cs
      linear = λ j → steps j * quotient k cs (v j) R.0ℝ
  in ∣ (p (v cells) - p start) - Walk.sumFinite linear cells ∣
    ≤ Walk.sumFinite (λ j → (∣ steps j ∣ * ∣ steps j ∣) * majorant k cs radius) cells
meshBound k cs start steps radius cells nn inside =
  let v = Walk.finiteWalk start steps
      p = eval k cs
      f = Walk.finiteIncrement p start steps
      g = λ j → steps j * quotient k cs (v j) R.0ℝ
      err = λ j → f j - g j
      budget = λ j → (∣ steps j ∣ * ∣ steps j ∣) * majorant k cs radius
  in RP.≤-respˡ-≃
    (RP.∣-∣-cong (RP.≃-trans
      (RP.+-cong (RP.≃-symm (Walk.finiteIncrementTelescopes p start steps cells)) RP.≃-refl)
      (sumSub f g cells)))
    (RP.≤-trans (Walk.sumFiniteAbsoluteTriangle err cells)
      (sumLe (λ j → ∣ err j ∣) budget cells
        (λ j → localBound k cs (v j) (steps j) radius (nn j) (nn (suc j))
          (inside j) (inside (suc j)))))

-- Literal scaled Niven f, and the finite coefficient solution F.
nivenCoefficients : Nat → Nat → Nat → List ℝ
nivenCoefficients a b n = embed (Niven.niven a b n)

take : Nat → (Nat → ℤ) → Nat → List ℤ
take zero f k = []
take (suc n) f k = f k ∷ take n f (suc k)

nivenAdjoint : Nat → Nat → Nat → List ℝ
nivenAdjoint a b n = embed (take (Niven.length (Niven.niven a b n)) (Niven.nivenF a b n) zero)
