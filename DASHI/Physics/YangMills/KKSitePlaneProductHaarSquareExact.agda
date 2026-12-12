module DASHI.Physics.YangMills.KKSitePlaneProductHaarSquareExact where

-- Finite conditional square calculation for the actual site-plane
-- strategy. The product integral is the original one-link Haar
-- recursion. No physical measure or exponential factorization is
-- asserted by this module: the literal regrouping must identify the
-- source with this expression.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym; subst)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Sum using (inj₁; inj₂)
open import DASHI.Foundations.RealAnalysisAxioms using
  (ℝ; 0ℝ; _*ℝ_; _/ℝ_; _≤ℝ_; _<ℝ_; -ℝ_; *-assoc; *-comm;
   mulNonnegative; divℝ-nonnegative; ≤ℝ-total; negℝ-order; negℝ-mul-neg)
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as H
import DASHI.Physics.YangMills.YMClayFiniteProductHaarOrderedAlgebraExact as O
import DASHI.Physics.Closure.NSPeriodicCanonicalRealAuthorities as Real

module _ {Link : Set} {b p : Nat}
  (source : H.OneLinkProductHaar Link) (ordered : O.OneLinkOrderedHaarAlgebra source) where

  Boundary : Set
  Boundary = Vec Link b

  Half : Set
  Half = Vec Link p

  boundaryIntegral : (Boundary → ℝ) → ℝ
  boundaryIntegral = H.productIntegral source

  halfIntegral : (Half → ℝ) → ℝ
  halfIntegral = H.productIntegral source

  amplitude : (Boundary → Half → ℝ) → Boundary → ℝ
  amplitude f a = halfIntegral (f a)

  separated : (Boundary → ℝ) → (Boundary → Half → ℝ) → ℝ
  separated w f = boundaryIntegral (λ a → halfIntegral (λ x →
    halfIntegral (λ y → w a *ℝ (f a x *ℝ f a y))))

  squareForm : (Boundary → ℝ) → (Boundary → Half → ℝ) → ℝ
  squareForm w f = boundaryIntegral (λ a → w a *ℝ (amplitude f a *ℝ amplitude f a))

  -- Generic pointwise congruence for the actual product Haar.
  integralCong : ∀ {n} (f g : Vec Link n → ℝ) →
    (∀ x → f x ≡ g x) → H.productIntegral source f ≡ H.productIntegral source g
  integralCong {zero} f g eq = eq []
  integralCong {suc n} f g eq =
    H.integrateCongruent source _ _ (λ x → integralCong
      (λ xs → f (x ∷ xs)) (λ xs → g (x ∷ xs))
      (λ xs → eq (x ∷ xs)))

  innerFactor : (w : Boundary → ℝ) (f : Boundary → Half → ℝ)
    (a : Boundary) (x : Half) →
    halfIntegral (λ y → w a *ℝ (f a x *ℝ f a y)) ≡
      (w a *ℝ f a x) *ℝ amplitude f a
  innerFactor w f a x =
    trans (integralCong _ _ (λ y → sym (*-assoc (w a) (f a x) (f a y))))
      (O.productIntegralScale source ordered (w a *ℝ f a x) (f a))

  middleFactor : (w : Boundary → ℝ) (f : Boundary → Half → ℝ) (a : Boundary) →
    halfIntegral (λ x → halfIntegral (λ y → w a *ℝ (f a x *ℝ f a y))) ≡
      w a *ℝ (amplitude f a *ℝ amplitude f a)
  middleFactor w f a =
    trans (integralCong _ _ (innerFactor w f a))
      (trans (integralCong _ _ (λ x →
        trans (*-assoc (w a) (f a x) (amplitude f a))
          (trans (cong (w a *ℝ_) (*-comm (f a x) (amplitude f a)))
            (sym (*-assoc (w a) (amplitude f a) (f a x))))))
        (trans (O.productIntegralScale source ordered (w a *ℝ amplitude f a) (f a))
          (*-assoc (w a) (amplitude f a) (amplitude f a))))

  squareIdentity : (w : Boundary → ℝ) (f : Boundary → Half → ℝ) →
    separated w f ≡ squareForm w f
  squareIdentity w f = integralCong _ _ (middleFactor w f)

  squarePositive : (w : Boundary → ℝ) (f : Boundary → Half → ℝ) →
    (∀ a → 0ℝ ≤ℝ w a) → 0ℝ ≤ℝ squareForm w f
  squarePositive w f nn = O.productIntegralPositive source ordered _
    (λ a → mulNonnegative (nn a) (Real.squareNonnegativeReal (amplitude f a)))

  separatedPositive : (w : Boundary → ℝ) (f : Boundary → Half → ℝ) →
    (∀ a → 0ℝ ≤ℝ w a) → 0ℝ ≤ℝ separated w f
  separatedPositive w f nn = subst (0ℝ ≤ℝ_) (sym (squareIdentity w f)) (squarePositive w f nn)

  normalizedPositive : (w : Boundary → ℝ) (f : Boundary → Half → ℝ) (Z : ℝ) →
    (∀ a → 0ℝ ≤ℝ w a) → 0ℝ <ℝ Z → 0ℝ ≤ℝ separated w f /ℝ Z
  normalizedPositive w f Z nn zpos = divℝ-nonnegative (separatedPositive w f nn) zpos
