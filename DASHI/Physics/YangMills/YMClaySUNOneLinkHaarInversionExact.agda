module DASHI.Physics.YangMills.YMClaySUNOneLinkHaarInversionExact where

-- Source-level Haar inversion is a consequence of normalized left Haar,
-- finite Fubini and group inverse reversal. No independent inversion
-- axiom, compactness argument or uniqueness-of-Haar receiver is needed.
-- The proof applies to the existing total-functional interface. For
-- actual compact Borel Haar, the same calculation is on admissible
-- integrable tests with the required translated two-variable integrands.

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans)
open import DASHI.Foundations.RealAnalysisAxioms using
  (ℝ; 1ℝ; _*ℝ_; mulOneʳ)

import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Haar
import DASHI.Physics.YangMills.YMClayFiniteProductHaarOrderedAlgebraExact as Ordered
import DASHI.Physics.YangMills.YMClaySUNProductHaarGaugeFromOneLinkExact as Bilateral
import DASHI.Physics.YangMills.YMClaySUNPeriodicWilsonDensityCoreExact as Density
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicBondPathBianchiExact as Bond

module _
  {Matrix Complex : Set} {N : Nat}
  (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
  (source : Haar.OneLinkProductHaar (SUN.SUNMatrixElement theory))
  (ordered : Ordered.OneLinkOrderedHaarAlgebra source)
  (bilateral : Bilateral.OneLinkSUNBilateralHaar theory source)
  where

  private
    Link = SUN.SUNMatrixElement theory
    group = Density.periodicSUNLinkGroup theory
    I = Haar.integrateOne source
    inv = SUN.sunInverse theory
    mul = SUN.sunMultiply theory

  integralConstant : ∀ c → I (λ _ → c) ≡ c
  integralConstant c =
    trans
      (Haar.integrateCongruent source _ _
        (λ _ → sym (mulOneʳ c)))
      (trans
        (Ordered.oneScale ordered c (λ _ → 1ℝ))
        (trans
          (cong (λ x → c *ℝ x) (Haar.integrateUnit source))
          (mulOneʳ c)))

  inverseTranslate : ∀ x y →
    inv (mul (inv y) x) ≡ mul (inv x) y
  inverseTranslate x y =
    trans (Bond.inverseProduct group (inv y) x)
      (cong (mul (inv x)) (Bond.inverseInverse group y))

  -- Both orders of integration evaluate the identical two-link test.
  -- Integrate y first: left translation by x^-1 gives I f.
  -- Integrate x first: left translation by y^-1 of f∘inv gives I(f∘inv).
  firstOrder : ∀ (f : Link → ℝ) →
    I (λ x → I (λ y → f (mul (inv x) y))) ≡ I f
  firstOrder f =
    trans
      (Haar.integrateCongruent source _ _
        (λ x → Bilateral.oneLeftInvariant bilateral (inv x) f))
      (integralConstant (I f))

  secondOrder : ∀ (f : Link → ℝ) →
    I (λ y → I (λ x → f (mul (inv x) y))) ≡ I (λ x → f (inv x))
  secondOrder f =
    trans
      (Haar.integrateCongruent source _ _
        (λ y →
          trans
            (Haar.integrateCongruent source _ _
              (λ x → cong f (sym (inverseTranslate x y))))
            (Bilateral.oneLeftInvariant bilateral (inv y)
              (λ x → f (inv x)))))
      (integralConstant (I (λ x → f (inv x))))

  oneInverseInvariant : ∀ (f : Link → ℝ) →
    I (λ x → f (inv x)) ≡ I f
  oneInverseInvariant f =
    trans (sym (secondOrder f))
      (trans
        (sym (Haar.integrateTwoSwap source
          (λ x y → f (mul (inv x) y))))
        (firstOrder f))
