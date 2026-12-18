{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanP408SlowWitnessP33TransportExact where

------------------------------------------------------------------------
-- P.408 SLOW-WITNESS NORMALIZATION TRANSPORT
--
-- Source calibration: Wilson, DOI 10.1103/PhysRevD.10.2445; Luescher,
-- DOI 10.1007/BF01614090.  This file is a DASHI arithmetic extension.
--
-- On the literal BC5 witness M = D + E/4.  A slow backward witness gives
-- E <= rho D, while the fixed regularizer gives epsilon <= eta D.  This
-- module transports an existing physical P.33 floor p D <= V to the literal
-- P.408 denominator delta (M + epsilon) <= V.  It is the shared-middle
-- arithmetic weld; it does not manufacture the Wilson/P.33 projection or
-- the signed residual estimate.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _≤_; _/_)
import Data.Rational.Properties as ℚP
import Data.Rational.Tactic.RingSolver as ℚRing
open import Relation.Binary.PropositionalEquality using (subst; sym)

open import DASHI.Physics.YangMills.BalabanBoolean4BlockPoincareExact
  using (fourℚ)

oneQuarter : ℚ
oneQuarter = + 1 / 4

slowWitnessP33ToLiteral :
  ∀ D E epsilon p delta rho eta value →
  0ℚ ≤ D →
  0ℚ ≤ delta →
  0ℚ ≤ epsilon →
  E ≤ rho * D →
  epsilon ≤ eta * D →
  delta * (1ℚ + rho * oneQuarter + eta) ≤ p →
  p * D ≤ value →
  delta * (D + E * oneQuarter + epsilon) ≤ value
slowWitnessP33ToLiteral
    D E epsilon p delta rho eta value DNonnegative deltaNonnegative
    epsilonNonnegative slowRatio epsilonBudget margin floorAt =
  let
    quarterNonnegative : 0ℚ ≤ oneQuarter
    quarterNonnegative = ℚP.nonNegative⁻¹ oneQuarter

    quarterRatio :
      E * oneQuarter ≤ (rho * D) * oneQuarter
    quarterRatio =
      subst
        (λ left → left ≤ (rho * D) * oneQuarter)
        (ℚRing.solve-∀ oneQuarter E)
        (subst
          (λ right → oneQuarter * E ≤ right)
          (ℚRing.solve-∀ oneQuarter rho D)
          (ℚP.*-monoˡ-≤-nonNeg oneQuarter slowRatio))

    deltaQuarterRatio :
      delta * (E * oneQuarter)
      ≤ delta * ((rho * D) * oneQuarter)
    deltaQuarterRatio =
      ℚP.*-monoˡ-≤-nonNeg delta quarterRatio

    deltaEpsilon :
      delta * epsilon ≤ delta * (eta * D)
    deltaEpsilon =
      ℚP.*-monoˡ-≤-nonNeg delta epsilonBudget

    sumBound :
      delta * D + delta * (E * oneQuarter) + delta * epsilon
      ≤ delta * D + delta * ((rho * D) * oneQuarter)
        + delta * (eta * D)
    sumBound =
      ℚP.+-mono-≤
        (ℚP.+-mono-≤
          (ℚP.≤-refl (delta * D))
          deltaQuarterRatio)
        deltaEpsilon

    factorBound :
      delta * (1ℚ + rho * oneQuarter + eta) ≤ p
    factorBound = margin

    factorBoundOnD :
      (delta * (1ℚ + rho * oneQuarter + eta)) * D
      ≤ p * D
    factorBoundOnD =
      ℚP.*-monoʳ-≤-nonNeg D factorBound

    literalToFactor :
      delta * (D + E * oneQuarter + epsilon)
      ≤ (delta * (1ℚ + rho * oneQuarter + eta)) * D
    literalToFactor =
      let
        literalExpansion :
          delta * (D + E * oneQuarter + epsilon)
          ≡ delta * D + delta * (E * oneQuarter)
            + delta * epsilon
        literalExpansion = ℚRing.solve-∀ D E epsilon delta

        upperExpansion :
          delta * D + delta * ((rho * D) * oneQuarter)
            + delta * (eta * D)
          ≡ (delta * (1ℚ + rho * oneQuarter + eta)) * D
        upperExpansion = ℚRing.solve-∀ D rho eta delta

        literalToUpper :
          delta * (D + E * oneQuarter + epsilon)
          ≤ delta * D + delta * ((rho * D) * oneQuarter)
            + delta * (eta * D)
        literalToUpper =
          ℚP.≤-trans
            (subst
              (λ left → left ≤
                delta * D + delta * ((rho * D) * oneQuarter)
                  + delta * (eta * D))
              (sym literalExpansion)
              sumBound)
            (ℚP.≤-refl
              (delta * D + delta * ((rho * D) * oneQuarter)
                + delta * (eta * D)))
      in
      subst
        (λ right →
          delta * (D + E * oneQuarter + epsilon) ≤ right)
        upperExpansion
        literalToUpper
  in
  ℚP.≤-trans literalToFactor
    (ℚP.≤-trans factorBoundOnD floorAt)

------------------------------------------------------------------------
-- Signed-residual form consumed by the route-neutral P.408 middle.
------------------------------------------------------------------------
--
-- The physical floor is normally carried with moving-mark and normalization
-- losses.  Preserve that subtraction explicitly instead of silently
-- replacing the target by the larger unresidualized reserve.

slowWitnessP33ToLiteralWithResidual :
  ∀ D E epsilon p delta rho eta residual value →
  0ℚ ≤ D →
  0ℚ ≤ delta →
  0ℚ ≤ epsilon →
  0ℚ ≤ residual →
  E ≤ rho * D →
  epsilon ≤ eta * D →
  delta * (1ℚ + rho * oneQuarter + eta) ≤ p →
  p * D ≤ value →
  delta * (D + E * oneQuarter + epsilon) - residual ≤ value
slowWitnessP33ToLiteralWithResidual
    D E epsilon p delta rho eta residual value DNonnegative
    deltaNonnegative epsilonNonnegative residualNonnegative slowRatio
    epsilonBudget margin floorAt =
  let
    literalFloor :
      delta * (D + E * oneQuarter + epsilon) ≤ value
    literalFloor =
      slowWitnessP33ToLiteral
        D E epsilon p delta rho eta value
        DNonnegative deltaNonnegative epsilonNonnegative
        slowRatio epsilonBudget margin floorAt

    residualNonpositive :
      - residual ≤ 0ℚ
    residualNonpositive =
      ℚP.neg-antimono-≤ residualNonnegative

    subtractBelow :
      delta * (D + E * oneQuarter + epsilon) - residual
      ≤ delta * (D + E * oneQuarter + epsilon)
    subtractBelow =
      subst
        (λ right →
          delta * (D + E * oneQuarter + epsilon) - residual ≤ right)
        (ℚRing.solve [])
        (ℚP.+-mono-≤ ℚP.≤-refl residualNonpositive)
  in
  ℚP.≤-trans subtractBelow literalFloor

slowWitnessP33ToLiteralLevel : Set₁
slowWitnessP33ToLiteralLevel =
  ∀ D E epsilon p delta rho eta value →
  0ℚ ≤ D → 0ℚ ≤ delta → 0ℚ ≤ epsilon →
  E ≤ rho * D → epsilon ≤ eta * D →
  delta * (1ℚ + rho * oneQuarter + eta) ≤ p →
  p * D ≤ value →
  delta * (D + E * oneQuarter + epsilon) ≤ value

