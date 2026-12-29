{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanP408SignedDensityRankTwoExact where

------------------------------------------------------------------------
-- P.408 SIGNED SEAM DENSITY: RANK-TWO ALGEBRA
--
-- Wilson and Luescher provide the transfer/reflection context used by the
-- surrounding P.408 construction (Wilson, DOI: 10.1103/PhysRevD.10.2445;
-- Luescher, DOI: 10.1007/BF01614090).  The identities below are DASHI's
-- finite rational reconstruction of the centered two-seam algebra.  They do
-- not assert the physical uniform estimate or a continuum limit.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational.Base as ℚ using (ℚ; _+_; _-_; _*_; _≤_; 0ℚ)
import Data.Rational.Tactic.RingSolver as ℚRing

record Vector2 : Set where
  constructor vector2
  field
    first second : ℚ

open Vector2 public

scale : ℚ → Vector2 → Vector2
scale c (vector2 x y) = vector2 (c * x) (c * y)

subtract : Vector2 → Vector2 → Vector2
subtract (vector2 x y) (vector2 u v) = vector2 (x - u) (y - v)

dot : Vector2 → Vector2 → ℚ
dot (vector2 x y) (vector2 u v) = x * u + y * v

normSq : Vector2 → ℚ
normSq vector = dot vector vector

------------------------------------------------------------------------
-- Exact centered Gram expansion.
------------------------------------------------------------------------

signedDensityCenteredExpansion :
  ∀ x y u v M c →
  M * normSq (subtract (vector2 x y) (scale c (vector2 u v)))
  ≡ M * (x * x + y * y)
    - 2ℚ * c * M * (x * u + y * v)
    + c * c * M * (u * u + v * v)
signedDensityCenteredExpansion x y u v M c =
  ℚRing.solve-∀ x y u v M c

signedDensityRankTwoExpansion :
  ∀ (left right : Vector2) (M c : ℚ) →
  M * normSq (subtract left (scale c right))
  ≡ M * normSq left
    - 2ℚ * c * M * dot left right
    + c * c * M * normSq right
signedDensityRankTwoExpansion
    (vector2 x y) (vector2 u v) M c =
  signedDensityCenteredExpansion x y u v M c

------------------------------------------------------------------------
-- The actual seam producer must still supply these normalisations.  Keeping
-- them in a typed record prevents a later consumer from silently replacing
-- the literal M+epsilon denominator with M.
------------------------------------------------------------------------

record SignedDensityNormalisation : Set₁ where
  field
    left right : Vector2
    M epsilon markedNormalization r c : ℚ
    MNonnegative : 0ℚ ≤ M
    epsilonNonnegative : 0ℚ ≤ epsilon
    literalDenominator : markedNormalization ≡ M + epsilon
    responseNormalisation : r * M ≡ normSq left
    crossNormalisation : c * M ≡ dot left right
    rightNormalisation : M ≡ normSq right

open SignedDensityNormalisation public

signedDensityNormalisedDeterminant :
  (data : SignedDensityNormalisation) →
  M data * normSq (subtract (left data) (scale (c data) (right data)))
  ≡ M data * M data * (r data - c data * c data)
signedDensityNormalisedDeterminant data =
  trans
    (signedDensityRankTwoExpansion
      (left data) (right data) (M data) (c data))
    (trans
      (cong
        (λ value →
          M data * value
          - 2ℚ * c data * M data * dot (left data) (right data)
          + c data * c data * M data * normSq (right data))
        (sym (responseNormalisation data)))
      (trans
        (cong
          (λ value →
            M data * (r data * M data)
            - 2ℚ * c data * M data * value
            + c data * c data * M data * normSq (right data))
          (sym (crossNormalisation data)))
        (trans
          (cong
            (λ value →
              M data * (r data * M data)
              - 2ℚ * c data * M data * (c data * M data)
              + c data * c data * M data * value)
            (sym (rightNormalisation data)))
          (ℚRing.solve []))))

signedDensityRankTwoLevel : Set₁
signedDensityRankTwoLevel = SignedDensityNormalisation

