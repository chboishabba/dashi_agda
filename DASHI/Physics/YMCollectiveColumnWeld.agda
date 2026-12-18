{-# OPTIONS --safe #-}
module DASHI.Physics.YMCollectiveColumnWeld where

-- Johl Brown / DASHI, ChatGPT-assisted, 14 December 2026.
-- TG160, Docs/physics/YMClayP408CollectiveColumnWeld20261214.md.
-- Finite algebra for reopening a hybrid prefix. No conditional measure
-- or physical mass-gap theorem is claimed by this module.

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; trans)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_)
import Data.Rational.Tactic.RingSolver as Ring

walk-diff : Nat → (Nat → ℚ) → ℚ
walk-diff zero f = 0ℚ
walk-diff (suc n) f =
  (f (suc zero) - f zero) + walk-diff n (λ j → f (suc j))

private
  zero-step : ∀ x → 0ℚ ≡ x - x
  zero-step x = Ring.solve-∀ x

  join-step : ∀ x y z → (y - x) + (z - y) ≡ z - x
  join-step x y z = Ring.solve-∀ x y z

walk-diff-telescope : ∀ n f → walk-diff n f ≡ f n - f zero
walk-diff-telescope zero f = zero-step (f zero)
walk-diff-telescope (suc n) f = trans
  (cong (λ x → (f (suc zero) - f zero) + x)
    (walk-diff-telescope n (λ j → f (suc j))))
  (join-step (f zero) (f (suc zero)) (f (suc n)))

-- Exact nonnegative square slack in the pointwise hybrid budget.
hybrid-square-slack : ∀ a b →
  ((a * a + b * b) + (a * a + b * b)) - ((a - b) * (a - b))
    ≡ (a + b) * (a + b)
hybrid-square-slack a b = Ring.solve-∀ a b

-- Do not discard either mixed sign in the original Gram.
signed-cross : ∀ a b c d →
  (a - b) * (c - d) ≡ a * c - a * d - b * c + b * d
signed-cross a b c d = Ring.solve-∀ a b c d

-- TG161 OS3: scalar power smoothing, finite geometric identity.
-- Conditional projections, spectral calculus and original Wilson collars
-- are the analytical owner YMClayP408OriginalColumnSweep20261214.md.
power : Nat → ℚ → ℚ
power zero x = 1ℚ
power (suc n) x = x * power n x

geometric : Nat → ℚ → ℚ
geometric zero x = 0ℚ
geometric (suc n) x = 1ℚ + x * geometric n x

private
  geometric-base : ∀ x → (1ℚ - x) * 0ℚ ≡ 1ℚ - 1ℚ
  geometric-base x = Ring.solve-∀ x

  geometric-step : ∀ x s →
    (1ℚ - x) * (1ℚ + x * s) ≡ (1ℚ - x) + x * ((1ℚ - x) * s)
  geometric-step x s = Ring.solve-∀ x s

  geometric-close : ∀ x p →
    (1ℚ - x) + x * (1ℚ - p) ≡ 1ℚ - x * p
  geometric-close x p = Ring.solve-∀ x p

geometric-telescope : ∀ n x →
  (1ℚ - x) * geometric n x ≡ 1ℚ - power n x
geometric-telescope zero x = geometric-base x
geometric-telescope (suc n) x = trans
  (geometric-step x (geometric n x))
  (trans (cong (λ y → (1ℚ - x) + x * y) (geometric-telescope n x))
    (geometric-close x (power n x)))

-- TG162, YMClayP408BridgeFilter20261214.md. Odd multiple-angle
-- recurrence after the Chebyshev method of arXiv:1509.06360.
private
  twice : ℚ → ℚ
  twice x = x + x

  rot-a rot-b : ℚ → ℚ → ℚ → ℚ
  rot-a x a b = (twice x - 1ℚ) * a + twice x * b
  rot-b x a b = (twice x - 1ℚ) * b - twice (1ℚ - x) * a

  weight : ℚ → ℚ → ℚ → ℚ
  weight x a b = (1ℚ - x) * (a * a) + x * (b * b)

odd-rotation : ∀ x a b →
  weight x (rot-a x a b) (rot-b x a b) ≡ weight x a b
odd-rotation x a b = Ring.solve-∀ x a b

-- TG164, YMClayP408WallFrequency20261214.md §2.
-- Doubled quotient identity after applying the two product rules.
wall-flux : ∀ (g gx gy gxy a b c : ℚ) →
  twice (g * (gxy - b * gx - a * gy + (a * b - c) * g)) ≡
  twice (g * gxy + a * b * (g * g)) -
  ((twice (g * gx * b) + g * g * c) + (twice (g * gy * a) + g * g * c))
wall-flux g gx gy gxy a b c = Ring.solve-∀ g gx gy gxy a b c

-- TG165 MC5: common partition score cancels in the signed ratio.
-- Analytic transfer and contact transport are separate.
modular-ratio-common : ∀ r d z e c →
  (e - z * (r * d)) - r * (c - z * d) ≡ e - r * c
modular-ratio-common r d z e c = Ring.solve-∀ r d z e c

-- Centered second moment of one weighted entry, summed in MC6.
modular-centered-square : ∀ w f r →
  w * ((f - r) * (f - r)) ≡
  w * (f * f) - (r + r) * (w * f) + w * (r * r)
modular-centered-square w f r = Ring.solve-∀ w f r

-- TG166 §5, Docs/physics/YMClayP408LocalPolarContact20261214.md.
-- x is the lower-to-higher transfer ratio and y its return-arc power.
thermal-increment-pair : ∀ (x y : ℚ) →
  (1ℚ + x * y) - x - y ≡ (1ℚ - x) * (1ℚ - y)
thermal-increment-pair x y = Ring.solve-∀ x y

-- TG166 §1. Scalar electric multiplier without division at degeneracy.
polar-contact : ∀ (e g s p : ℚ) →
  (g * s) * e * p ≡ e * g * (s * p)
polar-contact e g s p = Ring.solve-∀ e g s p

-- TG167 PI4: nonnegative square slack in the bounded-incidence sum.
-- The actual original midpoint state and its operator domain are analytical.
polar-incidence-slack : ∀ (a b : ℚ) →
  (a * a + b * b) - twice (a * b) ≡ (a - b) * (a - b)
polar-incidence-slack a b = Ring.solve-∀ a b

-- PI1 doubled scalar specialization (the full associative identity is Lean).
polar-increment-cancellation : ∀ (t u : ℚ) →
  ((t * t + u * u) - twice (u * t)) + (u - t) * (t - u) ≡
  t * u - u * t
polar-increment-cancellation t u = Ring.solve-∀ t u

-- TG168 CC3, Docs/physics/YMClayP408CollectiveContact20261214.md.
-- Signed smooth bulk reallocation on each actual spectral entry.
smooth-bulk-reallocation : ∀ (w m e d t p : ℚ) →
  (t - p) + (w * w) * (m * t + e * p) ≡
  (1ℚ - (w * w) * d) * (t - p) +
    (w * w) * ((m + d) * t + (e - d) * p)
smooth-bulk-reallocation w m e d t p = Ring.solve-∀ w m e d t p

-- CC14 central second contrast.
collective-contact-central : ∀ (a b : ℚ) →
  (a - b) * (a - b) ≡ (a * a + b * b) - twice (a * b)
collective-contact-central a b = Ring.solve-∀ a b

-- TG169 CS4, Docs/physics/YMClayP408ContrastSlot20261214.md.
-- Doubled crossing identity in the scalar specialization.
contrast-slot-crossing : ∀ (u v l r : ℚ) →
  twice (u * r - l * v) ≡
    (l * (u - v) + (u - v) * r) + ((u + v) * r - l * (u + v))
contrast-slot-crossing u v l r = Ring.solve-∀ u v l r

-- CS2: common scalar derivative cancels in the normalized ratio.
contrast-slot-scalar : ∀ (n c r d : ℚ) →
  (0ℚ - n * c * (r * d)) - r * (0ℚ - n * c * d) ≡ 0ℚ
contrast-slot-scalar n c r d = Ring.solve-∀ n c r d

-- TG170 GD6, Docs/physics/YMClayP408TerminalGaussianDeficit20261214.md.
-- Period-linear normalization cancels from the matched deficit.
terminal-reference-normalization : ∀ (g t r s : ℚ) →
  twice (t * g + r) - (twice t * g + s) ≡ twice r - s
terminal-reference-normalization g t r s = Ring.solve-∀ g t r s

-- Signed budget reallocation; the free-reference enclosure is analytical.
terminal-reference-correction : ∀ (g r s : ℚ) →
  g - (g + twice r - s) ≡ s - twice r
terminal-reference-correction g r s = Ring.solve-∀ g r s

-- TG171 FA2, Docs/physics/YMClayP408SharpFractionalAscent20261214.md.
-- Polynomial curvature factor divided by 12.
fractional-ascent-curvature : ∀ (k : ℚ) →
  ((twice k - 1ℚ) * (twice k - 1ℚ) + twice (k * (twice k - 1ℚ))) -
    (twice (k * (twice k - 1ℚ)) + k * (twice k - 1ℚ)) ≡
  (twice k - 1ℚ) * (k - 1ℚ)
fractional-ascent-curvature k = Ring.solve-∀ k

-- FA2 affine iteration: one exact recurrence weld.
fractional-ascent-recurrence : ∀ (k u c : ℚ) →
  (k - 1ℚ) * (k * u + c) ≡ k * ((k - 1ℚ) * u) + (k - 1ℚ) * c
fractional-ascent-recurrence k u c = Ring.solve-∀ k u c

-- TG172, Johl Brown / DASHI, ChatGPT-assisted. New finite algebra from
-- Docs/physics/YMClayP408MidpointVirial20261214.md §MV1 (Wilson context
-- DOI 10.1103/PhysRevD.10.2445). No Haar quadrature is assumed exact.
-- Keep a flux remainder even after reflection, since integrating a
-- divergence against a variable test need not give zero.
module MidpointReturn where
  open import Data.List.Base using (List; []; _∷_)
  open import Relation.Binary.PropositionalEquality using (cong₂; sym)

  -- One weighted midpoint contribution at fixed pins. Absorb the same
  -- quadrature weight and signed mark coefficient into all contractions.
  -- m = β² BC (magnetic + conditional rₓ + rᵧ)
  -- k = H[∇B,∇C], l = C H:Hess B, r = B H:Hess C
  -- d = div H · (C ∇B + B ∇C)
  -- s = β BC div H · ∇S, j = β BC H:E[J|z,pins].
  -- Thus d - s + j is the doubled scaled conditional T term.
  record Entry : Set where
    constructor entry
    field base mixed leftH rightH drift spatial jac : ℚ

  original returned flux : Entry → ℚ
  original (entry m k l r d s j) = twice (m - k) - (d - s + j)
  returned (entry m k l r d s j) = twice m + (l + r) + s - j
  flux     (entry m k l r d s j) = twice k + (l + r) + d

  -- The product rule identifies flux with div(H ∇(BC)). The cancellation
  -- is algebraic at each entry, before using a boundary condition.
  private
    cancel-drift : ∀ (m k l r d s j : ℚ) →
      (twice (m - k) - (d - s + j)) + (twice k + (l + r) + d) ≡
      twice m + (l + r) + s - j
    cancel-drift m k l r d s j = Ring.solve-∀ m k l r d s j

  redistribute : ∀ x → original x + flux x ≡ returned x
  redistribute (entry m k l r d s j) = cancel-drift m k l r d s j

  total : List Entry → (Entry → ℚ) → ℚ
  total [] f = 0ℚ
  total (x ∷ xs) f = f x + total xs f

  private
    empty-sum : ∀ (x : ℚ) → x + 0ℚ ≡ x
    empty-sum x = Ring.solve-∀ x

    regroup : ∀ (a b c d : ℚ) →
      (a + b) + (c + d) ≡ (a + c) + (b + d)
    regroup a b c d = Ring.solve-∀ a b c d

  signed-return : ∀ xs →
    total xs original + total xs flux ≡ total xs returned
  signed-return [] = empty-sum 0ℚ
  signed-return (x ∷ xs) = trans
    (regroup (original x) (total xs original) (flux x) (total xs flux))
    (cong₂ _+_ (redistribute x) (signed-return xs))

  private
    correction : ∀ (a b f g : ℚ) →
      (a + f) * (b + g) - a * b ≡ a * g + f * b + f * g
    correction a b f g = Ring.solve-∀ a b f g

  -- Arbitrary signed inventories on the two copies at the same pins.
  -- Replacing both responses without their fluxes changes the pairing
  -- by the following exact defect. Nothing here assumes equal pads.
  reflected-defect : ∀ xs ys →
    total xs returned * total ys returned - total xs original * total ys original ≡
    total xs original * total ys flux + total xs flux * total ys original +
    total xs flux * total ys flux
  reflected-defect xs ys
    rewrite sym (signed-return xs)
          | sym (signed-return ys) =
    correction (total xs original) (total ys original) (total xs flux) (total ys flux)

-- TG172 matched finite thermal/direct projection. In a common transfer
-- basis J is the centered midpoint, Y the acceleration (zero on diagonal)
-- and Z the centered swap diagonal. Encode disjoint support in the rows.
-- This is a new DASHI calculation, not a claim of Wilson realization.
module MatchedProjection where
  open import Data.List.Base using (List; []; _∷_)
  open import Relation.Binary.PropositionalEquality using (cong₂)

  data Row : Set where
    diagonal : ℚ → ℚ → Row
    off-diagonal : ℚ → ℚ → Row

  J Y Z : Row → ℚ
  J (diagonal j z) = j
  J (off-diagonal j y) = j
  Y (diagonal j z) = 0ℚ
  Y (off-diagonal j y) = y
  Z (diagonal j z) = z
  Z (off-diagonal j y) = 0ℚ

  dot : List Row → (Row → ℚ) → (Row → ℚ) → ℚ
  dot [] f g = 0ℚ
  dot (x ∷ xs) f g = f x * g x + dot xs f g

  residual : ℚ → ℚ → ℚ → Row → ℚ
  residual a b c x = a * J x - b * Y x - c * Z x

  private
    zero-form : ∀ (a b c : ℚ) →
      0ℚ ≡ a * 0ℚ - b * 0ℚ - c * 0ℚ
    zero-form a b c = Ring.solve-∀ a b c

    linear-step : ∀ (a b c j y z t u v w : ℚ) →
      (a * j - b * y - c * z) * t + (a * u - b * v - c * w) ≡
      a * (t * j + u) - b * (t * y + v) - c * (t * z + w)
    linear-step a b c j y z t u v w = Ring.solve-∀ a b c j y z t u v w

    linear : ∀ xs a b c f →
      dot xs (residual a b c) f ≡
      a * dot xs f J - b * dot xs f Y - c * dot xs f Z
    linear [] a b c f = zero-form a b c
    linear (x ∷ xs) a b c f = trans
      (cong (λ t → residual a b c x * f x + t) (linear xs a b c f))
      (linear-step a b c (J x) (Y x) (Z x) (f x)
        (dot xs f J) (dot xs f Y) (dot xs f Z))

    flip-step : ∀ (x y t : ℚ) → x * y + t ≡ y * x + t
    flip-step x y t = Ring.solve-∀ x y t

    flip : ∀ xs f g → dot xs f g ≡ dot xs g f
    flip [] f g = Relation.Binary.PropositionalEquality.refl
    flip (x ∷ xs) f g = trans
      (cong (λ t → f x * g x + t) (flip xs f g))
      (flip-step (f x) (g x) (dot xs g f))

    disjoint : ∀ (x : ℚ) → 0ℚ * x + 0ℚ ≡ 0ℚ
    disjoint x = Ring.solve-∀ x

  orthogonal : ∀ xs → dot xs Y Z ≡ 0ℚ
  orthogonal [] = Relation.Binary.PropositionalEquality.refl
  orthogonal (diagonal j z ∷ xs) rewrite orthogonal xs = disjoint z
  orthogonal (off-diagonal j y ∷ xs) rewrite orthogonal xs =
    trans (flip-step y 0ℚ 0ℚ) (disjoint y)

  private
    factor : ∀ (e v d c n : ℚ) →
      (e * v) * ((e * v) * n - (d * v) * d - (c * e) * c) -
      (d * v) * ((e * v) * d - (d * v) * e - (c * e) * 0ℚ) -
      (c * e) * ((e * v) * c - (d * v) * 0ℚ - (c * e) * v) ≡
      (e * v) * ((e * v) * n - v * (d * d) - e * (c * c))
    factor e v d c n = Ring.solve-∀ e v d c n

    A B C : List Row → ℚ
    A xs = dot xs Y Y * dot xs Z Z
    B xs = dot xs J Y * dot xs Z Z
    C xs = dot xs J Z * dot xs Y Y

  -- No division by either squared norm, even in degenerate inventories.
  completion : ∀ xs →
    let e = dot xs Y Y
        v = dot xs Z Z
        d = dot xs J Y
        c = dot xs J Z
        r = residual (e * v) (d * v) (c * e)
    in dot xs r r ≡ (e * v) * ((e * v) * dot xs J J - v * (d * d) - e * (c * c))
  completion xs
    rewrite linear xs (A xs) (B xs) (C xs) (residual (A xs) (B xs) (C xs))
          | linear xs (A xs) (B xs) (C xs) J
          | linear xs (A xs) (B xs) (C xs) Y
          | linear xs (A xs) (B xs) (C xs) Z
          | flip xs Y J | flip xs Z J | flip xs Z Y | orthogonal xs =
    factor (dot xs Y Y) (dot xs Z Z) (dot xs J Y) (dot xs J Z) (dot xs J J)

-- TG179 EV4, Docs/physics/YMClayP408ElectricVisits20261214.md.
-- Exact signed inclusion-exclusion for a path and two miss indicators.
-- The matrix first-hit calculation is in P408CrossTransport.lean.
module ElectricVisits179 where
  two-misses : ∀ a b w →
    ((1ℚ - a) * (1ℚ - b)) * w ≡
    ((w - a * w) - b * w) + (a * b) * w
  two-misses a b w = Ring.solve-∀ a b w

  -- Budget after composing two windows, retaining the product error.
  two-windows : ∀ x y →
    (1ℚ + x) * (1ℚ + y) - 1ℚ ≡ (x + y) + x * y
  two-windows x y = Ring.solve-∀ x y

-- TG185 FT3, Docs/physics/YMClayP408PeriodicFastToron20261214.md.
-- Denominator-cleared scalar and spin terms in the 4D angular trace.
module FastToron185 where
  private
      two = 1ℚ + 1ℚ
      four = two + two
      twelve = four + four + four
      twentyFour = twelve + twelve
      twentyTwo = twentyFour - two

  angular-trace : ∀ s t →
    ((0ℚ - twelve * s) + twentyFour * s - four * ((s + s) + t)) +
      twentyFour * ((t + t) - (s + s)) ≡
    twentyTwo * ((t + t) - (s + s))
  angular-trace s t = Ring.solve-∀ s t
