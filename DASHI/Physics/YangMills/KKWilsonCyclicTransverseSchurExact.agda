module DASHI.Physics.YangMills.KKWilsonCyclicTransverseSchurExact where

-- Denominator-cleared stationary elimination of the transverse
-- quadratic sector of KKWilsonSharedPeriodicFibreExact.
-- The original mixed loop tangent is lower+verticalAtNext-vertical-upper.
-- In a base Fourier transverse polarization the vertical gradient
-- drops out, leaving the periodic chain with mass a=beta*lambda
-- and edge eta. See the source derivation in the companion document.
-- No identification with the full interacting generated action.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _≤_)
open import Data.Rational.Tactic.RingSolver using (solve)
import Data.Rational.Properties as R
open import Relation.Binary.PropositionalEquality using (cong; trans; sym; subst)

sq : ℚ → ℚ
sq x = x * x

two : ℚ
two = 1ℚ + 1ℚ

mixedTangent : ℚ → ℚ → ℚ → ℚ → ℚ
mixedTangent lower verticalNext vertical upper =
  lower + verticalNext - vertical - upper

mixedSplit : (l v w u : ℚ) →
  mixedTangent l v w u ≡ (l - u) + (v - w)
mixedSplit l v w u = solve (l ∷ v ∷ w ∷ u ∷ [])

-- Gauge tangent of the literal two-path loop, with four site marks.
gaugeCancel : (l v w u g0 g1 g2 g3 : ℚ) →
  mixedTangent (l + g0 - g1) (v + g1 - g3)
    (w + g0 - g2) (u + g2 - g3) ≡ mixedTangent l v w u
gaugeCancel l v w u g0 g1 g2 g3 =
  solve (l ∷ v ∷ w ∷ u ∷ g0 ∷ g1 ∷ g2 ∷ g3 ∷ [])

record Segment : Set where
  constructor segment
  field
    diagonal bridge denominator : ℚ
open Segment public

-- One edge, no interior site mass. n successors -> n+1 edges.
seed : ℚ → Segment
seed eta = segment eta eta 1ℚ

pivot : ℚ → ℚ → Segment → ℚ
pivot a eta (segment p r q) = p + (a + eta) * q

extend : ℚ → ℚ → Segment → Segment
extend a eta (segment p r q) =
  segment (eta * (p + a * q)) (eta * r) (pivot a eta (segment p r q))

chain : ℚ → ℚ → Nat → Segment
chain a eta zero = seed eta
chain a eta (suc n) = extend a eta (chain a eta n)

invariant : ℚ → ℚ → Segment → ℚ
invariant a eta (segment p r q) =
  sq p + a * p * q - sq r - a * eta * sq q

seedInvariant : (a eta : ℚ) → invariant a eta (seed eta) ≡ 0ℚ
seedInvariant a eta = solve (a ∷ eta ∷ [])

extendInvariant : (a eta : ℚ) (s : Segment) →
  invariant a eta (extend a eta s) ≡ sq eta * invariant a eta s
extendInvariant a eta (segment p r q) = solve (a ∷ eta ∷ p ∷ r ∷ q ∷ [])

chainInvariant : (a eta : ℚ) (n : Nat) → invariant a eta (chain a eta n) ≡ 0ℚ
chainInvariant a eta zero = seedInvariant a eta
chainInvariant a eta (suc n) =
  trans (extendInvariant a eta (chain a eta n))
    (trans (cong (sq eta *_) (chainInvariant a eta n)) (solve (eta ∷ [])))

-- Q times the relaxed segment energy. The endpoints have not yet
-- been assigned site mass. Closing the segment identifies endpoints.
energyNumerator : Segment → ℚ → ℚ → ℚ
energyNumerator (segment p r q) x y =
  p * (sq x + sq y) - two * r * x * y

unrelaxedNumerator : ℚ → ℚ → Segment → ℚ → ℚ → ℚ → ℚ
unrelaxedNumerator a eta s x z y =
  energyNumerator s x z + denominator s * (a * sq z + eta * sq (z - y))

stationaryResidual : ℚ → ℚ → Segment → ℚ → ℚ → ℚ → ℚ
stationaryResidual a eta s x z y =
  pivot a eta s * z - bridge s * x - denominator s * eta * y

-- EXACT local elimination, before any reciprocal or positivity.
-- The invariant makes the two endpoint coefficients equal.
completeSquare : (a eta : ℚ) (s : Segment) (x z y : ℚ) →
  pivot a eta s * unrelaxedNumerator a eta s x z y
    - denominator s * energyNumerator (extend a eta s) x y ≡
  sq (stationaryResidual a eta s x z y) + invariant a eta s * sq x
completeSquare a eta (segment p r q) x z y =
  solve (a ∷ eta ∷ p ∷ r ∷ q ∷ x ∷ z ∷ y ∷ [])

actualChainSquare : (a eta : ℚ) (n : Nat) (x z y : ℚ) →
  pivot a eta (chain a eta n) * unrelaxedNumerator a eta (chain a eta n) x z y
    - denominator (chain a eta n) * energyNumerator (chain a eta (suc n)) x y ≡
  sq (stationaryResidual a eta (chain a eta n) x z y)
actualChainSquare a eta n x z y =
  trans (completeSquare a eta (chain a eta n) x z y)
    (trans (cong (λ q → sq (stationaryResidual a eta (chain a eta n) x z y) + q * sq x)
      (chainInvariant a eta n))
      (solve (stationaryResidual a eta (chain a eta n) x z y ∷ x ∷ [])))

actualStationary : (a eta : ℚ) (n : Nat) (x z y : ℚ) →
  stationaryResidual a eta (chain a eta n) x z y ≡ 0ℚ →
  pivot a eta (chain a eta n) * unrelaxedNumerator a eta (chain a eta n) x z y
    - denominator (chain a eta n) * energyNumerator (chain a eta (suc n)) x y ≡ 0ℚ
actualStationary a eta n x z y eq =
  trans (actualChainSquare a eta n x z y) (cong sq eq)

-- Closing endpoints x=y: original base-layer mass is counted once,
-- including the K=1 degenerate cyclic mixed link and K=2 double edge.
closedNumerator : ℚ → Segment → ℚ
closedNumerator a (segment p r q) = a * q + two * (p - r)

closedEnergy : (a : ℚ) (s : Segment) (x : ℚ) →
  energyNumerator s x x + a * denominator s * sq x ≡ closedNumerator a s * sq x
closedEnergy a (segment p r q) x = solve (a ∷ p ∷ r ∷ q ∷ x ∷ [])

oneLayer : (a eta : ℚ) → closedNumerator a (chain a eta zero) ≡ a
oneLayer a eta = solve (a ∷ eta ∷ [])

twoLayerDenominator : (a eta : ℚ) →
  denominator (chain a eta (suc zero)) ≡ a + two * eta
twoLayerDenominator a eta = solve (a ∷ eta ∷ [])

twoLayerNumerator : (a eta : ℚ) →
  closedNumerator a (chain a eta (suc zero)) ≡ a * (a + two * two * eta)
twoLayerNumerator a eta = solve (a ∷ eta ∷ [])

-- Every step preserves nonnegative polynomial coefficients.
addNN : ∀ {x y : ℚ} → 0ℚ ≤ x → 0ℚ ≤ y → 0ℚ ≤ x + y
addNN {x} {y} px py =
  subst (λ z → z ≤ x + y) (R.+-identityˡ 0ℚ) (R.+-mono-≤ px py)

record Nonnegative (s : Segment) : Set where
  constructor nonnegative
  field
    diagonalNN : 0ℚ ≤ diagonal s
    bridgeNN : 0ℚ ≤ bridge s
    denominatorNN : 0ℚ ≤ denominator s
open Nonnegative

extendNN : (a eta : ℚ) (s : Segment) → 0ℚ ≤ a → 0ℚ ≤ eta →
  Nonnegative s → Nonnegative (extend a eta s)
extendNN a eta (segment p r q) pa pe (nonnegative pp pr pq) =
  nonnegative (R.0≤*0≤ pe (addNN pp (R.0≤*0≤ pa pq)))
    (R.0≤*0≤ pe pr)
    (addNN pp (R.0≤*0≤ (addNN pa pe) pq))
