module DASHI.Geometry.SeaMeInItMaterialFibreExact where

open import DASHI.Core.Prelude
import DASHI.Core.CoarseFineRelativeFibreExact as F
import DASHI.Core.ConsumerDescentMinimalObserverExact as C

-- Discrete address layer: face identity, ordered homogeneous barycentric
-- coordinates, oriented cut side and source sample identity. Physical
-- coordinates and normalization are separate numerical obligations.
data Side : Set where
  direct reflected : Side

flip : Side → Side
flip direct = reflected
flip reflected = direct

flipTwice : (s : Side) → flip (flip s) ≡ s
flipTwice direct = refl
flipTwice reflected = refl

record Weights : Set where
  constructor weights
  field
    w₀ w₁ w₂ : Nat

open Weights public

reverseWeights : Weights → Weights
reverseWeights (weights a b c) = weights a c b

reverseTwice : (w : Weights) → reverseWeights (reverseWeights w) ≡ w
reverseTwice (weights a b c) = refl

record MaterialPoint : Set where
  constructor materialPoint
  field
    face : Nat
    barycentric : Weights
    side : Side
    sample : Nat

open MaterialPoint public

surface : MaterialPoint → Nat × Weights
surface p = face p , barycentric p

detail : MaterialPoint → Side × Nat
detail p = side p , sample p

reopen : Nat × Weights → Side × Nat → MaterialPoint
reopen (f , w) (s , i) = materialPoint f w s i

reopenExact : (p : MaterialPoint) → reopen (surface p) (detail p) ≡ p
reopenExact (materialPoint f w s i) = refl

materialFibre : F.CoarseFineReopening MaterialPoint
materialFibre = F.coarseFineReopening (Nat × Weights) (Side × Nat)
  surface detail reopen reopenExact

-- A seam-side consumer cannot descend to the shared surface address.
sideCollision : C.ConsumerNonDescentWitness surface side
sideCollision = C.consumerNonDescentWitness
  (materialPoint 0 (weights 1 0 0) direct 0)
  (materialPoint 0 (weights 1 0 0) reflected 1)
  refl (λ ())

noSideDescent : C.ConsumerSufficient surface side → ⊥
noSideDescent = C.nonDescentWitnessBlocksSufficiency sideCollision

-- Face-only correspondence is insufficient even for a barycentric consumer.
faceCollision : C.ConsumerNonDescentWitness face barycentric
faceCollision = C.consumerNonDescentWitness
  (materialPoint 0 (weights 1 0 0) direct 0)
  (materialPoint 0 (weights 0 1 0) direct 1)
  refl (λ ())

noFaceDescent : C.ConsumerSufficient face barycentric → ⊥
noFaceDescent = C.nonDescentWitnessBlocksSufficiency faceCollision

-- Every declared consumer descends through the reopened pair, including
-- downstream consumers not yet implemented (no claim about compactness).
reopenedConsumerSufficient : ∀ {Outcome : Set}
  (q : MaterialPoint → Outcome) →
  C.ConsumerSufficient (F.coarseFineObserver materialFibre) q
reopenedConsumerSufficient q x y eq =
  cong q (F.coarseFineObserverSeparating materialFibre x y eq)

reverseChart : MaterialPoint → MaterialPoint
reverseChart (materialPoint f w s i) =
  materialPoint f (reverseWeights w) (flip s) i

reverseChartTwice : (p : MaterialPoint) → reverseChart (reverseChart p) ≡ p
reverseChartTwice (materialPoint f (weights a b c) direct i) = refl
reverseChartTwice (materialPoint f (weights a b c) reflected i) = refl

-- A cut polyline retains all ordered addresses; no endpoint set or
-- nearest-vertex quotient is authorized to replace its connectivity.
reopenPath : List MaterialPoint → List MaterialPoint
reopenPath [] = []
reopenPath (p ∷ ps) = reopen (surface p) (detail p) ∷ reopenPath ps

reopenPathExact : (ps : List MaterialPoint) → reopenPath ps ≡ ps
reopenPathExact [] = refl
reopenPathExact (p ∷ ps) =
  cong₂ _∷_ (reopenExact p) (reopenPathExact ps)

-- This proves exact discrete address readback, not injectivity of a
-- physical surface embedding, global registration, or garment acceptance.

-- The local residual uses two tangent coefficients and a signed normal
-- coefficient. Swapping the ordered face vertices swaps tangents and
-- reverses the normal. This is an exact rechart involution on its code.
data SignedMagnitude : Set where
  positive negative : Nat → SignedMagnitude

negateCode : SignedMagnitude → SignedMagnitude
negateCode (positive n) = negative n
negateCode (negative n) = positive n

negateTwice : (x : SignedMagnitude) → negateCode (negateCode x) ≡ x
negateTwice (positive n) = refl
negateTwice (negative n) = refl

record LocalResidual : Set where
  constructor localResidual
  field
    tangentA tangentB normal : SignedMagnitude

reverseResidual : LocalResidual → LocalResidual
reverseResidual (localResidual u v h) = localResidual v u (negateCode h)

reverseResidualTwice : (r : LocalResidual) →
  reverseResidual (reverseResidual r) ≡ r
reverseResidualTwice (localResidual u v h) =
  cong (localResidual u v) (negateTwice h)

record LocatedMaterialPoint : Set where
  constructor locatedMaterialPoint
  field
    address : MaterialPoint
    residual : LocalResidual

reverseLocated : LocatedMaterialPoint → LocatedMaterialPoint
reverseLocated (locatedMaterialPoint p r) =
  locatedMaterialPoint (reverseChart p) (reverseResidual r)

reverseLocatedTwice : (p : LocatedMaterialPoint) →
  reverseLocated (reverseLocated p) ≡ p
reverseLocatedTwice (locatedMaterialPoint p r) =
  cong₂ locatedMaterialPoint (reverseChartTwice p) (reverseResidualTwice r)
