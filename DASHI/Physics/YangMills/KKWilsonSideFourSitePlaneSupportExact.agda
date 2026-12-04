module DASHI.Physics.YangMills.KKWilsonSideFourSitePlaneSupportExact where

-- Site plane t -> -t modulo four. The fixed slices are t=0,2.
-- Positive time links start at 0,1; negative half starts at 2,3.
-- The fifth links have spatial orientation, so no additional cross-plane
-- plaquettes are introduced by the compact fibre.
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans)
import DASHI.Physics.YangMills.BalabanPeriodicTorus4Carrier as T
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicBondPathBianchiExact as B
import DASHI.Physics.YangMills.BalabanClayGate4LiteralPeriodicPlaquetteWitnessExact as P
import DASHI.Physics.YangMills.BalabanRootedPolymerWordEntropyExact as W
import DASHI.Physics.YangMills.YMClayR445SelectedTimeReflectionForwardExact as R

data Sector : Set where
  boundary positive negative : Sector

spatialSector temporalSector : R.C4 → Sector
spatialSector T.zeroᵢ = boundary
spatialSector (T.sucᵢ T.zeroᵢ) = positive
spatialSector (T.sucᵢ (T.sucᵢ T.zeroᵢ)) = boundary
spatialSector (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))) = negative
temporalSector T.zeroᵢ = positive
temporalSector (T.sucᵢ T.zeroᵢ) = positive
temporalSector (T.sucᵢ (T.sucᵢ T.zeroᵢ)) = negative
temporalSector (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))) = negative

timeOf : R.FineSite → R.C4
timeOf (T.pair (T.pair t x) (T.pair y z)) = t

bondSector : T.PositiveBond 4 → Sector
bondSector (T.pair x T.zeroᵢ) = temporalSector (timeOf x)
bondSector (T.pair x (T.sucᵢ a)) = spatialSector (timeOf x)

planeSector : R.FineSite → P.PositivePlane4 → Sector
planeSector x T.zeroᵢ = temporalSector (timeOf x)
planeSector x (T.sucᵢ T.zeroᵢ) = temporalSector (timeOf x)
planeSector x (T.sucᵢ (T.sucᵢ T.zeroᵢ)) = temporalSector (timeOf x)
planeSector x (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))) = spatialSector (timeOf x)
planeSector x (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ)))) = spatialSector (timeOf x)
planeSector x (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))))) = spatialSector (timeOf x)

mixedSector : R.FineSite → T.Axis4 → Sector
mixedSector x T.zeroᵢ = temporalSector (timeOf x)
mixedSector x (T.sucᵢ a) = spatialSector (timeOf x)

allowed : Sector → Sector → Bool
allowed boundary boundary = true
allowed boundary _ = false
allowed positive negative = false
allowed positive _ = true
allowed negative positive = false
allowed negative _ = true

and : Bool → Bool → Bool
and true b = b
and false b = false

positiveLabel : R.FineSite → W.SignedAxis4 → T.PositiveBond 4
positiveLabel x (T.pair a true) = T.pair x a
positiveLabel x (T.pair a false) = T.pair (B.negativeStep x a) a

pathSupport : Sector → R.FineSite → List W.SignedAxis4 → Bool
pathSupport s x [] = true
pathSupport s x (d ∷ ds) =
  and (allowed s (bondSector (positiveLabel x d))) (pathSupport s (B.walkStep x d) ds)

-- Actual original horizontal Wilson path support, all time starts and
-- all six positive planes, with arbitrary remaining site coordinates.
horizontalSupport : (x : R.FineSite) (p : P.PositivePlane4) →
  pathSupport (planeSector x p) x (B.plaquetteBoundaryDirections p) ≡ true
horizontalSupport (T.pair (T.pair T.zeroᵢ x) (T.pair y z)) T.zeroᵢ = refl
horizontalSupport (T.pair (T.pair T.zeroᵢ x) (T.pair y z)) (T.sucᵢ T.zeroᵢ) = refl
horizontalSupport (T.pair (T.pair T.zeroᵢ x) (T.pair y z)) (T.sucᵢ (T.sucᵢ T.zeroᵢ)) = refl
horizontalSupport (T.pair (T.pair T.zeroᵢ x) (T.pair y z)) (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))) = refl
horizontalSupport (T.pair (T.pair T.zeroᵢ x) (T.pair y z)) (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ)))) = refl
horizontalSupport (T.pair (T.pair T.zeroᵢ x) (T.pair y z)) (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))))) = refl
horizontalSupport (T.pair (T.pair (T.sucᵢ T.zeroᵢ) x) (T.pair y z)) T.zeroᵢ = refl
horizontalSupport (T.pair (T.pair (T.sucᵢ T.zeroᵢ) x) (T.pair y z)) (T.sucᵢ T.zeroᵢ) = refl
horizontalSupport (T.pair (T.pair (T.sucᵢ T.zeroᵢ) x) (T.pair y z)) (T.sucᵢ (T.sucᵢ T.zeroᵢ)) = refl
horizontalSupport (T.pair (T.pair (T.sucᵢ T.zeroᵢ) x) (T.pair y z)) (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))) = refl
horizontalSupport (T.pair (T.pair (T.sucᵢ T.zeroᵢ) x) (T.pair y z)) (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ)))) = refl
horizontalSupport (T.pair (T.pair (T.sucᵢ T.zeroᵢ) x) (T.pair y z)) (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))))) = refl
horizontalSupport (T.pair (T.pair (T.sucᵢ (T.sucᵢ T.zeroᵢ)) x) (T.pair y z)) T.zeroᵢ = refl
horizontalSupport (T.pair (T.pair (T.sucᵢ (T.sucᵢ T.zeroᵢ)) x) (T.pair y z)) (T.sucᵢ T.zeroᵢ) = refl
horizontalSupport (T.pair (T.pair (T.sucᵢ (T.sucᵢ T.zeroᵢ)) x) (T.pair y z)) (T.sucᵢ (T.sucᵢ T.zeroᵢ)) = refl
horizontalSupport (T.pair (T.pair (T.sucᵢ (T.sucᵢ T.zeroᵢ)) x) (T.pair y z)) (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))) = refl
horizontalSupport (T.pair (T.pair (T.sucᵢ (T.sucᵢ T.zeroᵢ)) x) (T.pair y z)) (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ)))) = refl
horizontalSupport (T.pair (T.pair (T.sucᵢ (T.sucᵢ T.zeroᵢ)) x) (T.pair y z)) (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))))) = refl
horizontalSupport (T.pair (T.pair (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))) x) (T.pair y z)) T.zeroᵢ = refl
horizontalSupport (T.pair (T.pair (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))) x) (T.pair y z)) (T.sucᵢ T.zeroᵢ) = refl
horizontalSupport (T.pair (T.pair (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))) x) (T.pair y z)) (T.sucᵢ (T.sucᵢ T.zeroᵢ)) = refl
horizontalSupport (T.pair (T.pair (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))) x) (T.pair y z)) (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))) = refl
horizontalSupport (T.pair (T.pair (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))) x) (T.pair y z)) (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ)))) = refl
horizontalSupport (T.pair (T.pair (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))) x) (T.pair y z)) (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))))) = refl

-- Actual mixed plaquette has two horizontal links at the same origin
-- (different compact layers), and vertical links at x and x+mu.
mixedSupport : (x : R.FineSite) (a : T.Axis4) →
  and (allowed (mixedSector x a) (bondSector (T.pair x a)))
    (and (allowed (mixedSector x a) (spatialSector (timeOf x)))
      (allowed (mixedSector x a) (spatialSector (timeOf (B.positiveStep x a))))) ≡ true
mixedSupport (T.pair (T.pair T.zeroᵢ x) (T.pair y z)) T.zeroᵢ = refl
mixedSupport (T.pair (T.pair T.zeroᵢ x) (T.pair y z)) (T.sucᵢ T.zeroᵢ) = refl
mixedSupport (T.pair (T.pair T.zeroᵢ x) (T.pair y z)) (T.sucᵢ (T.sucᵢ T.zeroᵢ)) = refl
mixedSupport (T.pair (T.pair T.zeroᵢ x) (T.pair y z)) (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))) = refl
mixedSupport (T.pair (T.pair (T.sucᵢ T.zeroᵢ) x) (T.pair y z)) T.zeroᵢ = refl
mixedSupport (T.pair (T.pair (T.sucᵢ T.zeroᵢ) x) (T.pair y z)) (T.sucᵢ T.zeroᵢ) = refl
mixedSupport (T.pair (T.pair (T.sucᵢ T.zeroᵢ) x) (T.pair y z)) (T.sucᵢ (T.sucᵢ T.zeroᵢ)) = refl
mixedSupport (T.pair (T.pair (T.sucᵢ T.zeroᵢ) x) (T.pair y z)) (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))) = refl
mixedSupport (T.pair (T.pair (T.sucᵢ (T.sucᵢ T.zeroᵢ)) x) (T.pair y z)) T.zeroᵢ = refl
mixedSupport (T.pair (T.pair (T.sucᵢ (T.sucᵢ T.zeroᵢ)) x) (T.pair y z)) (T.sucᵢ T.zeroᵢ) = refl
mixedSupport (T.pair (T.pair (T.sucᵢ (T.sucᵢ T.zeroᵢ)) x) (T.pair y z)) (T.sucᵢ (T.sucᵢ T.zeroᵢ)) = refl
mixedSupport (T.pair (T.pair (T.sucᵢ (T.sucᵢ T.zeroᵢ)) x) (T.pair y z)) (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))) = refl
mixedSupport (T.pair (T.pair (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))) x) (T.pair y z)) T.zeroᵢ = refl
mixedSupport (T.pair (T.pair (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))) x) (T.pair y z)) (T.sucᵢ T.zeroᵢ) = refl
mixedSupport (T.pair (T.pair (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))) x) (T.pair y z)) (T.sucᵢ (T.sucᵢ T.zeroᵢ)) = refl
mixedSupport (T.pair (T.pair (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))) x) (T.pair y z)) (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))) = refl

reverseSector : Sector → Sector
reverseSector boundary = boundary
reverseSector positive = negative
reverseSector negative = positive

spatialReflect : (x : R.FineSite) →
  spatialSector (timeOf (R.reflectFineSite x)) ≡ reverseSector (spatialSector (timeOf x))
spatialReflect (T.pair (T.pair T.zeroᵢ x) (T.pair y z)) = refl
spatialReflect (T.pair (T.pair (T.sucᵢ T.zeroᵢ) x) (T.pair y z)) = refl
spatialReflect (T.pair (T.pair (T.sucᵢ (T.sucᵢ T.zeroᵢ)) x) (T.pair y z)) = refl
spatialReflect (T.pair (T.pair (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))) x) (T.pair y z)) = refl

temporalReflect : (x : R.FineSite) →
  temporalSector (timeOf (B.negativeStep (R.reflectFineSite x) T.zeroᵢ)) ≡
  reverseSector (temporalSector (timeOf x))
temporalReflect (T.pair (T.pair T.zeroᵢ x) (T.pair y z)) = refl
temporalReflect (T.pair (T.pair (T.sucᵢ T.zeroᵢ) x) (T.pair y z)) = refl
temporalReflect (T.pair (T.pair (T.sucᵢ (T.sucᵢ T.zeroᵢ)) x) (T.pair y z)) = refl
temporalReflect (T.pair (T.pair (T.sucᵢ (T.sucᵢ (T.sucᵢ T.zeroᵢ))) x) (T.pair y z)) = refl

-- A literal path word only depends on its positive-bond support.
-- This consumes the actual noncommuting group operations.
data Supported (s : Sector) : R.FineSite → List W.SignedAxis4 → Set where
  done : ∀ {x} → Supported s x []
  more : ∀ {x d ds} → allowed s (bondSector (positiveLabel x d)) ≡ true →
    Supported s (B.walkStep x d) ds → Supported s x (d ∷ ds)

andLeft : (a b : Bool) → and a b ≡ true → a ≡ true
andLeft true b eq = refl
andLeft false b ()

andRight : (a b : Bool) → and a b ≡ true → b ≡ true
andRight true b eq = eq
andRight false b ()

supportWitness : (s : Sector) (x : R.FineSite) (ds : List W.SignedAxis4) →
  pathSupport s x ds ≡ true → Supported s x ds
supportWitness s x [] eq = done
supportWitness s x (d ∷ ds) eq = more (andLeft _ _ eq)
  (supportWitness s (B.walkStep x d) ds (andRight _ _ eq))

module _ {Link : Set} (group : B.ExactLinkGroup Link) where
  Field : Set
  Field = B.PeriodicBondField 3 Link

  agree : Sector → Field → Field → Set
  agree s u v = (b : T.PositiveBond 4) → allowed s (bondSector b) ≡ true → u b ≡ v b

  orientedCong : (s : Sector) (u v : Field) → agree s u v →
    (x : R.FineSite) (d : W.SignedAxis4) →
    allowed s (bondSector (positiveLabel x d)) ≡ true →
    B.orientedLinkBase group u x d ≡ B.orientedLinkBase group v x d
  orientedCong s u v eq x (T.pair a true) ok = eq (T.pair x a) ok
  orientedCong s u v eq x (T.pair a false) ok =
    cong (B.inverse group) (eq (T.pair (B.negativeStep x a) a) ok)

  word : Field → R.FineSite → List W.SignedAxis4 → Link
  word u x [] = B.identity group
  word u x (d ∷ ds) = B.multiply group (B.orientedLinkBase group u x d)
    (word u (B.walkStep x d) ds)

  wordLocal : (s : Sector) (u v : Field) → agree s u v →
    (x : R.FineSite) (ds : List W.SignedAxis4) → Supported s x ds →
    word u x ds ≡ word v x ds
  wordLocal s u v eq x [] done = refl
  wordLocal s u v eq x (d ∷ ds) (more ok rest) =
    cong₂ (B.multiply group) (orientedCong s u v eq x d ok)
      (wordLocal s u v eq (B.walkStep x d) ds rest)

  plaquetteLocal : (u v : Field) (x : R.FineSite) (p : P.PositivePlane4) →
    agree (planeSector x p) u v →
    word u x (B.plaquetteBoundaryDirections p) ≡ word v x (B.plaquetteBoundaryDirections p)
  plaquetteLocal u v x p eq =
    wordLocal (planeSector x p) u v eq x (B.plaquetteBoundaryDirections p)
      (supportWitness _ _ _ (horizontalSupport x p))
