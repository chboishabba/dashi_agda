module DASHI.Programmes.RTXTransportRepresentationExact where

-- Finite algebra shared by the cited transport representations. Not an
-- implementation of their full reconstruction/training algorithms.
-- Attribution: see DashiRTXTransportRepresentationSourcesExact.
open import DASHI.Core.Prelude
import DASHI.Core.QueryIndexedProjectionAdequacyExact as Q

-- Fixed lighting coordinates: scalar transfer rows, and material-product
-- terms after the geometric path has been acquired. Merge only terms with
-- identical source and scalar material product.
mergeCoefficients : ∀ a b x → (a + b) * x ≡ a * x + b * x
mergeCoefficients a b x = *-distribʳ-+ x a b

materialMerge : ∀ a b e m →
  (a + b) * (e * m) ≡ a * (e * m) + b * (e * m)
materialMerge a b e m = mergeCoefficients a b (e * m)

dot : List (Nat × Nat) → Nat
dot [] = zero
dot ((w , e) ∷ xs) = w * e + dot xs

mergeRowHead : ∀ a b x xs →
  dot (((a + b) , x) ∷ xs) ≡ dot ((a , x) ∷ (b , x) ∷ xs)
mergeRowHead a b x xs =
  trans (cong (λ z → z + dot xs) (mergeCoefficients a b x))
        (+-assoc (a * x) (b * x) (dot xs))

-- An ordered layer is an affine radiance operator. NeRF sample
-- transmittance and 3DGS alpha factors reduce to this same algebra once
-- their coefficients are fixed. Nat is the exact numerator carrier;
-- physical normalization and projected depth support are separate.
record Affine : Set where
  constructor affine
  field
    colour transmission : Nat
open Affine public

apply : Affine → Nat → Nat
apply (affine c t) x = c + t * x

then : Affine → Affine → Affine
then (affine c t) (affine d u) = affine (c + t * d) (t * u)

thenExact : ∀ a b x → apply (then a b) x ≡ apply a (apply b x)
thenExact (affine c t) (affine d u) x
  rewrite *-distribˡ-+ t d (u * x)
        | sym (*-assoc t u x)
        | +-assoc c (t * d) ((t * u) * x) = refl

-- Regroup ordered prefixes without changing the applied observation.
thenAssocAt : ∀ a b c x →
  apply (then (then a b) c) x ≡ apply (then a (then b c)) x
thenAssocAt a b c x =
  trans (thenExact (then a b) c x)
    (trans (thenExact a b (apply c x))
      (sym (trans (thenExact a (then b c) x)
                 (cong (apply a) (thenExact b c x)))))

-- Zero transmission extinguishes all downstream differences.
opaqueTail : ∀ c x y → apply (affine c 0) x ≡ apply (affine c 0) y
opaqueTail c x y = refl

-- Homogeneous exact numerator/denominator representation used by Rust.
record Block : Set where
  constructor block
  field
    C T D : Nat
open Block public

combine : Block → Block → Block
combine (block c t d) (block e u f) =
  block (c * f + t * e) (t * u) (d * f)

numerator : Block → Nat → Nat → Nat
numerator (block c t d) n k = c * k + t * n

denominator : Block → Nat → Nat
denominator (block c t d) k = d * k

-- Exact homogeneous composition (single division only at readout).
composeNumerator : ∀ a b n k →
  numerator (combine a b) n k ≡
  numerator a (numerator b n k) (denominator b k)
composeNumerator (block c t d) (block e u f) n k
  rewrite *-distribʳ-+ k (c * f) (t * e)
        | *-distribˡ-+ t (e * k) (u * n)
        | sym (*-assoc c f k)
        | sym (*-assoc t e k)
        | sym (*-assoc t u n)
        | +-assoc ((c * f) * k) ((t * e) * k) ((t * u) * n) = refl

composeDenominator : ∀ a b k →
  denominator (combine a b) k ≡ denominator a (denominator b k)
composeDenominator (block c t d) (block e u f) k = *-assoc d f k

-- Order is not a commutative quotient: two opaque layers with distinct
-- radiance have distinct outputs under reversal.
orderMatters :
  apply (then (affine 1 0) (affine 2 0)) 0 ≡
  apply (then (affine 2 0) (affine 1 0)) 0 → ⊥
orderMatters ()

-- Concrete baked-radiance counterexample: both transfer rows produce the
-- same training observation at (1,0). The relighting query at (0,1)
-- separates them. Reuse the canonical query-indexed factorisation owner.
data Scene : Set where left right : Scene
data Query : Set where training relight : Query

answer : Query → Scene → Nat
answer training left = 1
answer training right = 1
answer relight left = 0
answer relight right = 1

baked : Scene → Nat
baked = answer training

semantics : Q.QuerySemantics Scene Query Nat
semantics = Q.querySemantics answer

bakedTrainingAdequate : Q.AdequateFor baked semantics training
bakedTrainingAdequate =
  Q.factorsForQuery {project = baked} {semantics = semantics} {query = training}
    (λ x → x) (λ s → refl)

relightDefect : Q.QueryAdequacyDefect baked semantics relight
relightDefect =
  Q.queryAdequacyDefect {project = baked} {semantics = semantics} {query = relight}
    left right refl (λ ())

bakedNotRelightable : Q.AdequateFor baked semantics relight → ⊥
bakedNotRelightable =
  Q.queryAdequacyDefectBlocksFactorisation
    {project = baked} {semantics = semantics} {query = relight} relightDefect

-- Two perpendicular axis mirrors commute as endpoint maps, yet aperture
-- order is not determined by that endpoint. Actual rational hit order for
-- o=(0,0,0), d=(6,8,10), planes x=4, y=4: 4/8 < 4/6.
-- This finite cross-product witness is about the word, not a generic
-- theorem about arbitrary mirror normals.
data Word : Set where yx xy : Word
endpoint : Word → Nat × Nat
endpoint yx = 8 , 8
endpoint xy = 8 , 8

orderedHit : Word → Bool
orderedHit yx = (4 * 6) ≤ᵇ (4 * 8)
orderedHit xy = (4 * 8) ≤ᵇ (4 * 6)

sameEndpoint : endpoint yx ≡ endpoint xy
sameEndpoint = refl

differentApertureOrder : orderedHit yx ≡ orderedHit xy → ⊥
differentApertureOrder ()

-- Scalar material products admit adjacent permutations. This does not
-- permit permutation of geometric events or matrix-valued BRDF factors.
product : List Nat → Nat
product [] = 1
product (a ∷ as) = a * product as

swapScalars : ∀ a b as → product (a ∷ b ∷ as) ≡ product (b ∷ a ∷ as)
swapScalars a b as =
  trans (sym (*-assoc a b (product as)))
    (trans (cong (λ v → v * product as) (*-comm a b))
           (*-assoc b a (product as)))

-- Nonnegative cross-product ordering of positive-denominator events.
-- For the finite mirror example the two hits compare by 24 < 32.
-- Whole-tile admission additionally needs the signed affine-extrema
-- theorem and exact integer rectangle predicate correspondence.
firstMirrorWitness : (4 * 6) ≤ (4 * 8)
firstMirrorWitness = ≤-step (≤-step (≤-step (≤-step
                     (≤-step (≤-step (≤-step (≤-step ≤-refl)))))))

-- Affine extrema over a closed integer rectangle, in its oriented chart.
-- Translate x,y to offsets from the lower endpoints. A negative slope
-- is represented by distance from the upper endpoint, so every
-- coefficient in the following span is nonnegative. The signed minimum
-- is represented by the difference base - cut. This avoids division,
-- and pays the actual all/none inequality rather than sampling a
-- composite visibility predicate at the corners.
data Sense : Set where increasing decreasing : Sense

orientedCoordinate : Sense → Nat → Nat → Nat
orientedCoordinate increasing width x = x
orientedCoordinate decreasing width x = width ∸ x

minusBound : ∀ m n → m ∸ n ≤ m
minusBound m zero = ≤-refl
minusBound zero (suc n) = z≤n
minusBound (suc m) (suc n) = ≤-step (minusBound m n)

coordinateBound : ∀ s width x → x ≤ width →
  orientedCoordinate s width x ≤ width
coordinateBound increasing width x p = p
coordinateBound decreasing width x p = minusBound width x

scaleBound : ∀ k {x y} → x ≤ y → k * x ≤ k * y
scaleBound zero p = z≤n
scaleBound (suc k) p = +-mono-≤ p (scaleBound k p)

span : Nat → Nat → Nat → Sense → Sense → Nat → Nat → Nat → Nat → Nat
span base a b sx sy w h x y =
  (base + a * orientedCoordinate sx w x) + b * orientedCoordinate sy h y

minimumBound : ∀ base a b sx sy w h x y →
  base ≤ span base a b sx sy w h x y
minimumBound base a b sx sy w h x y =
  ≤-trans
    (m≤m+n base (a * orientedCoordinate sx w x))
    (m≤m+n (base + a * orientedCoordinate sx w x)
           (b * orientedCoordinate sy h y))

maximumBound : ∀ base a b sx sy w h x y →
  x ≤ w → y ≤ h →
  span base a b sx sy w h x y ≤ (base + a * w) + b * h
maximumBound base a b sx sy w h x y px py =
  +-mono-≤
    (+-mono-≤ ≤-refl (scaleBound a (coordinateBound sx w x px)))
    (scaleBound b (coordinateBound sy h y py))

-- All rays in the integer rectangle satisfy the non-strict predicate
-- if its oriented minimum does; if its maximum fails, none satisfy.
allHalfplane : ∀ cut base a b sx sy w h x y →
  cut ≤ base → cut ≤ span base a b sx sy w h x y
allHalfplane cut base a b sx sy w h x y p =
  ≤-trans p (minimumBound base a b sx sy w h x y)

noneHalfplane : ∀ cut base a b sx sy w h x y →
  x ≤ w → y ≤ h →
  (base + a * w) + b * h < cut →
  span base a b sx sy w h x y < cut
noneHalfplane cut base a b sx sy w h x y px py p =
  ≤-trans (s≤s (maximumBound base a b sx sy w h x y px py)) p
