module DASHI.Programmes.RTXRegionalTransferExact where

-- Nonnegative translated endpoint coordinates: weighted segment footprint
-- containment and finite sum enclosure. Geometric translation and actual
-- radiometric integration/machine correspondence remain separate.
open import DASHI.Core.Prelude
import DASHI.Programmes.RTXTransportRepresentationExact as R

mix : Nat → Nat → Nat → Nat → Nat
mix p q x y = p * x + q * y

mixMono : ∀ p q {x X y Y} → x ≤ X → y ≤ Y →
  mix p q x y ≤ mix p q X Y
mixMono p q a b = +-mono-≤ (R.scaleBound p a) (R.scaleBound q b)

mixEnclosure : ∀ p q {a x A b y B} →
  a ≤ x → x ≤ A → b ≤ y → y ≤ B →
  (mix p q a b ≤ mix p q x y) × (mix p q x y ≤ mix p q A B)
mixEnclosure p q ax xA by yB = mixMono p q ax by , mixMono p q xA yB

-- If the footprint lies in a block interval, every projected endpoint
-- pair does too. Apply once per transverse coordinate.
blockContains : ∀ p q {lo hi a A b B x y} →
  lo ≤ mix p q a b → mix p q A B ≤ hi →
  a ≤ x → x ≤ A → b ≤ y → y ≤ B →
  (lo ≤ mix p q x y) × (mix p q x y ≤ hi)
blockContains p q l h ax xA by yB =
  ≤-trans l (mixMono p q ax by) , ≤-trans (mixMono p q xA yB) h

-- Actual finite leaf enclosure fold; does not assume continuum integral.
record Enclosed : Set where
  constructor enclosed
  field
    low value high : Nat
    lower : low ≤ value
    upper : value ≤ high
open Enclosed

plus : Enclosed → Enclosed → Enclosed
plus (enclosed l x h a b) (enclosed m y k c d) =
  enclosed (l + m) (x + y) (h + k) (+-mono-≤ a c) (+-mono-≤ b d)

sumEnclosed : List Enclosed → Enclosed
sumEnclosed [] = enclosed 0 0 0 ≤-refl ≤-refl
sumEnclosed (a ∷ as) = plus a (sumEnclosed as)

sumLower : ∀ as → low (sumEnclosed as) ≤ value (sumEnclosed as)
sumLower as = lower (sumEnclosed as)

sumUpper : ∀ as → value (sumEnclosed as) ≤ high (sumEnclosed as)
sumUpper as = upper (sumEnclosed as)


-- Nonnegative mass-weighted transfer. Existing geometric min/max bounds
-- apply to each point, but the source need not be constant in the cell.
-- The only source statistic needed for this enclosure is its total mass.
-- Rational quadrature, outward division and continuum integration are
-- separate from this exact numerator-level result.
record MassPoint (lo hi : Nat) : Set where
  constructor massPoint
  field
    mass weight : Nat
    weightLower : lo ≤ weight
    weightUpper : weight ≤ hi
open MassPoint

massTotal : ∀ {lo hi} → List (MassPoint lo hi) → Nat
massTotal [] = 0
massTotal (p ∷ ps) = mass p + massTotal ps

weightedTotal : ∀ {lo hi} → List (MassPoint lo hi) → Nat
weightedTotal [] = 0
weightedTotal (p ∷ ps) = mass p * weight p + weightedTotal ps

massLower : ∀ lo hi (ps : List (MassPoint lo hi)) →
  massTotal ps * lo ≤ weightedTotal ps
massLower lo hi [] = ≤-refl
massLower lo hi (p ∷ ps)
  rewrite R.mergeCoefficients (mass p) (massTotal ps) lo =
    +-mono-≤ (R.scaleBound (mass p) (weightLower p))
             (massLower lo hi ps)

massUpper : ∀ lo hi (ps : List (MassPoint lo hi)) →
  weightedTotal ps ≤ massTotal ps * hi
massUpper lo hi [] = ≤-refl
massUpper lo hi (p ∷ ps)
  rewrite R.mergeCoefficients (mass p) (massTotal ps) hi =
    +-mono-≤ (R.scaleBound (mass p) (weightUpper p))
             (massUpper lo hi ps)

massEnclosure : ∀ lo hi (ps : List (MassPoint lo hi)) → Enclosed
massEnclosure lo hi ps =
  enclosed (massTotal ps * lo) (weightedTotal ps) (massTotal ps * hi)
    (massLower lo hi ps) (massUpper lo hi ps)



-- Pointwise budget fold for a joint receiver/source frontier.
-- Each receiver selects exactly one child at receiver splits and sums
-- all source children at source splits. Actual geometric partition and
-- outward division remain native/physical correspondence obligations.
record Budgeted : Set where
  constructor budgeted
  field
    interval : Enclosed
    allowance : Nat
    widthBound : high interval ≤ low interval + allowance
open Budgeted

shuffleAdd : ∀ a b c d →
  (a + b) + (c + d) ≡ (a + c) + (b + d)
shuffleAdd a b c d =
  trans (+-assoc a b (c + d))
    (trans (cong (a +_)
      (trans (sym (+-assoc b c d))
        (trans (cong (_+ d) (+-comm b c)) (+-assoc c b d))))
      (sym (+-assoc a c (b + d))))

addBudgeted : Budgeted → Budgeted → Budgeted
addBudgeted a b =
  budgeted (plus (interval a) (interval b)) (allowance a + allowance b)
    (≤-trans (+-mono-≤ (widthBound a) (widthBound b))
      (≤-reflexive (shuffleAdd (low (interval a)) (allowance a)
                              (low (interval b)) (allowance b))))

sumBudgeted : List Budgeted → Budgeted
sumBudgeted [] = budgeted (enclosed 0 0 0 ≤-refl ≤-refl) 0 ≤-refl
sumBudgeted (a ∷ as) = addBudgeted a (sumBudgeted as)

-- The boolean is the supplied geometric selection for this receiver.
-- Source splits add; receiver splits do not duplicate their contribution.
data PointwiseCut : Set where
  retained : Budgeted → PointwiseCut
  sourceSplit : PointwiseCut → PointwiseCut → PointwiseCut
  receiverSplit : Bool → PointwiseCut → PointwiseCut → PointwiseCut

evaluateCut : PointwiseCut → Budgeted
evaluateCut (retained a) = a
evaluateCut (sourceSplit a b) = addBudgeted (evaluateCut a) (evaluateCut b)
evaluateCut (receiverSplit true a b) = evaluateCut a
evaluateCut (receiverSplit false a b) = evaluateCut b

cutAdmitted : ∀ (c : PointwiseCut) (t : Nat) →
  allowance (evaluateCut c) ≤ t →
  high (interval (evaluateCut c)) ≤ low (interval (evaluateCut c)) + t
cutAdmitted c t p = ≤-trans (widthBound (evaluateCut c)) (+-mono-≤ ≤-refl p)
