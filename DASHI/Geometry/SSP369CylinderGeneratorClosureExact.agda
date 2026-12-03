module DASHI.Geometry.SSP369CylinderGeneratorClosureExact where

-- Cut76: transport literal grid generators, not palette permutations,
-- to the existing native path operator. Pullback convention throughout.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Empty using (⊥)
open import Data.Vec using (Vec) renaming ([] to vnil; _∷_ to _vcons_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_)
import Data.Rational.Properties as RP
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:=_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym)
import DASHI.Foundations.RecursiveRadixHypervoxel as H
import DASHI.Geometry.SSP369CylinderPathChartExact as C
import DASHI.Foundations.SSPTritCarrier as Trit
import DASHI.Reasoning.Trialectic369RubikRefinementExact as Rubik
import DASHI.Reasoning.Dialectic27S3PresentationVsGridAutomorphismExact as Positions
import DASHI.Topology.TernaryCylinderPantsGeometryExact as Pants
import DASHI.Topology.TernaryPantsFrontierExact as Frontier
import DASHI.Combinatorics.GraphColouring369PantsGridAdjacencyExact as Grid
open import DASHI.Geometry.SSP369CylinderPathOperatorExact
open import DASHI.Geometry.SSP369CylinderFactorContractionExact
open H using (Axis3; axis-low; axis-mid; axis-high; address-root; address-refine; block-cons; block-root)

axisReflect : Axis3 → Axis3
axisReflect a = Rubik.tritToAxis3 (Positions.reflectPosition (Rubik.axis3ToTrit a))

axisRotate : Axis3 → Axis3
axisRotate a = Rubik.tritToAxis3 (Positions.rotatePosition (Rubik.axis3ToTrit a))

axisCong : ∀ (f g : Axis3 → ℚ) → (∀ a → f a ≡ g a) →
  ∀ a → axisLap f a ≡ axisLap g a
axisCong f g eq a =
  sumCong _ _ (λ b → cong₂ diff (eq a) (eq b)) (axisNeighbours a)

axisReflectCommutes : ∀ (f : Axis3 → ℚ) a →
  axisLap (λ x → f (axisReflect x)) a ≡ axisLap f (axisReflect a)
axisReflectCommutes f axis-low = refl
axisReflectCommutes f axis-high = refl
axisReflectCommutes f axis-mid =
  solve 3 (λ a b c → a :+ (b :+ c) := b :+ (a :+ c))
    refl (diff (f axis-mid) (f axis-high)) (diff (f axis-mid) (f axis-low)) 0ℚ

-- The original cyclic position action really fails to commute, not
-- merely fails an adjacency label. Delta at low is a concrete witness.
deltaLow : Axis3 → ℚ
deltaLow axis-low = 1ℚ
deltaLow axis-mid = 0ℚ
deltaLow axis-high = 0ℚ

rotationFails : (∀ (f : Axis3 → ℚ) a →
  axisLap (λ x → f (axisRotate x)) a ≡ axisLap f (axisRotate a)) → ⊥
rotationFails h with h deltaLow axis-mid
... | ()

-- Every native commuting coordinate map lifts over the next unchanged
-- axis. This is a theorem on the literal recursive path Laplacian.
Commutes : ∀ {n} → (Site n → Site n) → Set
Commutes g = ∀ f p → lap (λ q → f (g q)) p ≡ lap f (g p)

lift : ∀ {n} → (Site n → Site n) → Site (suc n) → Site (suc n)
lift g (address-refine p (block-cons a block-root)) = append (g p) a

liftCommutes : ∀ {n} (g : Site n → Site n) → Commutes g → Commutes (lift g)
liftCommutes g h f (address-refine p (block-cons a block-root)) =
  cong (_+ axisLap (λ b → f (append (g p) b)) a)
    (h (λ q → f (append q a)) p)

lastReflect : ∀ {n} → Site (suc n) → Site (suc n)
lastReflect (address-refine p (block-cons a block-root)) = append p (axisReflect a)

lastReflectCommutes : ∀ {n} → Commutes (lastReflect {n})
lastReflectCommutes f (address-refine p (block-cons a block-root)) =
  cong (lap (λ q → f (append q (axisReflect a))) p +_)
    (axisReflectCommutes (λ b → f (append p b)) a)

swapLast : ∀ {n} → Site (suc (suc n)) → Site (suc (suc n))
swapLast (address-refine (address-refine p (block-cons a block-root))
                         (block-cons b block-root)) = append (append p b) a

swapLastCommutes : ∀ {n} → Commutes (swapLast {n})
swapLastCommutes f (address-refine (address-refine p (block-cons a block-root))
                                  (block-cons b block-root)) =
  solve 3 (λ x y z → (x :+ y) :+ z := (x :+ z) :+ y)
    refl (lap (λ q → f (append (append q b) a)) p)
         (axisLap (λ x → f (append (append p b) x)) a)
         (axisLap (λ y → f (append (append p y) a)) b)

idCommutes : ∀ {n} → Commutes (λ (p : Site n) → p)
idCommutes f p = refl

composeCommutes : ∀ {n} (g h : Site n → Site n) →
  Commutes g → Commutes h → Commutes (λ p → g (h p))
composeCommutes g h cg ch f p =
  trans (ch (λ q → f (g q)) p) (cg f (h p))

shiftCommutes : ∀ {n} (g : Site n → Site n) → Commutes g →
  ∀ f p → shift (λ q → f (g q)) p ≡ shift f (g p)
shiftCommutes g h f p = cong (diff (three * f (g p))) (h f p)

iterateCommutes : ∀ {n} (g : Site n → Site n) → Commutes g →
  ∀ t f p → iterate t (λ q → f (g q)) p ≡ iterate t f (g p)
iterateCommutes g h zero f p = refl
iterateCommutes g h (suc t) f p =
  trans (shiftCong (iterate t (λ q → f (g q))) (λ q → iterate t f (g q))
    (iterateCommutes g h t f) p)
    (shiftCommutes g h (iterate t f) p)

-- The original depth-three pants generators, through Cut70's chart.
swapXY : Site 3 → Site 3
swapXY = lift swapLast

rotateXYZ : Site 3 → Site 3
rotateXYZ p = swapLast (swapXY p)

swapXYCommutes : Commutes swapXY
swapXYCommutes = liftCommutes swapLast swapLastCommutes

rotateXYZCommutes : Commutes rotateXYZ
rotateXYZCommutes = composeCommutes swapLast swapXY swapLastCommutes swapXYCommutes

flipY : Site 3 → Site 3
flipY = lift lastReflect

flipYCommutes : Commutes flipY
flipYCommutes = liftCommutes lastReflect lastReflectCommutes

pantsSwapExact : ∀ p →
  C.pantsToRadix (Grid.swapPantsXY p) ≡ swapXY (C.pantsToRadix p)
pantsSwapExact (a vcons b vcons c vcons vnil) = refl

pantsRotateExact : ∀ p →
  C.pantsToRadix (Grid.rotatePants p) ≡ rotateXYZ (C.pantsToRadix p)
pantsRotateExact (a vcons b vcons c vcons vnil) = refl

pantsFlipExact : ∀ p →
  C.pantsToRadix (Grid.flipSecondPants p) ≡ flipY (C.pantsToRadix p)
pantsFlipExact (a vcons Pants.slot3 vcons c vcons vnil) = refl
pantsFlipExact (a vcons Pants.slot6 vcons c vcons vnil) = refl
pantsFlipExact (a vcons Pants.slot9 vcons c vcons vnil) = refl

-- Actual original S3 action rather than a new group code.
nativeS3 : Grid.S3CoordinatePermutation → Site 3 → Site 3
nativeS3 Grid.permutationABC p = p
nativeS3 Grid.permutationBCA p = rotateXYZ p
nativeS3 Grid.permutationCAB p = rotateXYZ (rotateXYZ p)
nativeS3 Grid.permutationBAC p = swapXY p
nativeS3 Grid.permutationCBA p = swapXY (rotateXYZ p)
nativeS3 Grid.permutationACB p = swapXY (rotateXYZ (rotateXYZ p))

nativeS3Commutes : ∀ g → Commutes (nativeS3 g)
nativeS3Commutes Grid.permutationABC = idCommutes
nativeS3Commutes Grid.permutationBCA = rotateXYZCommutes
nativeS3Commutes Grid.permutationCAB =
  composeCommutes rotateXYZ rotateXYZ rotateXYZCommutes rotateXYZCommutes
nativeS3Commutes Grid.permutationBAC = swapXYCommutes
nativeS3Commutes Grid.permutationCBA =
  composeCommutes swapXY rotateXYZ swapXYCommutes rotateXYZCommutes
nativeS3Commutes Grid.permutationACB =
  composeCommutes swapXY (λ p → rotateXYZ (rotateXYZ p)) swapXYCommutes
    (composeCommutes rotateXYZ rotateXYZ rotateXYZCommutes rotateXYZCommutes)

nativeS3PantsExact : ∀ g (p : Frontier.PantsPath 3) →
  C.pantsToRadix (Grid.actS3Pants g p) ≡ nativeS3 g (C.pantsToRadix p)
nativeS3PantsExact Grid.permutationABC p = refl
nativeS3PantsExact Grid.permutationBCA p = pantsRotateExact p
nativeS3PantsExact Grid.permutationCAB p =
  trans (pantsRotateExact (Grid.rotatePants p)) (cong rotateXYZ (pantsRotateExact p))
nativeS3PantsExact Grid.permutationBAC p = pantsSwapExact p
nativeS3PantsExact Grid.permutationCBA p =
  trans (pantsSwapExact (Grid.rotatePants p)) (cong swapXY (pantsRotateExact p))
nativeS3PantsExact Grid.permutationACB p =
  trans (pantsSwapExact (Grid.rotatePants (Grid.rotatePants p)))
    (cong swapXY (trans (pantsRotateExact (Grid.rotatePants p)) (cong rotateXYZ (pantsRotateExact p))))

-- Pullbacks of product sources: even a noncommuting local palette
-- action preserves one supplied product term. No rank-growth claim
-- for alternating it with global multipliers.
mapLastFactor : ∀ {n} → (Axis3 → Axis3) → Factors (suc n) → Factors (suc n)
mapLastFactor g (snoc f u) = snoc f (λ a → u (g a))

mapLast : ∀ {n} → (Axis3 → Axis3) → Site (suc n) → Site (suc n)
mapLast g (address-refine p (block-cons a block-root)) = append p (g a)

mapLastFactorExact : ∀ {n} g (f : Factors (suc n)) p →
  factorField (mapLastFactor g f) p ≡ factorField f (mapLast g p)
mapLastFactorExact g (snoc f u) (address-refine p (block-cons a block-root)) = refl

swapLastFactor : ∀ {n} → Factors (suc (suc n)) → Factors (suc (suc n))
swapLastFactor (snoc (snoc f u) v) = snoc (snoc f v) u

swapLastFactorExact : ∀ {n} (f : Factors (suc (suc n))) p →
  factorField (swapLastFactor f) p ≡ factorField f (swapLast p)
swapLastFactorExact (snoc (snoc f u) v)
  (address-refine (address-refine p (block-cons a block-root)) (block-cons b block-root)) =
  trans (RP.*-assoc (factorField f p) (v a) (u b))
    (trans (cong (factorField f p *_) (RP.*-comm (v a) (u b)))
      (sym (RP.*-assoc (factorField f p) (u b) (v a))))

liftFactor : ∀ {n} → (Factors n → Factors n) → Factors (suc n) → Factors (suc n)
liftFactor g (snoc f u) = snoc (g f) u

liftFactorExact : ∀ {n} (g : Site n → Site n) (G : Factors n → Factors n) →
  (∀ f p → factorField (G f) p ≡ factorField f (g p)) →
  ∀ f p → factorField (liftFactor G f) p ≡ factorField f (lift g p)
liftFactorExact g G eq (snoc f u) (address-refine p (block-cons a block-root)) =
  cong (_* u a) (eq f p)


-- Contravariant factor transport: composing coordinate maps needs
-- the reverse order on the source-factor maps.
composeFactorExact : ∀ {n} (g h : Site n → Site n)
  (G J : Factors n → Factors n) →
  (∀ f p → factorField (G f) p ≡ factorField f (g p)) →
  (∀ f p → factorField (J f) p ≡ factorField f (h p)) →
  ∀ f p → factorField (J (G f)) p ≡ factorField f (g (h p))
composeFactorExact g h G J hg hj f p =
  trans (hj (G f) p) (hg f (h p))

swapXYFactor : Factors 3 → Factors 3
swapXYFactor = liftFactor swapLastFactor

swapXYFactorExact : ∀ f p → factorField (swapXYFactor f) p ≡ factorField f (swapXY p)
swapXYFactorExact = liftFactorExact swapLast swapLastFactor swapLastFactorExact

rotateXYZFactor : Factors 3 → Factors 3
rotateXYZFactor f = swapXYFactor (swapLastFactor f)

rotateXYZFactorExact : ∀ f p → factorField (rotateXYZFactor f) p ≡ factorField f (rotateXYZ p)
rotateXYZFactorExact = composeFactorExact swapLast swapXY swapLastFactor swapXYFactor
  swapLastFactorExact swapXYFactorExact

flipYFactor : Factors 3 → Factors 3
flipYFactor = liftFactor (mapLastFactor axisReflect)

flipYFactorExact : ∀ f p → factorField (flipYFactor f) p ≡ factorField f (flipY p)
flipYFactorExact = liftFactorExact lastReflect (mapLastFactor axisReflect)
  (mapLastFactorExact axisReflect)

nativeS3Factor : Grid.S3CoordinatePermutation → Factors 3 → Factors 3
nativeS3Factor Grid.permutationABC f = f
nativeS3Factor Grid.permutationBCA f = rotateXYZFactor f
nativeS3Factor Grid.permutationCAB f = rotateXYZFactor (rotateXYZFactor f)
nativeS3Factor Grid.permutationBAC f = swapXYFactor f
nativeS3Factor Grid.permutationCBA f = rotateXYZFactor (swapXYFactor f)
nativeS3Factor Grid.permutationACB f = rotateXYZFactor (rotateXYZFactor (swapXYFactor f))

nativeS3FactorExact : ∀ g f p →
  factorField (nativeS3Factor g f) p ≡ factorField f (nativeS3 g p)
nativeS3FactorExact Grid.permutationABC = λ f p → refl
nativeS3FactorExact Grid.permutationBCA = rotateXYZFactorExact
nativeS3FactorExact Grid.permutationCAB =
  composeFactorExact rotateXYZ rotateXYZ rotateXYZFactor rotateXYZFactor
    rotateXYZFactorExact rotateXYZFactorExact
nativeS3FactorExact Grid.permutationBAC = swapXYFactorExact
nativeS3FactorExact Grid.permutationCBA =
  composeFactorExact swapXY rotateXYZ swapXYFactor rotateXYZFactor
    swapXYFactorExact rotateXYZFactorExact
nativeS3FactorExact Grid.permutationACB = λ f p →
  trans (rotateXYZFactorExact (rotateXYZFactor (swapXYFactor f)) p)
    (trans (rotateXYZFactorExact (swapXYFactor f) (rotateXYZ p))
      (swapXYFactorExact f (rotateXYZ (rotateXYZ p))))
