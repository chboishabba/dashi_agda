module DASHI.Physics.Foundations.TrajectoryProjectionCausticExact where

open import DASHI.Core.Prelude
open import Agda.Builtin.String using (String)

import DASHI.Physics.Foundations.BidirectionallyAdmissibleHistoryFibreExact as Bidi

------------------------------------------------------------------------
-- Projection / caustic layer downstream of bidirectional admissibility.
--
-- A caustic is represented here only as a typed projection-critical / focused
-- observation structure.  This finite exact owner does not pretend to encode
-- differential Jacobians or continuum catastrophe theory.  Analytic consumers
-- may later supply derivative/Hessian/Jacobian receipts.
------------------------------------------------------------------------

record TrajectoryProjectionCaustic
    (bidi : Bidi.BidirectionallyAdmissibleHistoryFibre) : Set₁ where
  field
    Observation : Set

    project : Bidi.History bidi → Observation

    StationaryAction : Bidi.History bidi → Set
    ProjectionCritical : Bidi.History bidi → Set
    SourceWeighted : Bidi.History bidi → Set
    CoherentlyEnhanced : Observation → Set
    CausticObservation : Observation → Set

    projectionReading : String

open TrajectoryProjectionCaustic public

------------------------------------------------------------------------
-- Focus witness: two distinct fine histories can share one coarse projection.
-- This is the exact finite analogue needed for the "many representatives ->
-- one sharp feature" boundary without claiming a continuum caustic theorem.
------------------------------------------------------------------------

record DistinctHistoriesSharedProjection
    {bidi : Bidi.BidirectionallyAdmissibleHistoryFibre}
    (surface : TrajectoryProjectionCaustic bidi) : Set where
  field
    historyLeft : Bidi.History bidi
    historyRight : Bidi.History bidi

    historiesDistinct : historyLeft ≡ historyRight → ⊥

    sharedProjection :
      project surface historyLeft ≡ project surface historyRight

open DistinctHistoriesSharedProjection public

data ToyObservation : Set where
  focusedObservation : ToyObservation
  diffuseObservation : ToyObservation

data ToyStationary : Bidi.ToyHistory → Set where
  leftStationary : ToyStationary Bidi.leftCompatibleHistory

data ToyProjectionCritical : Bidi.ToyHistory → Set where
  rightProjectionCritical :
    ToyProjectionCritical Bidi.rightCompatibleHistory

data ToySourceWeighted : Bidi.ToyHistory → Set where
  leftStronglyWeighted : ToySourceWeighted Bidi.leftCompatibleHistory
  rightStronglyWeighted : ToySourceWeighted Bidi.rightCompatibleHistory

data ToyEnhanced : ToyObservation → Set where
  focusedEnhanced : ToyEnhanced focusedObservation

data ToyCaustic : ToyObservation → Set where
  focusedCaustic : ToyCaustic focusedObservation

canonicalTrajectoryProjectionCaustic :
  TrajectoryProjectionCaustic Bidi.canonicalBidirectionallyAdmissibleHistoryFibre
canonicalTrajectoryProjectionCaustic =
  record
    { Observation = ToyObservation
    ; project = λ
        { Bidi.leftCompatibleHistory → focusedObservation
        ; Bidi.rightCompatibleHistory → focusedObservation
        ; Bidi.incompatibleHistory → diffuseObservation
        }
    ; StationaryAction = ToyStationary
    ; ProjectionCritical = ToyProjectionCritical
    ; SourceWeighted = ToySourceWeighted
    ; CoherentlyEnhanced = ToyEnhanced
    ; CausticObservation = ToyCaustic
    ; projectionReading =
        "Projection criticality and caustic observation are downstream of the bidirectionally admissible history fibre and remain distinct from stationary action and source weighting."
    }

canonicalDistinctHistoriesSharedProjection :
  DistinctHistoriesSharedProjection canonicalTrajectoryProjectionCaustic
canonicalDistinctHistoriesSharedProjection =
  record
    { historyLeft = Bidi.leftCompatibleHistory
    ; historyRight = Bidi.rightCompatibleHistory
    ; historiesDistinct = Bidi.leftAndRightCompatibleHistoriesAreDistinct
    ; sharedProjection = refl
    }

------------------------------------------------------------------------
-- Exact non-collapse boundaries.
------------------------------------------------------------------------

record ProjectionCausticBoundary : Set where
  constructor projectionCausticBoundary
  field
    stationaryActionIsProjectionCriticality : Bool
    stationaryActionIsProjectionCriticalityIsFalse :
      stationaryActionIsProjectionCriticality ≡ false

    projectionCriticalityIsSourceWeighting : Bool
    projectionCriticalityIsSourceWeightingIsFalse :
      projectionCriticalityIsSourceWeighting ≡ false

    causticMeansMinimumAction : Bool
    causticMeansMinimumActionIsFalse :
      causticMeansMinimumAction ≡ false

    causticMeansUniqueMicroscopicHistory : Bool
    causticMeansUniqueMicroscopicHistoryIsFalse :
      causticMeansUniqueMicroscopicHistory ≡ false

    sharedProjectionMeansIdenticalHistory : Bool
    sharedProjectionMeansIdenticalHistoryIsFalse :
      sharedProjectionMeansIdenticalHistory ≡ false

canonicalProjectionCausticBoundary : ProjectionCausticBoundary
canonicalProjectionCausticBoundary =
  projectionCausticBoundary
    false refl
    false refl
    false refl
    false refl
    false refl


-- Finite detector pullback, including multiple histories that project
-- into a critical observation. Classify each source atom ONCE.
-- The partition is determined by the projected half-open detector bins.
-- Its geometric correctness is the numerical producer's obligation.
module DetectorFluxPartition where
  open import Data.Nat.Base using () renaming (_+_ to _+n_)
  import Data.Nat.Properties as N

  data Side : Set where
    left right outside : Side

  Atom : Set
  Atom = Side × Nat

  parent : List Atom → Nat
  parent [] = zero
  parent ((left , m) ∷ xs) = m +n parent xs
  parent ((right , m) ∷ xs) = m +n parent xs
  parent ((outside , m) ∷ xs) = parent xs

  leftMass : List Atom → Nat
  leftMass [] = zero
  leftMass ((left , m) ∷ xs) = m +n leftMass xs
  leftMass ((right , m) ∷ xs) = leftMass xs
  leftMass ((outside , m) ∷ xs) = leftMass xs

  rightMass : List Atom → Nat
  rightMass [] = zero
  rightMass ((left , m) ∷ xs) = rightMass xs
  rightMass ((right , m) ∷ xs) = m +n rightMass xs
  rightMass ((outside , m) ∷ xs) = rightMass xs

  splitConserves : ∀ xs → parent xs ≡ leftMass xs +n rightMass xs
  splitConserves [] = refl
  splitConserves ((left , m) ∷ xs) =
    trans (cong (λ x → m +n x) (splitConserves xs))
      (sym (N.+-assoc m (leftMass xs) (rightMass xs)))
  splitConserves ((right , m) ∷ xs) =
    trans (cong (λ x → m +n x) (splitConserves xs))
      (trans (sym (N.+-assoc m (leftMass xs) (rightMass xs)))
        (trans (cong (λ x → x +n rightMass xs) (N.+-comm m (leftMass xs)))
          (N.+-assoc (leftMass xs) m (rightMass xs))))
  splitConserves ((outside , m) ∷ xs) = splitConserves xs

  -- Distinct +/- source points enter the same detector, not one
  -- representative counted twice by a normalization mistake.
  twoBranches : List Atom
  twoBranches = (left , 1) ∷ (left , 1) ∷ (right , 1) ∷ []

  bothBranchesRetained : leftMass twoBranches ≡ 2
  bothBranchesRetained = refl


  -- Pointwise map-error guard on a nonnegative coordinate chart.
  -- With a common measure, these two inclusions give the eroded and
  -- dilated bin mass bounds. No nonsingular inverse is needed.
  addStrict : ∀ e {a b} → a < b → e +n a < e +n b
  addStrict zero p = p
  addStrict (suc e) p = s≤s (addStrict e p)

  cancelOrder : ∀ e {a b} → e +n a ≤ e +n b → a ≤ b
  cancelOrder zero p = p
  cancelOrder (suc e) (s≤s p) = cancelOrder e p

  outerGuard : ∀ {l h f g} e →
    f ≤ e +n g → g ≤ e +n f →
    l ≤ g → g < h →
    (l ≤ e +n f) × (f < e +n h)
  outerGuard e p q low high =
    N.≤-trans low q , N.≤-trans (s≤s p) (addStrict e high)

  innerGuard : ∀ {l h f g} e →
    f ≤ e +n g → g ≤ e +n f →
    e +n l ≤ f → e +n f < h →
    (l ≤ g) × (g < h)
  innerGuard e p q low high =
    cancelOrder e (N.≤-trans low p) , N.≤-trans (s≤s q) high


-- Classical convex halfspace clipping: I. E. Sutherland and
-- G. W. Hodgman, Reentrant Polygon Clipping, CACM 17(1), 1974,
-- DOI 10.1145/360767.360802. The following rational identities
-- are the source-domain and retained-revision algebra, not a
-- proof of polygon topology, finite arithmetic, or the original
-- paper's entire implementation.
module RegionalPullbackAlgebra where
  open import Data.Rational.Base using (ℚ) renaming
    (0ℚ to 0q; _+_ to _+q_; _-_ to _-q_; _*_ to _*q_)
  open import Data.Rational.Tactic.RingSolver using (solve-∀)

  side : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ
  side a b c x y w = a *q x +q b *q y +q c *q w

  homogeneousLine : ∀ (a b c x y w X Y W u v : ℚ) →
    side a b c (u *q x +q v *q X) (u *q y +q v *q Y)
      (u *q w +q v *q W)
    ≡ u *q side a b c x y w +q v *q side a b c X Y W
  homogeneousLine a b c x y w X Y W u v = solve-∀

  opposedBoundary : ∀ (a b : ℚ) →
    b *q a +q a *q (0q -q b) ≡ 0q
  opposedBoundary a b = solve-∀

  cross : ℚ → ℚ → ℚ → ℚ → ℚ
  cross x y X Y = x *q Y -q y *q X

  -- Inserting an affine point into an oriented polygon edge does
  -- not change its shoelace contribution when u+v=1.
  shoelaceSplit : ∀ (x y X Y u v : ℚ) →
    cross x y (u *q x +q v *q X) (u *q y +q v *q Y)
      +q cross (u *q x +q v *q X) (u *q y +q v *q Y) X Y
    ≡ (u +q v) *q cross x y X Y
  shoelaceSplit x y X Y u v = solve-∀

  parentReplacement : ∀ (a b a′ b′ : ℚ) →
    (a +q b) +q (a′ -q a) +q (b′ -q b) ≡ a′ +q b′
  parentReplacement a b a′ b′ = solve-∀


-- Source/demand pair cut. A source split partitions measure for
-- each individual demand; a demand split replicates the same source
-- upper into separate observations, never sums siblings as flux.
-- These are finite endpoint identities and order lemmas; the
-- concrete tree coverage, geometric guards and machine queue
-- correspondence remain separate proof obligations.
module SharedPairCutAlgebra where
  open import Data.Rational.Base using (ℚ) renaming (_+_ to _+q_; _-_ to _-q_; _*_ to _*q_)
  open import Data.Rational.Tactic.RingSolver using (solve-∀)
  open import Data.Nat using (ℕ; zero; suc; _≤_; z≤n; s≤s) renaming (_+_ to _+n_)

  -- Unsettled parent upper equals the sum of child uppers.
  sourceSplitUpper : ∀ (a u v : ℚ) →
    (a +q (u +q v)) -q (u +q v) +q u +q v
    ≡ a +q (u +q v)
  sourceSplitUpper a u v = solve-∀

  -- For any descendant, demand split moves the inherited upper
  -- from its parent to exactly one child on its ancestry path.
  demandSplitPath : ∀ (a b u : ℚ) →
    (a +q u) +q b ≡ a +q (b +q u)
  demandSplitPath a b u = solve-∀

  lowerGrows : ∀ (a l : ℕ) → a ≤ a +n l
  lowerGrows zero l = z≤n
  lowerGrows (suc a) l = s≤s (lowerGrows a l)

  upperShrinks : ∀ (a : ℕ) {h u} → h ≤ u → a +n h ≤ a +n u
  upperShrinks zero p = p
  upperShrinks (suc a) p = s≤s (upperShrinks a p)

  -- A nonnegative weighted sum of replacement intervals retains
  -- its original weights. No analogous assertion for sRGB codes.
  weightedReplacement : ∀ (a x y x′ y′ w v : ℚ) →
    (a +q w *q x +q v *q y)
      +q w *q (x′ -q x) +q v *q (y′ -q y)
    ≡ a +q w *q x′ +q v *q y′
  weightedReplacement a x y x′ y′ w v = solve-∀

  -- Scaling a detector coordinate and its pitch preserves its
  -- residue/quotient decomposition. Euclidean division and
  -- half-open interval order are the remaining lattice guards.
  latticeScale : ∀ (s r p i : ℚ) →
    s *q (r +q p *q i) ≡ s *q r +q (s *q p) *q i
  latticeScale s r p i = solve-∀
