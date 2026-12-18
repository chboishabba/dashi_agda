module DASHI.Geometry.SSP369CylinderObservationExact where

-- Cut73: one root ticket, native prefix refinement, no fresh random
-- choices at internal nodes. This is deterministic replay; the law
-- of the input ticket and integer scaling are separate authorities.
open import Agda.Builtin.Nat using (Nat; zero; suc)
import Agda.Builtin.Bool
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.List.Base using (List)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _,_; _×_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_; _≤_; _<_; nonNegative; nonPositive)
import Data.Rational.Properties as RP
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans; subst)
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver using (solve; con; _:+_; _:*_; :-_; _:=_)
import DASHI.Foundations.RecursiveRadixHypervoxel as H
open import DASHI.Geometry.SSP369CylinderPathOperatorExact
open import DASHI.Geometry.SSP369CylinderMassExact
open import DASHI.Geometry.SSP369CylinderFactorContractionExact
open import DASHI.Geometry.SSP369CylinderSparseTableExact
open H using (Axis3; axis-low; axis-mid; axis-high)

squareNonneg : ∀ a → 0ℚ ≤ sq a
squareNonneg a with RP.≤-total 0ℚ a
... | inj₁ h = subst (_≤ sq a) (RP.*-zeroˡ a)
  (RP.*-monoʳ-≤-nonNeg a {{nonNegative h}} h)
... | inj₂ h = subst (_≤ sq a) (RP.*-zeroˡ a)
  (RP.*-monoʳ-≤-nonPos a {{nonPositive h}} h)

axisNonneg : ∀ f → (∀ a → 0ℚ ≤ f a) → 0ℚ ≤ axisSum f
axisNonneg f h = RP.+-mono-≤ (h axis-low) (RP.+-mono-≤ (h axis-mid) (h axis-high))

cylNonneg : ∀ {n} (c : Cylinder n) (f : Field n) →
  (∀ p → 0ℚ ≤ f p) → 0ℚ ≤ cylinderSum c f
cylNonneg (leaf p) f h = h p
cylNonneg (free c) f h = cylNonneg c _ (λ p → axisNonneg _ (λ a → h (append p a)))

triangleNonneg : ∀ {n} (c : Cylinder n) t (fs : List (Factors n)) →
  0ℚ ≤ triangle c t fs
triangleNonneg {n} c t fs = subst (0ℚ ≤_) (sym (triangleExact c t fs))
  (subst (_≤ (mass c (iterate t (fieldSum fs)) * sq (power six n)))
    (RP.*-zeroˡ (sq (power six n)))
    (RP.*-monoʳ-≤-nonNeg (sq (power six n)) {{nonNegative (squareNonneg (power six n))}}
      (cylNonneg c _ (λ p → squareNonneg (iterate t (fieldSum fs) p)))))

-- Absolute offset of each child relative to its parent. The right
-- associated mass sum is the native axisSum order 3,6,9.
childWeight : ∀ {n} (c : Cylinder n) t (fs : List (Factors (suc n))) → Axis3 → ℚ
childWeight c t fs a = triangle (splitChild (free c) a) t fs

before : (Axis3 → ℚ) → Axis3 → ℚ
before w axis-low = 0ℚ
before w axis-mid = w axis-low
before w axis-high = w axis-low + w axis-mid

childEnd : (Axis3 → ℚ) → Axis3 → ℚ
childEnd w a = before w a + w a

lastEnd : ∀ w → childEnd w axis-high ≡ axisSum w
lastEnd w = RP.+-assoc (w axis-low) (w axis-mid) (w axis-high)

-- Native cylinder partition pays the width of the final boundary.
childLastExact : ∀ {n} (c : Cylinder n) t (fs : List (Factors (suc n))) →
  childEnd (childWeight c t fs) axis-high ≡ triangle (free c) t fs
childLastExact c t fs = trans (lastEnd (childWeight c t fs)) (sym (trianglePartition c t fs))

record Inside (u lo w : ℚ) : Set where
  constructor inside
  field
    lower : lo ≤ u
    upper : u < lo + w
open Inside

check : ∀ u lo w → Maybe (Inside u lo w)
check u lo w with lo RP.≤? u | u RP.<? (lo + w)
... | yes l | yes h = just (inside l h)
... | _ | _ = nothing

-- A zero width interval cannot admit any ticket.
zeroImpossible : ∀ {u lo} → Inside u lo 0ℚ → ⊥
zeroImpossible {u} {lo} h =
  RP.<-irrefl refl (RP.≤-<-trans (lower h)
    (subst (u <_) (RP.+-identityʳ lo) (upper h)))

-- A receipt is indexed by the actual cylinder; branches refer to
-- splitChild and a native Site, not a new address representation.
data Route : ∀ {n : Nat} → Cylinder n → Site n → Set where
  atLeaf : ∀ {n} (p : Site n) → Route (leaf p) p
  through : ∀ {m} {c : Cylinder m} {p : Site (suc m)} (a : Axis3) →
    Route (splitChild (free c) a) p → Route (free c) p

-- Offset accumulated along the original native path.
routeOffset : ∀ {n} {c : Cylinder n} {p} → Route c p →
  Nat → List (Factors n) → ℚ
routeOffset (atLeaf p) t fs = 0ℚ
routeOffset (through {c = c} a r) t fs =
  before (childWeight c t fs) a + routeOffset r t fs

record Receipt {n : Nat} (c : Cylinder n) (t : Nat)
    (fs : List (Factors n)) (u lo : ℚ) : Set where
  constructor receipt
  field
    site : Site n
    route : Route c site
    admitted : Inside u (lo + routeOffset route t fs) (triangle (leaf site) t fs)
open Receipt

promote : ∀ {n} {c : Cylinder n} {t fs u lo} a →
  Receipt (splitChild (free c) a) t fs u (lo + before (childWeight c t fs) a) →
  Receipt (free c) t fs u lo
promote {c = c} {t} {fs} {u} {lo} a (receipt p r h) =
  receipt p (through a r)
    (subst (λ start → Inside u start (triangle (leaf p) t fs))
      (RP.+-assoc lo (before (childWeight c t fs) a) (routeOffset r t fs)) h)

-- The number of remaining free axes is the recursion measure.
freeCount : ∀ {n} → Cylinder n → Nat
freeCount (leaf p) = zero
freeCount (free c) = suc (freeCount c)

childCount : ∀ {n} (c : Cylinder n) a →
  freeCount (splitChild (free c) a) ≡ freeCount c
childCount (leaf p) a = refl
childCount (free c) a = cong suc (childCount c a)

wholeCount : ∀ n → freeCount (whole n) ≡ n
wholeCount zero = refl
wholeCount (suc n) = cong suc (wholeCount n)

sucInjective : ∀ {a b} → suc a ≡ suc b → a ≡ b
sucInjective refl = refl

-- The three half-open subintervals use exactly the native child
-- offsets. These are the actual branch comparisons of the walk.
lowInside : ∀ {n} (c : Cylinder n) t (fs : List (Factors (suc n))) u lo →
  Inside u lo (triangle (free c) t fs) →
  u < lo + childWeight c t fs axis-low →
  Inside u (lo + before (childWeight c t fs) axis-low) (childWeight c t fs axis-low)
lowInside c t fs u lo h lt =
  subst (λ start → Inside u start (childWeight c t fs axis-low))
    (sym (RP.+-identityʳ lo)) (inside (lower h) lt)

midInside : ∀ {n} (c : Cylinder n) t (fs : List (Factors (suc n))) u lo →
  lo + childWeight c t fs axis-low ≤ u →
  u < lo + childEnd (childWeight c t fs) axis-mid →
  Inside u (lo + before (childWeight c t fs) axis-mid) (childWeight c t fs axis-mid)
midInside c t fs u lo l h =
  inside l (subst (u <_)
    (sym (RP.+-assoc lo (childWeight c t fs axis-low) (childWeight c t fs axis-mid))) h)

highInside : ∀ {n} (c : Cylinder n) t (fs : List (Factors (suc n))) u lo →
  Inside u lo (triangle (free c) t fs) →
  lo + childEnd (childWeight c t fs) axis-mid ≤ u →
  Inside u (lo + before (childWeight c t fs) axis-high) (childWeight c t fs axis-high)
highInside c t fs u lo h l =
  inside l (subst (u <_)
    (trans (cong (lo +_) (sym (childLastExact c t fs)))
      (sym (RP.+-assoc lo (before (childWeight c t fs) axis-high) (childWeight c t fs axis-high))))
    (upper h))

-- Total replay on an admitted ticket. The fuel is exactly the number
-- of free coordinates. No rejected internal draws, no fallback leaf.
walk : ∀ {n} (fuel : Nat) (c : Cylinder n) (t : Nat) →
  (fs : List (Factors n)) → (u lo : ℚ) →
  freeCount c ≡ fuel → Inside u lo (triangle c t fs) → Receipt c t fs u lo
walk fuel (leaf p) t fs u lo count h =
  receipt p (atLeaf p) (subst (λ start → Inside u start (triangle (leaf p) t fs))
    (sym (RP.+-identityʳ lo)) h)
walk zero (free c) t fs u lo () h
walk (suc fuel) (free c) t fs u lo count h
  with u RP.<? (lo + childWeight c t fs axis-low)
... | yes lt = promote axis-low
  (walk fuel (splitChild (free c) axis-low) t fs u (lo + before (childWeight c t fs) axis-low)
    (trans (childCount c axis-low) (sucInjective count)) (lowInside c t fs u lo h lt))
... | no nlt with u RP.<? (lo + childEnd (childWeight c t fs) axis-mid)
...   | yes lt = promote axis-mid
  (walk fuel (splitChild (free c) axis-mid) t fs u (lo + before (childWeight c t fs) axis-mid)
    (trans (childCount c axis-mid) (sucInjective count)) (midInside c t fs u lo (RP.≮⇒≥ nlt) lt))
...   | no nlt′ = promote axis-high
  (walk fuel (splitChild (free c) axis-high) t fs u (lo + before (childWeight c t fs) axis-high)
    (trans (childCount c axis-high) (sucInjective count)) (highInside c t fs u lo h (RP.≮⇒≥ nlt′)))

observe : ∀ {n} t (fs : List (Factors n)) u → Maybe (Receipt (whole n) t fs u 0ℚ)
observe {n} t fs u with check u 0ℚ (triangle (whole n) t fs)
... | nothing = nothing
... | just h = just (walk n (whole n) t fs u 0ℚ (wholeCount n) h)

-- In-range completeness is constructive: the same branch walk takes
-- a witnessed root interval and returns a leaf receipt, not Maybe.
observeAdmitted : ∀ {n} t (fs : List (Factors n)) u →
  Inside u 0ℚ (triangle (whole n) t fs) → Receipt (whole n) t fs u 0ℚ
observeAdmitted {n} t fs u = walk n (whole n) t fs u 0ℚ (wholeCount n)

-- Every accepted receipt proves the original leaf interval, and
-- therefore cannot point to a zero mass. In-range completeness is
-- the total walk above; fibre cardinality uses integer scaling.
acceptedPositive : ∀ {n} {c : Cylinder n} {t fs u lo} →
  (h : Receipt c t fs u lo) → triangle (leaf (site h)) t fs ≡ 0ℚ → ⊥
acceptedPositive {t = t} {fs = fs} {u = u} {lo = lo} h eq =
  zeroImpossible (subst (Inside u (lo + routeOffset (route h) t fs)) eq (admitted h))


-- Root admission is not an opaque premise: the actual comparison
-- function returns a witness whenever the half-open interval holds.
checkComplete : ∀ {u lo w} → Inside u lo w →
  Σ (Inside u lo w) (λ h → check u lo w ≡ just h)
checkComplete {u} {lo} {w} h with lo RP.≤? u | u RP.<? (lo + w)
... | yes l | yes r = inside l r , refl
... | yes l | no r = ⊥-elim (r (upper h))
... | no l | _ = ⊥-elim (l (lower h))
 
observeComplete : ∀ {n} t (fs : List (Factors n)) u →
  Inside u 0ℚ (triangle (whole n) t fs) →
  Σ (Receipt (whole n) t fs u 0ℚ) (λ h → observe t fs u ≡ just h)
observeComplete {n} t fs u h with check u 0ℚ (triangle (whole n) t fs) in eq
... | just r = walk n (whole n) t fs u 0ℚ (wholeCount n) r , refl
... | nothing with checkComplete h
...   | r , good = ⊥-elim (nothingNotJust (trans (sym eq) good))
  where
  nothingNotJust : ∀ {A : Set} {x : A} → nothing ≡ just x → ⊥
  nothingNotJust ()


-- J+1 accounting on the actual native Route, not a new address.
-- This counts one root read and two logical child reads per route
-- edge with retained parent mass; it is not an evaluator timing proof.
import Data.Nat.Base as N
import Data.Nat.Properties as NP
import DASHI.Foundations.MarkedUnitExtensionCore as Marked
import DASHI.Foundations.JChartSuccessorBoundary as Chart

queryBudget : Nat → Nat
queryBudget zero = suc zero
queryBudget (suc j) = suc (suc (queryBudget j))

routeQueries : ∀ {n} {c : Cylinder n} {p : Site n} → Route c p → Nat
routeQueries (atLeaf p) = suc zero
routeQueries (through a r) = suc (suc (routeQueries r))

routeQueriesExact : ∀ {n} {c : Cylinder n} {p : Site n}
  (r : Route c p) → routeQueries r ≡ queryBudget (freeCount c)
routeQueriesExact (atLeaf p) = refl
routeQueriesExact (through {c = c} a r) =
  cong (λ k → suc (suc k))
    (trans (routeQueriesExact r) (cong queryBudget (childCount c a)))

rootRouteQueries : ∀ {n} {p : Site n} (r : Route (whole n) p) →
  routeQueries r ≡ queryBudget n
rootRouteQueries {n} r =
  trans (routeQueriesExact r) (cong queryBudget (wholeCount n))

queryDouble : Nat → Nat
queryDouble zero = zero
queryDouble (suc j) = suc (suc (queryDouble j))

queryCompletion : ∀ j → suc (queryBudget j) ≡ queryDouble (suc j)
queryCompletion zero = refl
queryCompletion (suc j) = cong (λ k → suc (suc k)) (queryCompletion j)

dyadicPredecessor : Nat → Nat
dyadicPredecessor zero = zero
dyadicPredecessor (suc k) = queryBudget (dyadicPredecessor k)

dyadicCompleted : Nat → Nat
dyadicCompleted zero = suc zero
dyadicCompleted (suc k) = queryDouble (dyadicCompleted k)

dyadicCompletionExact : ∀ k → suc (dyadicPredecessor k) ≡ dyadicCompleted k
dyadicCompletionExact zero = refl
dyadicCompletionExact (suc k) =
  trans (queryCompletion (dyadicPredecessor k))
    (cong queryDouble (dyadicCompletionExact k))

queryMarkedCompletion : Nat → Marked.MarkedUnitExtension
queryMarkedCompletion j = record
  { carrierMeasure = queryBudget j
  ; unitMeasure = 1
  ; extendedMeasure = suc (queryBudget j)
  ; unitIsOne = refl
  ; extensionExact = trans (NP.+-suc (queryBudget j) zero)
      (cong suc (NP.+-identityʳ (queryBudget j)))
  ; unitOrigin = Marked.freshExternalUnit
  ; carrierLabel = "logical native route query budget"
  ; unitLabel = "fresh bookkeeping completion, not an executed mass query"
  ; extendedLabel = "completed query carrier"
  ; originRetainedAfterExtension = Agda.Builtin.Bool.true
  ; internalSubobjectClaimed = Agda.Builtin.Bool.false
  ; semanticIdentityWithOtherCarriersClaimed = Agda.Builtin.Bool.false
  }

queryChartSuccessor : ∀ j → Chart.chartNat (Chart.nextChart (Chart.chart (queryBudget j))) ≡
  queryDouble (suc j)
queryChartSuccessor j = queryCompletion j

-- A retained dyadic cell entirely inside the actual leaf interval
-- certifies every point in it. Bounded straddling cells must refuse.
containedTicket : ∀ {u a b lo w} →
  lo ≤ a → b ≤ lo + w → a ≤ u → u < b → Inside u lo w
containedTicket l h a b = inside (RP.≤-trans l a) (RP.<-≤-trans b h)


-- Cut76: every original snoc site has a whole-cylinder route.
-- Preserve the existing route when appending a free coordinate.
appendRoute : ∀ {n} {c : Cylinder n} {p : Site n} →
  Route c p → (a : Axis3) → Route (free c) (append p a)
appendRoute (atLeaf p) a = through a (atLeaf (append p a))
appendRoute (through b r) a = through b (appendRoute r a)

siteRoute : ∀ {n} (p : Site n) → Route (whole n) p
siteRoute H.address-root = atLeaf H.address-root
siteRoute (H.address-refine p (H.block-cons a H.block-root)) =
  appendRoute (siteRoute p) a

-- Exact interval endpoints. All three child intervals share boundaries;
-- zero-width intervals cannot admit tickets. Use the existing partition
-- rather than enumerate leaf sites.
addRightNonneg : ∀ x y → 0ℚ ≤ y → x ≤ x + y
addRightNonneg x y h = subst (_≤ (x + y)) (RP.+-identityʳ x)
  (RP.+-mono-≤ RP.≤-refl h)

childNN : ∀ {n} (c : Cylinder n) t (fs : List (Factors (suc n))) a →
  0ℚ ≤ childWeight c t fs a
childNN c t fs a = triangleNonneg (splitChild (free c) a) t fs

boundary1 : (Axis3 → ℚ) → ℚ → ℚ
boundary1 w lo = lo + w axis-low

boundary2 : (Axis3 → ℚ) → ℚ → ℚ
boundary2 w lo = lo + (w axis-low + w axis-mid)

boundaryStep : ∀ w lo → 0ℚ ≤ w axis-mid → boundary1 w lo ≤ boundary2 w lo
boundaryStep w lo h = subst (boundary1 w lo ≤_)
  (RP.+-assoc lo (w axis-low) (w axis-mid))
  (addRightNonneg (boundary1 w lo) (w axis-mid) h)

lowStop : ∀ w lo → (lo + before w axis-low) + w axis-low ≡ boundary1 w lo
lowStop w lo = cong (_+ w axis-low) (RP.+-identityʳ lo)

midStop : ∀ w lo → (lo + before w axis-mid) + w axis-mid ≡ boundary2 w lo
midStop w lo = RP.+-assoc lo (w axis-low) (w axis-mid)

highStop : ∀ {n} (c : Cylinder n) t (fs : List (Factors (suc n))) lo →
  (lo + before (childWeight c t fs) axis-high) + childWeight c t fs axis-high
    ≡ lo + triangle (free c) t fs
highStop c t fs lo = trans (RP.+-assoc lo
    (before (childWeight c t fs) axis-high) (childWeight c t fs axis-high))
  (cong (lo +_) (childLastExact c t fs))

parentBound : ∀ {n} (c : Cylinder n) t (fs : List (Factors (suc n))) lo →
  boundary2 (childWeight c t fs) lo ≤ lo + triangle (free c) t fs
parentBound c t fs lo = subst (boundary2 (childWeight c t fs) lo ≤_)
  (highStop c t fs lo)
  (addRightNonneg (boundary2 (childWeight c t fs) lo)
    (childWeight c t fs axis-high) (childNN c t fs axis-high))

childToParent : ∀ {n} (c : Cylinder n) t (fs : List (Factors (suc n))) a u lo →
  Inside u (lo + before (childWeight c t fs) a) (childWeight c t fs a) →
  Inside u lo (triangle (free c) t fs)
childToParent c t fs axis-low u lo h = inside
  (subst (_≤ u) (RP.+-identityʳ lo) (lower h))
  (RP.<-≤-trans (subst (u <_) (lowStop (childWeight c t fs) lo) (upper h))
    (RP.≤-trans (boundaryStep (childWeight c t fs) lo (childNN c t fs axis-mid))
      (parentBound c t fs lo)))
childToParent c t fs axis-mid u lo h = inside
  (RP.≤-trans (addRightNonneg lo (childWeight c t fs axis-low)
    (childNN c t fs axis-low)) (lower h))
  (RP.<-≤-trans (subst (u <_) (midStop (childWeight c t fs) lo) (upper h))
    (parentBound c t fs lo))
childToParent c t fs axis-high u lo h = inside
  (RP.≤-trans (addRightNonneg lo (childWeight c t fs axis-low)
    (childNN c t fs axis-low))
    (RP.≤-trans (boundaryStep (childWeight c t fs) lo (childNN c t fs axis-mid)) (lower h)))
  (subst (u <_) (highStop c t fs lo) (upper h))

routeInside : ∀ {n} {c : Cylinder n} {p : Site n} (r : Route c p) t fs u lo →
  Inside u (lo + routeOffset r t fs) (triangle (leaf p) t fs) →
  Inside u lo (triangle c t fs)
routeInside (atLeaf p) t fs u lo h =
  subst (λ start → Inside u start (triangle (leaf p) t fs))
    (RP.+-identityʳ lo) h
routeInside {p = p} (through {c = c} a r) t fs u lo h =
  childToParent c t fs a u lo
    (routeInside r t fs u (lo + before (childWeight c t fs) a)
      (subst (λ start → Inside u start (triangle (leaf p) t fs))
        (sym (RP.+-assoc lo (before (childWeight c t fs) a) (routeOffset r t fs))) h))

-- A ticket cannot be in two sibling intervals. Explicit six cases
-- avoid assuming decidable equality of proof-carrying receipts.
clash : ∀ {u b} → u < b → b ≤ u → ⊥
clash lt le = RP.<-irrefl refl (RP.<-≤-trans lt le)

lowMidClash : ∀ w u lo →
  Inside u (lo + before w axis-low) (w axis-low) →
  Inside u (lo + before w axis-mid) (w axis-mid) → ⊥
lowMidClash w u lo l m = clash
  (subst (u <_) (lowStop w lo) (upper l)) (lower m)

midHighClash : ∀ w u lo →
  Inside u (lo + before w axis-mid) (w axis-mid) →
  Inside u (lo + before w axis-high) (w axis-high) → ⊥
midHighClash w u lo m h = clash
  (subst (u <_) (midStop w lo) (upper m)) (lower h)

lowHighClash : ∀ w u lo → 0ℚ ≤ w axis-mid →
  Inside u (lo + before w axis-low) (w axis-low) →
  Inside u (lo + before w axis-high) (w axis-high) → ⊥
lowHighClash w u lo nn l h = clash
  (subst (u <_) (lowStop w lo) (upper l))
  (RP.≤-trans (boundaryStep w lo nn) (lower h))

routeChildInside : ∀ {n} {c : Cylinder n} {p : Site (suc n)}
  (a : Axis3) (r : Route (splitChild (free c) a) p) t fs u lo →
  Inside u (lo + routeOffset (through {c = c} a r) t fs) (triangle (leaf p) t fs) →
  Inside u (lo + before (childWeight c t fs) a) (childWeight c t fs a)
routeChildInside {c = c} {p = p} a r t fs u lo h =
  routeInside r t fs u (lo + before (childWeight c t fs) a)
    (subst (λ start → Inside u start (triangle (leaf p) t fs))
      (sym (RP.+-assoc lo (before (childWeight c t fs) a) (routeOffset r t fs))) h)

routeUnique : ∀ {n} {c : Cylinder n} {p q : Site n}
  (r : Route c p) (s : Route c q) t fs u lo →
  Inside u (lo + routeOffset r t fs) (triangle (leaf p) t fs) →
  Inside u (lo + routeOffset s t fs) (triangle (leaf q) t fs) → p ≡ q
routeUnique (atLeaf p) (atLeaf .p) t fs u lo h k = refl
routeUnique {p = p} {q = q} (through {c = c} axis-low r) (through axis-low s) t fs u lo h k =
  routeUnique r s t fs u (lo + before (childWeight c t fs) axis-low)
    (subst (λ z → Inside u z (triangle (leaf p) t fs))
      (sym (RP.+-assoc lo (before (childWeight c t fs) axis-low) (routeOffset r t fs))) h)
    (subst (λ z → Inside u z (triangle (leaf q) t fs))
      (sym (RP.+-assoc lo (before (childWeight c t fs) axis-low) (routeOffset s t fs))) k)
routeUnique (through {c = c} axis-low r) (through axis-mid s) t fs u lo h k =
  ⊥-elim (lowMidClash (childWeight c t fs) u lo
    (routeChildInside {c = c} axis-low r t fs u lo h)
    (routeChildInside {c = c} axis-mid s t fs u lo k))
routeUnique (through {c = c} axis-low r) (through axis-high s) t fs u lo h k =
  ⊥-elim (lowHighClash (childWeight c t fs) u lo (childNN c t fs axis-mid)
    (routeChildInside {c = c} axis-low r t fs u lo h)
    (routeChildInside {c = c} axis-high s t fs u lo k))
routeUnique (through {c = c} axis-mid r) (through axis-low s) t fs u lo h k =
  ⊥-elim (lowMidClash (childWeight c t fs) u lo
    (routeChildInside {c = c} axis-low s t fs u lo k)
    (routeChildInside {c = c} axis-mid r t fs u lo h))
routeUnique {p = p} {q = q} (through {c = c} axis-mid r) (through axis-mid s) t fs u lo h k =
  routeUnique r s t fs u (lo + before (childWeight c t fs) axis-mid)
    (subst (λ z → Inside u z (triangle (leaf p) t fs))
      (sym (RP.+-assoc lo (before (childWeight c t fs) axis-mid) (routeOffset r t fs))) h)
    (subst (λ z → Inside u z (triangle (leaf q) t fs))
      (sym (RP.+-assoc lo (before (childWeight c t fs) axis-mid) (routeOffset s t fs))) k)
routeUnique (through {c = c} axis-mid r) (through axis-high s) t fs u lo h k =
  ⊥-elim (midHighClash (childWeight c t fs) u lo
    (routeChildInside {c = c} axis-mid r t fs u lo h)
    (routeChildInside {c = c} axis-high s t fs u lo k))
routeUnique (through {c = c} axis-high r) (through axis-low s) t fs u lo h k =
  ⊥-elim (lowHighClash (childWeight c t fs) u lo (childNN c t fs axis-mid)
    (routeChildInside {c = c} axis-low s t fs u lo k)
    (routeChildInside {c = c} axis-high r t fs u lo h))
routeUnique (through {c = c} axis-high r) (through axis-mid s) t fs u lo h k =
  ⊥-elim (midHighClash (childWeight c t fs) u lo
    (routeChildInside {c = c} axis-mid s t fs u lo k)
    (routeChildInside {c = c} axis-high r t fs u lo h))
routeUnique {p = p} {q = q} (through {c = c} axis-high r) (through axis-high s) t fs u lo h k =
  routeUnique r s t fs u (lo + before (childWeight c t fs) axis-high)
    (subst (λ z → Inside u z (triangle (leaf p) t fs))
      (sym (RP.+-assoc lo (before (childWeight c t fs) axis-high) (routeOffset r t fs))) h)
    (subst (λ z → Inside u z (triangle (leaf q) t fs))
      (sym (RP.+-assoc lo (before (childWeight c t fs) axis-high) (routeOffset s t fs))) k)


-- Converse for the actual observe function: every point in a specified
-- native leaf route is admitted and the returned site is that leaf.
observeLeafConverse : ∀ {n} (p : Site n) t (fs : List (Factors n)) u →
  Inside u (0ℚ + routeOffset (siteRoute p) t fs) (triangle (leaf p) t fs) →
  Σ (Receipt (whole n) t fs u 0ℚ) (λ h → (observe t fs u ≡ just h) × (site h ≡ p))
observeLeafConverse p t fs u h with observeComplete t fs u
  (routeInside (siteRoute p) t fs u 0ℚ h)
... | r , eq = r , (eq , routeUnique (route r) (siteRoute p) t fs u 0ℚ (admitted r) h)


-- The address itself determines the first free digit: coarsen only
-- the last axis until the current fixed prefix is reached.
lastAxis : ∀ {n} → Site (suc n) → Axis3
lastAxis (H.address-refine p (H.block-cons a H.block-root)) = a

firstFreeAxis : ∀ {n} → Cylinder n → Site (suc n) → Axis3
firstFreeAxis (leaf q) p = lastAxis p
firstFreeAxis (free c) p = firstFreeAxis c (H.coarsen p)

-- Forgetting the last coordinate transports a route, not its measure.
-- Structural recursion is on the actual route.
coarsenRoute : ∀ {n} (c : Cylinder n) {p : Site (suc n)} →
  Route (free c) p → Route c (H.coarsen p)
coarsenRoute (leaf q) (through a (atLeaf .(append q a))) = atLeaf q
coarsenRoute (free c) (through a r) =
  through a (coarsenRoute (splitChild (free c) a) r)

firstFreeExact : ∀ {n} (c : Cylinder n) {p : Site (suc n)} (a : Axis3) →
  Route (splitChild (free c) a) p → firstFreeAxis c p ≡ a
firstFreeExact (leaf q) a (atLeaf .(append q a)) = refl
firstFreeExact (free c) a r =
  firstFreeExact c a (coarsenRoute (splitChild (free c) a) r)

-- Same native site forces the same first child, even when mass is zero.
-- Thus the offset does not depend on the choice of route witness.
routeOffsetUnique : ∀ {n} {c : Cylinder n} {p : Site n}
  (r s : Route c p) t fs → routeOffset r t fs ≡ routeOffset s t fs
routeOffsetUnique (atLeaf p) (atLeaf .p) t fs = refl
routeOffsetUnique (through {c = c} a r) (through b s) t fs
  with trans (sym (firstFreeExact c a r)) (firstFreeExact c b s)
... | refl = cong (before (childWeight c t fs) a +_)
  (routeOffsetUnique r s t fs)

canonicalAdmission : ∀ {n} {t : Nat} {fs : List (Factors n)} {u : ℚ} →
  (h : Receipt (whole n) t fs u 0ℚ) →
  Inside u (0ℚ + routeOffset (siteRoute (site h)) t fs)
    (triangle (leaf (site h)) t fs)
canonicalAdmission {t = t} {fs = fs} {u = u} h =
  subst (λ z → Inside u (0ℚ + z) (triangle (leaf (site h)) t fs))
    (routeOffsetUnique (route h) (siteRoute (site h)) t fs) (admitted h)

-- Actual observation fibre, in both directions with the same canonical
-- interval. This is the deterministic event identity; probability
-- transport and integer scaling are separate.
observeLeafSound : ∀ {n} (p : Site n) t (fs : List (Factors n)) u →
  Σ (Receipt (whole n) t fs u 0ℚ) (λ h → (observe t fs u ≡ just h) × (site h ≡ p)) →
  Inside u (0ℚ + routeOffset (siteRoute p) t fs) (triangle (leaf p) t fs)
observeLeafSound p t fs u (h , eq , sp) =
  subst (λ q → Inside u (0ℚ + routeOffset (siteRoute q) t fs)
    (triangle (leaf q) t fs)) sp (canonicalAdmission h)
