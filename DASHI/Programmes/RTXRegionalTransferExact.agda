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


-- Geometric exclusion: reuse the original translated endpoint mixture.
-- If either side of the enclosing projected interval misses a blocker,
-- every enclosed endpoint pair misses it too. No sampling premise.
missBelow : ∀ p q {x X y Y lo} →
  x ≤ X → y ≤ Y → ¬ (lo ≤ mix p q X Y) →
  ¬ (lo ≤ mix p q x y)
missBelow p q xx yy absent hit = absent (≤-trans hit (mixMono p q xx yy))

missAbove : ∀ p q {a x b y hi} →
  a ≤ x → b ≤ y → ¬ (mix p q a b ≤ hi) →
  ¬ (mix p q x y ≤ hi)
missAbove p q ax by absent hit = absent (≤-trans (mixMono p q ax by) hit)

-- A pair outside BOTH old and new support has unchanged visibility
-- contribution from this blocker, even when another blocker occludes it.
-- Pointwise geometric misses are produced by missBelow/missAbove.
infixr 5 _orB_
_orB_ : Bool → Bool → Bool
true orB b = true
false orB b = b

outsideUnion : ∀ old new rest →
  (old orB new) ≡ false →
  (old orB rest) ≡ (new orB rest)
outsideUnion false false rest refl = refl
outsideUnion false true rest ()
outsideUnion true new rest ()

-- Hierarchical pruning: a parent miss excludes every child whose
-- projected endpoints are enclosed by the parent. Apply independently
-- to the two blocker positions and the separating transverse axes.
-- Keeping zero-valued leaves is necessary for future source/geometry edits.

-- The additive replacement identity for each retained interval endpoint.
-- 'rest' denotes all other contributions, not an assumed subtraction.
replaceBalance : ∀ rest old new →
  (rest + old) + new ≡ (rest + new) + old
replaceBalance rest old new =
  trans (+-assoc rest old new)
    (trans (cong (rest +_) (+-comm old new))
      (sym (+-assoc rest new old)))

-- A zero contribution may become positive after a source or visibility edit.
zeroReopens : (rest new : Nat) → (rest + 0) + new ≡ rest + new
zeroReopens rest new rewrite +-identityʳ rest = refl


-- The native replacement uses subtraction only when the old term is
-- known to be part of the total. No saturating-subtraction assumption.
removeRetained : ∀ rest old → (rest + old) ∸ old ≡ rest
removeRetained rest zero rewrite +-identityʳ rest = refl
removeRetained rest (suc old) rewrite +-suc rest old = removeRetained rest old

replaceExact : ∀ rest old new →
  ((rest + old) ∸ old) + new ≡ rest + new
replaceExact rest old new = cong (_+ new) (removeRetained rest old)


-- Local replacement in the actual PointwiseCut owner. Receiver branches
-- select; source branches add. A context carries the unchanged siblings.
data CutContext : Set where
  hole : CutContext
  sourceLeft : CutContext → PointwiseCut → CutContext
  sourceRight : PointwiseCut → CutContext → CutContext
  receiverLeft : Bool → CutContext → PointwiseCut → CutContext
  receiverRight : Bool → PointwiseCut → CutContext → CutContext

plug : CutContext → PointwiseCut → PointwiseCut
plug hole x = x
plug (sourceLeft c y) x = sourceSplit (plug c x) y
plug (sourceRight y c) x = sourceSplit y (plug c x)
plug (receiverLeft b c y) x = receiverSplit b (plug c x) y
plug (receiverRight b y c) x = receiverSplit b y (plug c x)

cutAllowance : PointwiseCut → Nat
cutAllowance c = allowance (evaluateCut c)

cutValue : PointwiseCut → Nat
cutValue c = value (interval (evaluateCut c))

plugAllowanceMono : ∀ c old new →
  cutAllowance new ≤ cutAllowance old →
  cutAllowance (plug c new) ≤ cutAllowance (plug c old)
plugAllowanceMono hole old new p = p
plugAllowanceMono (sourceLeft c y) old new p =
  +-mono-≤ (plugAllowanceMono c old new p) ≤-refl
plugAllowanceMono (sourceRight y c) old new p =
  +-mono-≤ ≤-refl (plugAllowanceMono c old new p)
plugAllowanceMono (receiverLeft true c y) old new p = plugAllowanceMono c old new p
plugAllowanceMono (receiverLeft false c y) old new p = ≤-refl
plugAllowanceMono (receiverRight true y c) old new p = ≤-refl
plugAllowanceMono (receiverRight false y c) old new p = plugAllowanceMono c old new p

plugValueExact : ∀ c old new →
  cutValue new ≡ cutValue old →
  cutValue (plug c new) ≡ cutValue (plug c old)
plugValueExact hole old new eq = eq
plugValueExact (sourceLeft c y) old new eq =
  cong (_+ cutValue y) (plugValueExact c old new eq)
plugValueExact (sourceRight y c) old new eq =
  cong (cutValue y +_) (plugValueExact c old new eq)
plugValueExact (receiverLeft true c y) old new eq = plugValueExact c old new eq
plugValueExact (receiverLeft false c y) old new eq = refl
plugValueExact (receiverRight true y c) old new eq = refl
plugValueExact (receiverRight false y c) old new eq = plugValueExact c old new eq

localCutAdmitted : ∀ c old new t →
  cutAllowance new ≤ cutAllowance old →
  cutAllowance (plug c old) ≤ t →
  high (interval (evaluateCut (plug c new))) ≤
    low (interval (evaluateCut (plug c new))) + t
localCutAdmitted c old new t local global =
  cutAdmitted (plug c new) t (≤-trans (plugAllowanceMono c old new local) global)

-- Floor budget conservation, without depending on a particular quotient
-- implementation. A child receives a nonnegative integer share whose
-- cross-multiplied amount does not exceed its exact geometric area share.
record AreaShare (d t : Nat) : Set where
  constructor areaShare
  field
    count quota : Nat
    scaledQuota : d * quota ≤ t * count
open AreaShare

counts : ∀ {d t} → List (AreaShare d t) → Nat
counts [] = 0
counts (a ∷ as) = count a + counts as

quotas : ∀ {d t} → List (AreaShare d t) → Nat
quotas [] = 0
quotas (a ∷ as) = quota a + quotas as

sumScaledQuotas : ∀ d t (as : List (AreaShare d t)) →
  d * quotas as ≤ t * counts as
sumScaledQuotas d t [] rewrite *-zeroʳ d | *-zeroʳ t = ≤-refl
sumScaledQuotas d t (a ∷ as)
  rewrite *-distribˡ-+ d (quota a) (quotas as)
        | *-distribˡ-+ t (count a) (counts as) =
  +-mono-≤ (scaledQuota a) (sumScaledQuotas d t as)

-- Exact parent quotient upper inequality, together with partition count,
-- proves that the sum of rounded-down child budgets fits the parent.
floorSharesFit : ∀ d t parentCount parentQuota (as : List (AreaShare d t)) →
  counts as ≡ parentCount →
  t * parentCount < d * suc parentQuota →
  quotas as ≤ parentQuota
floorSharesFit d t parentCount parentQuota as partition upper
  with *-cancelˡ-< d (quotas as) (suc parentQuota)
    (≤-<-trans (subst (λ n → d * quotas as ≤ t * n)
      partition (sumScaledQuotas d t as)) upper)
... | s≤s bound = bound

-- Receiver selection preserves the same area budget, rather than adding
-- duplicate source measure across different receiver positions.
receiverQuotaLeft : ∀ a b → cutAllowance (receiverSplit true a b) ≡ cutAllowance a
receiverQuotaLeft a b = refl

receiverQuotaRight : ∀ a b → cutAllowance (receiverSplit false a b) ≡ cutAllowance b
receiverQuotaRight a b = refl


-- Same-observation intersection. A retained receiver envelope constrains
-- the entire contribution, not an extra additive term in the transport.
-- The positive common witness is what makes the intersection nonempty.
belowMin : ∀ {v a b : Nat} → v ≤ a → v ≤ b → v ≤ (a ⊓ b)
belowMin z≤n q = z≤n
belowMin (s≤s p) (s≤s q) = s≤s (belowMin p q)

minBelowLeft : ∀ (a b : Nat) → (a ⊓ b) ≤ a
minBelowLeft zero b = z≤n
minBelowLeft (suc a) zero = z≤n
minBelowLeft (suc a) (suc b) = s≤s (minBelowLeft a b)

minBelowRight : ∀ (a b : Nat) → (a ⊓ b) ≤ b
minBelowRight zero b = z≤n
minBelowRight (suc a) zero = z≤n
minBelowRight (suc a) (suc b) = s≤s (minBelowRight a b)

meetSame : (a b : Enclosed) → value a ≡ value b → Enclosed
meetSame a b eq =
  enclosed (low a ⊔ low b) (value a) (high a ⊓ high b)
    (⊔-least (lower a) (subst (λ v → low b ≤ v) (sym eq) (lower b)))
    (belowMin (upper a) (subst (λ v → v ≤ high b) (sym eq) (upper b)))

meetRetainsLeft : ∀ a b eq →
  (low a ≤ low (meetSame a b eq)) ×
  (high (meetSame a b eq) ≤ high a)
meetRetainsLeft a b eq =
  m≤m⊔n (low a) (low b) , minBelowLeft (high a) (high b)

meetRetainsRight : ∀ a b eq →
  (low b ≤ low (meetSame a b eq)) ×
  (high (meetSame a b eq) ≤ high b)
meetRetainsRight a b eq =
  m≤n⊔m (low b) (low a) , minBelowRight (high a) (high b)

meetPreservesBudget : ∀ (a : Budgeted) b eq →
  high (meetSame (interval a) b eq) ≤
  low (meetSame (interval a) b eq) + allowance a
meetPreservesBudget a b eq =
  ≤-trans (minBelowLeft (high (interval a)) (high b))
    (≤-trans (widthBound a)
      (+-mono-≤ (m≤m⊔n (low (interval a)) (low b)) ≤-refl))

-- Revision equality is meaningful only within the SAME owning physical
-- observation function. It is not global source identity, nor evidence
-- that unrelated observations with equal integer stamps are equal.
Revision : Set
Revision = Nat × Nat

sameRevisionValue : (physical : Revision → Nat)
  {old current : Revision} → old ≡ current →
  physical old ≡ physical current
sameRevisionValue physical eq = cong physical eq

meetAtRevision : (physical : Revision → Nat)
  {old current : Revision} (a b : Enclosed) →
  value a ≡ physical old → value b ≡ physical current →
  old ≡ current → Enclosed
meetAtRevision physical a b av bv revisionEq =
  meetSame a b (trans av (trans (sameRevisionValue physical revisionEq) (sym bv)))


-- Observer code admission specializes the existing Enclosed owner.
-- The actual display transfer must be monotone on the declared scalar
-- channel (or have its nonlinear threshold preimages separately bounded).
module ColourCode where
  import Data.Nat.Properties as N
  import Relation.Binary.PropositionalEquality as E
  import DASHI.Core.QueryIndexedProjectionAdequacyExact as Query
  import DASHI.Visualisation.ColourProjectionDiagnosticsExact as Colour

  sameCode : (q : Nat → Nat) →
    (∀ {x y} → x ≤ y → q x ≤ q y) →
    (a : Enclosed) → q (low a) ≡ q (high a) →
    q (value a) ≡ q (low a)
  sameCode q mono a ends =
    N.≤-antisym
      (E.subst (λ t → q (value a) ≤ t) (sym ends) (mono (upper a)))
      (mono (lower a))

  -- Synthetic four-bin observer. All quantities are explicit; this is
  -- a finite metamer witness, not the measured CIE matching functions.
  record FourBins : Set where
    constructor bins
    field a b c d : Nat
  open FourBins

  project : FourBins → Colour.RGB3
  project (bins a b c d) = Colour.rgb3 (a + d) (b + d) (c + d)

  firstBinFilter : FourBins → FourBins
  firstBinFilter (bins a b c d) = bins a 0 0 0

  spectrumA spectrumB : FourBins
  spectrumA = bins 1 1 1 0
  spectrumB = bins 0 0 0 1

  data ColourQuery : Set where
    direct filtered : ColourQuery

  answer : ColourQuery → FourBins → Colour.RGB3
  answer direct x = project x
  answer filtered x = project (firstBinFilter x)

  semantics : Query.QuerySemantics FourBins ColourQuery Colour.RGB3
  semantics = Query.querySemantics answer

  directAdequate : Query.AdequateFor project semantics direct
  directAdequate = Query.factorsForQuery
    {project = project} {semantics = semantics} {query = direct}
    (λ rgb → rgb) (λ x → refl)

  filteredDefect : Query.QueryAdequacyDefect project semantics filtered
  filteredDefect = Query.queryAdequacyDefect
    {project = project} {semantics = semantics} {query = filtered}
    spectrumA spectrumB refl (λ ())

  filteredNotAdequate : Query.AdequateFor project semantics filtered → ⊥
  filteredNotAdequate = Query.queryAdequacyDefectBlocksFactorisation
    {project = project} {semantics = semantics} {query = filtered} filteredDefect

  -- Finite cardinal arithmetic, not a source-coding achievability result.
  rgb8Codes : 256 * 256 * 256 ≡ 16777216
  rgb8Codes = refl


  -- Count crossed thresholds instead of evaluating a transcendental
  -- transfer at run time. Order of the cuts is unnecessary for this
  -- monotonicity proof; the binary-search implementation additionally
  -- requires sorted cuts. Native Q40 cut calibration is a separate gate.
  open import Relation.Nullary using (yes; no)

  countCuts : List Nat → Nat → Nat
  countCuts [] x = 0
  countCuts (c ∷ cs) x with c ≤? x
  ... | yes _ = suc (countCuts cs x)
  ... | no _ = countCuts cs x

  countCutsMono : ∀ cs {x y} → x ≤ y → countCuts cs x ≤ countCuts cs y
  countCutsMono [] xy = z≤n
  countCutsMono (c ∷ cs) {x} {y} xy with c ≤? x | c ≤? y
  ... | yes p | yes q = s≤s (countCutsMono cs xy)
  ... | yes p | no q = ⊥-elim (q (≤-trans p xy))
  ... | no p | yes q = N.≤-step (countCutsMono cs xy)
  ... | no p | no q = countCutsMono cs xy

  thresholdAdmission : ∀ cs a →
    countCuts cs (low a) ≡ countCuts cs (high a) →
    countCuts cs (value a) ≡ countCuts cs (low a)
  thresholdAdmission cs = sameCode (countCuts cs) (countCutsMono cs)

  -- Once a region's output is determined, any sound subinterval of it
  -- retains the code. This does not require its width to reach zero.
  subintervalCode : ∀ (q : Nat → Nat) →
    (∀ {x y} → x ≤ y → q x ≤ q y) →
    (a b : Enclosed) → low a ≤ low b → high b ≤ high a →
    q (low a) ≡ q (high a) → q (low b) ≡ q (high b)
  subintervalCode q mono a b l h ends =
    N.≤-antisym
      (mono (≤-trans (lower b) (upper b)))
      (≤-trans (mono h)
        (≤-trans (≤-reflexive (sym ends)) (mono l)))

  meetPreservesCode : ∀ cs a b eq →
    countCuts cs (low a) ≡ countCuts cs (high a) →
    countCuts cs (low (meetSame a b eq)) ≡
      countCuts cs (high (meetSame a b eq))
  meetPreservesCode cs a b eq =
    subintervalCode (countCuts cs) (countCutsMono cs) a
      (meetSame a b eq)
      (proj₁ (meetRetainsLeft a b eq))
      (proj₂ (meetRetainsLeft a b eq))

-- Exact nonnegative power intervals. For an integer complex rectangle
-- the real/imaginary absolute-coordinate enclosures must be established
-- before this step, including rectangles crossing zero.
squareEnclosed : Enclosed → Enclosed
squareEnclosed a = enclosed
  (low a * low a) (value a * value a) (high a * high a)
  (*-mono-≤ (lower a) (lower a)) (*-mono-≤ (upper a) (upper a))

powerEnclosed : Enclosed → Enclosed → Enclosed
powerEnclosed re im = plus (squareEnclosed re) (squareEnclosed im)

scaleEnclosed : Nat → Enclosed → Enclosed
scaleEnclosed w a =
  enclosed (w * low a) (w * value a) (w * high a)
    (R.scaleBound w (lower a)) (R.scaleBound w (upper a))

-- Independent coherence modes add ENERGY, not complex amplitudes.
-- This consumes the existing finite sum enclosure; the mode separation
-- and common physical energy units are external physical premises.
weightedModeEnclosures : List (Nat × (Enclosed × Enclosed)) → List Enclosed
weightedModeEnclosures [] = []
weightedModeEnclosures ((w , (re , im)) ∷ xs) =
  scaleEnclosed w (powerEnclosed re im) ∷ weightedModeEnclosures xs

detectorEnergy : Enclosed → List (Nat × (Enclosed × Enclosed)) → Enclosed
detectorEnergy diffuse modes = plus diffuse (sumEnclosed (weightedModeEnclosures modes))


-- Nonnegative detector-weighted residual majorant on one original
-- finite material column. Reuse the existing area-share sum pattern
-- and the same endpoint enclosure convention. Absolute residual
-- extraction from the calibrated response and the signed triangle
-- inequality precede this scalar monotonicity step.
module MaterialColumnResidual where
  record Atom (cap : Nat) : Set where
    constructor atom
    field
      weight magnitude : Nat
      weightBound : weight ≤ cap
  open Atom

  magnitudes : ∀ {cap} → List (Atom cap) → Nat
  magnitudes [] = 0
  magnitudes (a ∷ as) = magnitude a + magnitudes as

  weighted : ∀ {cap} → List (Atom cap) → Nat
  weighted [] = 0
  weighted (a ∷ as) = weight a * magnitude a + weighted as

  weightedBound : ∀ cap (as : List (Atom cap)) →
    weighted as ≤ cap * magnitudes as
  weightedBound cap [] rewrite *-zeroʳ cap = ≤-refl
  weightedBound cap (a ∷ as)
    rewrite *-distribˡ-+ cap (magnitude a) (magnitudes as) =
      +-mono-≤ (*-mono-≤ (weightBound a) ≤-refl)
                (weightedBound cap as)


-- Receiver children are alternative domains, not additive fields.
-- A common admitted observation on a complete cover is sufficient
-- for the parent even when its own numerical enclosure is too wide.
module ReceiverObservationCoarsening where
  open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
  import Data.Nat.Properties as N

  coarsenCover : ∀ {X A : Set} (observe : X → A)
    (Parent Left Right : X → Set) (code : A) →
    (∀ x → Parent x → Left x ⊎ Right x) →
    (∀ x → Left x → observe x ≡ code) →
    (∀ x → Right x → observe x ≡ code) →
    ∀ x → Parent x → observe x ≡ code
  coarsenCover observe Parent Left Right code cover left right x p
    with cover x p
  ... | inj₁ l = left x l
  ... | inj₂ r = right x r

  Closed : Nat → Nat → Nat → Set
  Closed lo hi x = (lo ≤ x) × (x ≤ hi)

  closedSplit : ∀ lo mid hi x →
    Closed lo hi x → Closed lo mid x ⊎ Closed mid hi x
  closedSplit lo mid hi x (l , h) with N.≤-total x mid
  ... | inj₁ xm = inj₁ (l , xm)
  ... | inj₂ mx = inj₂ (mx , h)

  -- Use one axis at a time, retaining the other coordinate through
  -- the split. The signed Q40 receiver coordinate can be translated
  -- into a nonnegative integer grid before this finite cover lemma.
  closedCode : ∀ {A : Set} (observe : Nat → A) lo mid hi code →
    (∀ x → Closed lo mid x → observe x ≡ code) →
    (∀ x → Closed mid hi x → observe x ≡ code) →
    ∀ x → Closed lo hi x → observe x ≡ code
  closedCode observe lo mid hi code =
    coarsenCover observe (Closed lo hi) (Closed lo mid)
      (Closed mid hi) code (closedSplit lo mid hi)


-- Nonnegative cleared-denominator seams of the source-wide RS prior.
-- Physical r>=gap, positive denominator and exact real embedding are
-- separate. These do not establish the analytic RS propagation law.
module CoarseFieldMajorant where
  import Data.Nat.Properties as N

  distanceSquareMono : ∀ z r → z ≤ r → z * z ≤ r * r
  distanceSquareMono z r p = *-mono-≤ p p

  distanceCubeMono : ∀ z r → z ≤ r → z * z * z ≤ r * r * r
  distanceCubeMono z r p = *-mono-≤ (distanceSquareMono z r p) p

  twoComponentPower : ∀ a b → a * a + b * b ≤ (a + b) * (a + b)
  twoComponentPower a b =
    ≤-trans
      (+-mono-≤ (*-mono-≤ ≤-refl (N.m≤m+n a b))
                (*-mono-≤ ≤-refl (N.m≤n+m b a)))
      (≤-reflexive (sym (R.mergeCoefficients a b (a + b))))

  boundedComponentPower : ∀ a b A B →
    a ≤ A → b ≤ B → a * a + b * b ≤ (A + B) * (A + B)
  boundedComponentPower a b A B p q =
    ≤-trans (+-mono-≤ (*-mono-≤ p p) (*-mono-≤ q q))
            (twoComponentPower A B)

-- Reuse a physical field constraint only for its own unchanged
-- source revision. Other sources and the terminal observer may change.
-- The owner-local observation function and common point/phase frame
-- are explicit parameters, not inferred from equal integer stamps.
module SourceLocalReuse where
  retainedField : ∀ {X A : Set} (field : Nat → X → A)
    {old current : Nat} → old ≡ current →
    ∀ x → field old x ≡ field current x
  retainedField field refl x = refl

  retainedPredicate : ∀ {X A : Set} (field : Nat → X → A)
    (P : A → Set) {old current : Nat} → old ≡ current →
    ∀ x → P (field old x) → P (field current x)
  retainedPredicate field P eq x proof =
    subst P (retainedField field eq x) proof


-- Positive pointwise surface comparison at the exact finite numerator
-- seam. Both the regional kernel mass and source field are enclosed.
-- The continuum integral, norm contraction and passage to the fixed
-- point are separate obligations; no uniform-field assumption here.
module SurfaceComparison where
  productEnclosed : Enclosed → Enclosed → Enclosed
  productEnclosed a b = enclosed
    (low a * low b) (value a * value b) (high a * high b)
    (*-mono-≤ (lower a) (lower b)) (*-mono-≤ (upper a) (upper b))

  terms : List (Enclosed × Enclosed) → List Enclosed
  terms [] = []
  terms ((k , x) ∷ xs) = productEnclosed k x ∷ terms xs

  probe : Enclosed → List (Enclosed × Enclosed) → Enclosed
  probe emission xs = plus emission (sumEnclosed (terms xs))

  -- The probe is an additional constraint on the same physical
  -- observation. Its exact witness must agree with the old section.
  retainedProbe : (old emission : Enclosed) →
    (xs : List (Enclosed × Enclosed)) →
    value old ≡ value (probe emission xs) → Enclosed
  retainedProbe old emission xs eq = meetSame old (probe emission xs) eq

  -- General finite monotone comparison iteration. Lower, physical and
  -- upper maps act on the same pointwise indexed state space. Their
  -- one-step ordering is supplied by the positive integral/row bounds.
  -- No limit or convergence theorem is hidden in this finite induction.
  module Iterates {X : Set} where
    State : Set
    State = X → Nat

    _≤s_ : State → State → Set
    f ≤s g = ∀ x → f x ≤ g x

    iterate : (State → State) → Nat → State → State
    iterate f zero x = x
    iterate f (suc n) x = f (iterate f n x)

    sandwich : (L F U : State → State) →
      (∀ {x y} → x ≤s y → L x ≤s L y) →
      (∀ {x y} → x ≤s y → U x ≤s U y) →
      (∀ x → L x ≤s F x) → (∀ x → F x ≤s U x) →
      ∀ n l x u → l ≤s x → x ≤s u →
      (iterate L n l ≤s iterate F n x) ×
      (iterate F n x ≤s iterate U n u)
    sandwich L F U ml mu lf fu zero l x u lx xu = lx , xu
    sandwich L F U ml mu lf fu (suc n) l x u lx xu
      with sandwich L F U ml mu lf fu n l x u lx xu
    ... | a , b =
      (λ i → ≤-trans (ml a i) (lf (iterate F n x) i)) ,
      (λ i → ≤-trans (fu (iterate F n x) i) (mu b i))


-- A selected physical row can tighten independently of every other
-- row. The entire old state remains valid at the same scene revision.
-- Explicit pointwise enclosure families retain the exact witness.
module DeferredSurfaceRows where
  open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

  Covers : ∀ {X : Set} → (X → Nat) → (X → Enclosed) → Set
  Covers f b = ∀ x → value (b x) ≡ f x

  localMeet : ∀ {X : Set} (f : X → Nat) (old probe : X → Enclosed) →
    Covers f old → Covers f probe → X → Enclosed
  localMeet f old probe ho hp x =
    meetSame (old x) (probe x) (trans (ho x) (sym (hp x)))

  -- Lower and upper endpoints of the selected meet remain inside
  -- the old enclosure. Unselected sections need no new proof.
  retained : ∀ {X : Set} (f : X → Nat) (old probe : X → Enclosed)
    (ho : Covers f old) (hp : Covers f probe) x →
    (low (old x) ≤ low (localMeet f old probe ho hp x)) ×
    (high (localMeet f old probe ho hp x) ≤ high (old x))
  retained f old probe ho hp x =
    meetRetainsLeft (old x) (probe x) (trans (ho x) (sym (hp x)))

  -- At each point of a complete two-child cover, inherit the parent
  -- enclosure even before acquiring either new child transport row.
  inheritCover : ∀ {X : Set} (f : X → Nat)
    (Parent Left Right : X → Set) (lo hi : Nat) →
    (∀ x → Parent x → Left x ⊎ Right x) →
    (∀ x → Parent x → (lo ≤ f x) × (f x ≤ hi)) →
    ∀ x → Parent x →
      ((Left x × ((lo ≤ f x) × (f x ≤ hi))) ⊎
       (Right x × ((lo ≤ f x) × (f x ≤ hi))))
  inheritCover f Parent Left Right lo hi cover bounds x p with cover x p
  ... | inj₁ l = inj₁ (l , bounds x p)
  ... | inj₂ r = inj₂ (r , bounds x p)


-- Internal source nodes bound EVERY descendant value, not their sum.
-- A child cover selects a pointwise hull witness. Source contributions
-- themselves are additive after integration. Reuse the same Enclosed
-- and same-witness meet used by the original regional owner.
module HierarchicalSourceCut where
  open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

  hullLeft : Enclosed → Enclosed → Enclosed
  hullLeft a b =
    enclosed (low a ⊓ low b) (value a) (high a ⊔ high b)
      (≤-trans (minBelowLeft (low a) (low b)) (lower a))
      (≤-trans (upper a) (m≤m⊔n (high a) (high b)))

  hullRight : Enclosed → Enclosed → Enclosed
  hullRight a b =
    enclosed (low a ⊓ low b) (value b) (high a ⊔ high b)
      (≤-trans (minBelowRight (low a) (low b)) (lower b))
      (≤-trans (upper b) (m≤n⊔m (high a) (high b)))

  hullCover : ∀ {X : Set} (f : X → Nat)
    (Parent Left Right : X → Set) (loL hiL loR hiR : Nat) →
    (∀ x → Parent x → Left x ⊎ Right x) →
    (∀ x → Left x → (loL ≤ f x) × (f x ≤ hiL)) →
    (∀ x → Right x → (loR ≤ f x) × (f x ≤ hiR)) →
    ∀ x → Parent x →
      ((loL ⊓ loR) ≤ f x) × (f x ≤ (hiL ⊔ hiR))
  hullCover f Parent Left Right loL hiL loR hiR cover left right x p
    with cover x p
  ... | inj₁ l with left x l
  ...   | lowProof , highProof =
    ≤-trans (minBelowLeft loL loR) lowProof ,
    ≤-trans highProof (m≤m⊔n hiL hiR)
  hullCover f Parent Left Right loL hiL loR hiR cover left right x p
    | inj₂ r with right x r
  ...   | lowProof , highProof =
    ≤-trans (minBelowRight loL loR) lowProof ,
    ≤-trans highProof (m≤n⊔m hiL hiR)

  -- Complete source refinement needs the physical additive partition
  -- identity (boundary measure zero and no omitted source mass).
  -- Once supplied, a finer sum meets the original contribution.
  refineContribution : (parent a b : Enclosed) →
    value parent ≡ value (plus a b) → Enclosed
  refineContribution parent a b exactPartition =
    meetSame parent (plus a b) exactPartition

  refineRetains : ∀ parent a b eq →
    (low parent ≤ low (refineContribution parent a b eq)) ×
    (high (refineContribution parent a b eq) ≤ high parent)
  refineRetains parent a b eq =
    meetRetainsLeft parent (plus a b) eq


-- Retain the SAME complete source partition, replacing exactly one
-- additive contribution. Endpoint removal uses the original
-- replaceExact lemma, not generic interval subtraction.
module RetainedActiveSourceCut where
  replaceEndpoints : (rest old new : Enclosed) →
    ((((low rest + low old) ∸ low old) + low new) ≡
      (low rest + low new)) ×
    ((((high rest + high old) ∸ high old) + high new) ≡
      (high rest + high new))
  replaceEndpoints rest old new =
    replaceExact (low rest) (low old) (low new) ,
    replaceExact (high rest) (high old) (high new)

  replaceChildren : (rest old l r : Enclosed) →
    ((((low rest + low old) ∸ low old) + (low l + low r)) ≡
      (low rest + (low l + low r))) ×
    ((((high rest + high old) ∸ high old) + (high l + high r)) ≡
      (high rest + (high l + high r)))
  replaceChildren rest old l r =
    replaceExact (low rest) (low old) (low l + low r) ,
    replaceExact (high rest) (high old) (high l + high r)

  -- The old best total is admissible as a meet only at the same
  -- physical revision, not merely the same active geometric cut.
  retainBest : (physical : Revision → Nat) →
    {old current : Revision} → (prior fresh : Enclosed) →
    value prior ≡ physical old → value fresh ≡ physical current →
    old ≡ current → Enclosed
  retainBest physical prior fresh p f eq =
    meetAtRevision physical prior fresh p f eq

  -- Unchanged coefficient/field identities suffice for the positive
  -- term itself. Other terms and the terminal observation may change.
  reuseTerm : ∀ {a a' b b' : Nat} →
    a ≡ a' → b ≡ b' → a * b ≡ a' * b'
  reuseTerm refl refl = refl

-- The diffuse term stays nonnegative energy. Its exact Q40-to-Q80
-- numerator regrid is multiplication by the common scale. This is
-- not a conversion of energy into a coherent field coordinate.
module MixedEnergyRegrid where
  regridAddition : ∀ scale a b →
    scale * (a + b) ≡ scale * a + scale * b
  regridAddition scale a b = *-distribˡ-+ scale a b

  regridTotal : ∀ scale diffuse modes →
    scale * value (detectorEnergy diffuse modes) ≡
    scale * value (plus diffuse (sumEnclosed (weightedModeEnclosures modes)))
  regridTotal scale diffuse modes = refl


-- A scene receiver consumes a forest of complete source cuts. The
-- mass bound is the SUM of the complete pair masses; no independent
-- per-plane unit-mass hypothesis is promoted to a scene unit bound.
module OrientedSceneForest where
  open SurfaceComparison

  pairContribution : List (Enclosed × Enclosed) → Enclosed
  pairContribution xs = sumEnclosed (terms xs)

  forestContributions : List (List (Enclosed × Enclosed)) → List Enclosed
  forestContributions [] = []
  forestContributions (xs ∷ xss) =
    pairContribution xs ∷ forestContributions xss

  row : Enclosed → Enclosed →
    List (List (Enclosed × Enclosed)) → Enclosed
  row emission reflectance xss =
    plus emission (productEnclosed reflectance
      (sumEnclosed (forestContributions xss)))

  -- One fixed physical receiver witness; different source trees
  -- may be opened to different depths. This is the finite seam,
  -- not a proof of continuum integration or exclusive visibility.
  tighten : (old emission reflectance : Enclosed) →
    (xss : List (List (Enclosed × Enclosed))) →
    value old ≡ value (row emission reflectance xss) → Enclosed
  tighten old emission reflectance xss eq =
    meetSame old (row emission reflectance xss) eq

  tightenRetains : ∀ old emission reflectance xss eq →
    (low old ≤ low (tighten old emission reflectance xss eq)) ×
    (high (tighten old emission reflectance xss eq) ≤ high old)
  tightenRetains old emission reflectance xss eq =
    meetRetainsLeft old (row emission reflectance xss) eq

  -- The upper bound on the COMPLETE row mass, after reflectance,
  -- is the admission witness. Strict contraction of the real
  -- integral operator and the common physical chart remain external.
  combinedRowBound : ∀ (reflectance : Enclosed)
    (masses : List Enclosed) →
    value (productEnclosed reflectance (sumEnclosed masses)) ≤
      high (productEnclosed reflectance (sumEnclosed masses))
  combinedRowBound reflectance masses =
    upper (productEnclosed reflectance (sumEnclosed masses))

  -- Opening one source within the forest preserves endpoint
  -- replacement independently of all other source roots.
  openSource : ∀ rest parent left right →
    ((((low rest + low parent) ∸ low parent) +
      (low left + low right)) ≡
      (low rest + (low left + low right))) ×
    ((((high rest + high parent) ∸ high parent) +
      (high left + high right)) ≡
      (high rest + (high left + high right)))
  openSource = RetainedActiveSourceCut.replaceChildren


-- Weighted positive comparison. Integer numerators at a common
-- denominator; the real embedding and positive scale are external.
module WeightedSceneComparison where
  import Data.Nat.Properties as N

  record Atom (radius : Nat) : Set where
    constructor atom
    field
      coefficient weight magnitude : Nat
      magnitudeBound : magnitude ≤ radius * weight
  open Atom

  weightedMass : ∀ {r} → List (Atom r) → Nat
  weightedMass [] = 0
  weightedMass (a ∷ as) = coefficient a * weight a + weightedMass as

  response : ∀ {r} → List (Atom r) → Nat
  response [] = 0
  response (a ∷ as) = coefficient a * magnitude a + response as

  reassociate : ∀ a r w → a * (r * w) ≡ r * (a * w)
  reassociate a r w =
    trans (sym (N.*-assoc a r w))
      (trans (cong (λ x → x * w) (N.*-comm a r))
        (N.*-assoc r a w))

  weightedBound : ∀ r (as : List (Atom r)) →
    response as ≤ r * weightedMass as
  weightedBound r [] rewrite N.*-zeroʳ r = ≤-refl
  weightedBound r (a ∷ as)
    rewrite N.*-distribˡ-+ r (coefficient a * weight a) (weightedMass as) =
      +-mono-≤
        (≤-trans (R.scaleBound (coefficient a) (magnitudeBound a))
          (≤-reflexive (reassociate (coefficient a) r (weight a))))
        (weightedBound r as)

  -- If the complete weighted row has a checked budget, the same
  -- budget controls the response to every field with this majorant.
  admittedRow : ∀ r (as : List (Atom r)) budget →
    weightedMass as ≤ budget → response as ≤ r * budget
  admittedRow r as budget p =
    ≤-trans (weightedBound r as) (R.scaleBound r p)

  -- An old field and an additive correction are not a same-revision
  -- meet until the translated witness is identified with the new one.
  -- For signed corrections, an explicit common translation precedes
  -- this nonnegative numerator seam.
  transportedMeet : (old correction prior : Enclosed) →
    value (plus old correction) ≡ value prior → Enclosed
  transportedMeet old correction prior eq =
    meetSame (plus old correction) prior eq

  transportedRetainsPrior : ∀ old correction prior eq →
    (low prior ≤ low (transportedMeet old correction prior eq)) ×
    (high (transportedMeet old correction prior eq) ≤ high prior)
  transportedRetainsPrior old correction prior eq =
    meetRetainsRight (plus old correction) prior eq


-- Exclusive angular ownership on a COMPLETE finite cover. Each atom
-- has exactly one label; unresolved support is charged once against
-- the common cap, not duplicated as independently certain sources.
-- Cube-face chart coverage up to null seams, cosine Jacobian,
-- first-hit existence and continuum integration are external premises.
module FirstHitAngularCover where
  import Data.Nat.Properties as N

  data Label : Set where
    hit : Nat → Label
    absorbed escape unresolved : Label

  record Cell : Set where
    constructor cell
    field
      label : Label
      mass : Nat
  open Cell

  eligible : Cell → Nat
  eligible (cell (hit _) m) = m
  eligible (cell absorbed m) = 0
  eligible (cell escape m) = 0
  eligible (cell unresolved m) = m

  eligibleBound : ∀ c → eligible c ≤ mass c
  eligibleBound (cell (hit _) m) = ≤-refl
  eligibleBound (cell absorbed m) = z≤n
  eligibleBound (cell escape m) = z≤n
  eligibleBound (cell unresolved m) = ≤-refl

  total : List Cell → Nat
  total [] = 0
  total (c ∷ cs) = mass c + total cs

  eligibleTotal : List Cell → Nat
  eligibleTotal [] = 0
  eligibleTotal (c ∷ cs) = eligible c + eligibleTotal cs

  completeBudget : ∀ cs → eligibleTotal cs ≤ total cs
  completeBudget [] = ≤-refl
  completeBudget (c ∷ cs) =
    +-mono-≤ (eligibleBound c) (completeBudget cs)

  -- Positive field majorant on both resolved and unresolved support.
  -- The measured normalized hemisphere mass is supplied as a premise,
  -- not inferred from independent per-surface form factors.
  record FieldCell (cap : Nat) : Set where
    constructor fieldCell
    field
      geometry : Cell
      outgoing : Nat
      bounded : outgoing ≤ cap
  open FieldCell

  response : ∀ {cap} → List (FieldCell cap) → Nat
  response [] = 0
  response (c ∷ cs) = eligible (geometry c) * outgoing c + response cs

  support : ∀ {cap} → List (FieldCell cap) → List Cell
  support [] = []
  support (c ∷ cs) = geometry c ∷ support cs

  responseBound : ∀ cap (cs : List (FieldCell cap)) →
    response cs ≤ eligibleTotal (support cs) * cap
  responseBound cap [] = ≤-refl
  responseBound cap (c ∷ cs)
    rewrite R.mergeCoefficients (eligible (geometry c))
      (eligibleTotal (support cs)) cap =
    +-mono-≤ (R.scaleBound (eligible (geometry c)) (bounded c))
      (responseBound cap cs)

  jointCap : ∀ cap (cs : List (FieldCell cap)) budget →
    total (support cs) ≤ budget → response cs ≤ budget * cap
  jointCap cap cs budget p =
    ≤-trans (responseBound cap cs)
      (*-mono-≤ (≤-trans (completeBudget (support cs)) p) ≤-refl)
