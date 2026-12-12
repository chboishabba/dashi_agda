module DASHI.Geometry.SeaMeInItDifferentialTransportExact where

open import DASHI.Core.Prelude
import DASHI.Core.ReopenableConsumerInterventionKernelExact as I
import DASHI.Core.ConsumerDescentMinimalObserverExact as C
open import Agda.Builtin.Maybe using (Maybe; nothing; just)
import DASHI.Programmes.RTXLightTransportRefinementExact as RTX

-- Exact discrete interventions, not an assertion that arbitrary finite
-- secants equal a continuous derivative. The existing Intertwiner owns
-- the correspondence law. Here the input is a state/direction probe.
Probe : Set → Set → Set
Probe State Direction = State × Direction

ResponseLaw : ∀ {State Direction Response : Set} →
  (Probe State Direction → Response) →
  (Probe State Direction → Response) → Set₁
ResponseLaw expected executed =
  I.Intertwiner (λ x → x) (λ x → x) expected executed

-- Composition along a material-addressed route: every stage must agree
-- on the actual probe, not merely agree at the unperturbed geometry.
composeResponse :
  ∀ {A B C : Set} {f f′ : A → B} {g g′ : B → C} →
  I.Intertwiner (λ x → x) (λ x → x) f f′ →
  I.Intertwiner (λ x → x) (λ x → x) g g′ →
  I.Intertwiner (λ x → x) (λ x → x)
    (λ a → g (f a)) (λ a → g′ (f′ a))
composeResponse {f = f} {f′ = f′} {g′ = g′} p q =
  I.intertwiner λ a →
    trans (I.commutes q (f a)) (cong g′ (I.commutes p a))

-- A legitimate stationary/unobservable direction has a connected
-- zero response. It is not the same object as an absent derivative.
data Derivative (A : Set) : Set where
  connected : A → Derivative A
  disconnected : Derivative A

connectedNotAbsent : ∀ {A : Set} (a : A) →
  connected a ≡ disconnected → ⊥
connectedNotAbsent a ()

expectedIdentity : Probe Nat Nat → Derivative Nat
expectedIdentity (x , dx) = connected dx

stoppedIdentity : Probe Nat Nat → Derivative Nat
stoppedIdentity _ = disconnected

-- Forward values are identical, but intervention semantics differ.
forwardIdentity : Nat → Nat
forwardIdentity x = x

forwardAgreement : (x : Nat) → forwardIdentity x ≡ x
forwardAgreement x = refl

stoppedDefect : I.IntertwiningDefect (λ x → x) (λ x → x)
  expectedIdentity stoppedIdentity
stoppedDefect = I.intertwiningDefect (0 , 1) (connectedNotAbsent 1)

stopCannotRealiseResponse :
  ResponseLaw expectedIdentity stoppedIdentity → ⊥
stopCannotRealiseResponse p =
  I.intertwiningDefectContradictsIntertwiner p stoppedDefect

zeroIsNotDisconnected :
  expectedIdentity (0 , 0) ≡ stoppedIdentity (0 , 0) → ⊥
zeroIsNotDisconnected = connectedNotAbsent 0

-- Pelvis centering cancels a common translation exactly. This finite
-- natural-coordinate model avoids mistaking a known gauge for a fault.
center : Nat → Nat → Nat
center origin joint = joint ∸ origin

cancelOrigin : (o d : Nat) → (o + d) ∸ o ≡ d
cancelOrigin zero d = refl
cancelOrigin (suc o) d = cancelOrigin o d

translationGauge : (origin offset shift : Nat) →
  center (origin + shift) ((origin + offset) + shift) ≡
  center origin (origin + offset)
translationGauge origin offset shift =
  trans (cong (λ x → x ∸ (origin + shift)) (+-assoc origin offset shift))
    (trans (cong (λ x → (origin + x) ∸ (origin + shift)) (+-comm offset shift))
      (trans (cong (λ x → x ∸ (origin + shift)) (sym (+-assoc origin shift offset)))
        (trans (cancelOrigin (origin + shift) offset)
               (sym (cancelOrigin origin offset)))))

-- The target outgoing direction must be pulled back through the actual
-- parent transform. A direction observed in a world chart is not itself
-- a local rotation. No twist is inferred from a single direction.
parentRelativeReadback :
  ∀ {Direction : Set} (parent inverse : Direction → Direction) →
  ((x : Direction) → parent (inverse x) ≡ x) →
  (world : Direction) → parent (inverse world) ≡ world
parentRelativeReadback parent inverse rightInverse world = rightInverse world

-- Straight travel along a limb: incoming and outgoing travel agree,
-- but the outward vector towards the previous joint has the opposite sign.
data Ray : Set where
  forwardRay backwardRay : Ray

reverseRay : Ray → Ray
reverseRay forwardRay = backwardRay
reverseRay backwardRay = forwardRay

sameRay : Ray → Ray → Nat
sameRay forwardRay forwardRay = 1
sameRay forwardRay backwardRay = 0
sameRay backwardRay forwardRay = 0
sameRay backwardRay backwardRay = 1

straightTravel : sameRay forwardRay forwardRay ≡ 1
straightTravel = refl

outwardConventionDiffers : sameRay (reverseRay forwardRay) forwardRay ≡ 0
outwardConventionDiffers = refl

straightOutwardNotTravel :
  sameRay (reverseRay forwardRay) forwardRay ≡
  sameRay forwardRay forwardRay → ⊥
straightOutwardNotTravel ()

-- Shape and nuisance responses may be connected but observationally aliased.
-- Calibrating the nuisance coordinate reopens the consumer.
aliasedObservation : Nat × Nat → Nat
aliasedObservation (shape , nuisance) = shape + nuisance

shapeNuisanceCollision :
  C.ConsumerNonDescentWitness aliasedObservation proj₁
shapeNuisanceCollision =
  C.consumerNonDescentWitness (1 , 0) (0 , 1) refl (λ ())

connectedDoesNotIdentifyShape :
  C.ConsumerSufficient aliasedObservation proj₁ → ⊥
connectedDoesNotIdentifyShape =
  C.nonDescentWitnessBlocksSufficiency shapeNuisanceCollision

calibratedObservation : Nat × Nat → Nat × Nat
calibratedObservation (shape , nuisance) = (shape + nuisance) , nuisance

calibratedShape : Nat × Nat → Nat
calibratedShape (observed , nuisance) = observed ∸ nuisance

cancelNuisance : (shape nuisance : Nat) → (shape + nuisance) ∸ nuisance ≡ shape
cancelNuisance shape nuisance =
  trans (cong (λ x → x ∸ nuisance) (+-comm shape nuisance))
        (cancelOrigin nuisance shape)

calibratedShapeReadback : (p : Nat × Nat) →
  calibratedShape (calibratedObservation p) ≡ proj₁ p
calibratedShapeReadback (shape , nuisance) = cancelNuisance shape nuisance

calibratedSufficient :
  C.ConsumerSufficient calibratedObservation proj₁
calibratedSufficient x y eq =
  trans (sym (calibratedShapeReadback x))
    (trans (cong calibratedShape eq) (calibratedShapeReadback y))


-- Finite exact control for a truncated weak nuisance column.
-- The scale is the number of nuisance units that can cancel one shape unit.
-- The retained camera coordinate may be identical while the shape changes.
weakObservation : Nat → Nat × Nat → Nat
weakObservation d (shape , nuisance) = d * shape + nuisance

weakNuisanceCollision : (d : Nat) →
  C.ConsumerNonDescentWitness (weakObservation d) proj₁
weakNuisanceCollision d =
  C.consumerNonDescentWitness (1 , 0) (0 , d)
    (trans (cong (λ x → x + 0) (*-identityʳ d))
      (trans (+-identityʳ d) (sym (cong (λ x → x + d) (*-zeroʳ d)))))
    (λ ())

truncationDoesNotIdentifyShape : (d : Nat) →
  C.ConsumerSufficient (weakObservation d) proj₁ → ⊥
truncationDoesNotIdentifyShape d =
  C.nonDescentWitnessBlocksSufficiency (weakNuisanceCollision d)

-- Exact monotone budget accounting in nonnegative integer norm units.
-- Projected observation discrepancy, omitted-nuisance response and
-- difference-linearization remainder must be charged together.
-- This lemma does not construct a real SVD or certify floating point bounds.
profileBudget : Nat → Nat → Nat → Nat
profileBudget obs omitted remainder = (obs + omitted) + remainder

profileBudgetMonotone :
  ∀ {a b c A B C′ : Nat} →
  a ≤ A → b ≤ B → c ≤ C′ →
  profileBudget a b c ≤ profileBudget A B C′
profileBudgetMonotone pa pb pc = +-mono-≤ (+-mono-≤ pa pb) pc

-- An exact zero observation does not pay a positive omitted response.
zeroObservationWithOmitted :
  (omitted : Nat) → profileBudget 0 omitted 0 ≡ omitted
zeroObservationWithOmitted omitted = +-identityʳ omitted


-- Finite-domain skeletal observation: exact scalar camera-scale cross-term.
-- Nonnegative integer model of the bilinear expansion; not an assertion
-- that the floating SO(3) implementation is kernel-verified.
scaleShapeExpansion : (s ds d dd : Nat) →
  (s + ds) * (d + dd) ≡ ((s * d + ds * d) + s * dd) + ds * dd
scaleShapeExpansion s ds d dd =
  trans (*-distribˡ-+ (s + ds) d dd)
    (trans
      (cong₂ _+_ (*-distribʳ-+ d s ds) (*-distribʳ-+ dd s ds))
      (sym (+-assoc (s * d + ds * d) (s * dd) (ds * dd))))

-- The cross-term survives even with zero base scale and displacement.
-- Omitting it cannot reproduce the observation on the whole finite domain.
scaleShapeCrossWitness : (0 + 1) * (0 + 1) ≡ 1
scaleShapeCrossWitness = refl

scaleShapeLinearWitness : (0 * 0 + 1 * 0) + 0 * 1 ≡ 0
scaleShapeLinearWitness = refl

scaleShapeCrossNotLinear :
  (0 + 1) * (0 + 1) ≡ (0 * 0 + 1 * 0) + 0 * 1 → ⊥
scaleShapeCrossNotLinear ()

-- The parent-chain envelope must charge all edge contributions.
-- Each constructor carries an actual local majorization.
data EdgeEnvelope : List Nat → List Nat → Set where
  emptyEdges : EdgeEnvelope [] []
  addEdge : ∀ {e b es bs} → e ≤ b → EdgeEnvelope es bs →
    EdgeEnvelope (e ∷ es) (b ∷ bs)

pathTotal : List Nat → Nat
pathTotal [] = 0
pathTotal (x ∷ xs) = x + pathTotal xs

pathEnvelope : ∀ {es bs} → EdgeEnvelope es bs →
  pathTotal es ≤ pathTotal bs
pathEnvelope emptyEdges = z≤n
pathEnvelope (addEdge eb tail) = +-mono-≤ eb (pathEnvelope tail)

-- Two candidates are compared at one base. The triangle-bound premise
-- is charged by both endpoint bounds, not just a single endpoint.
pairwiseRemainderBudget : ∀ {actual e₁ e₂ bound : Nat} →
  actual ≤ e₁ + e₂ → e₁ ≤ bound → e₂ ≤ bound →
  actual ≤ bound + bound
pairwiseRemainderBudget tri left right =
  ≤-trans tri (+-mono-≤ left right)


-- Active acquisition extends the same observer fibre; a valid old
-- consumer theorem cannot be lost by retaining an extra observation.
augmentObservationSufficient :
  ∀ {State A B Outcome : Set}
    {old : State → A} {new : State → B} {consumer : State → Outcome} →
  C.ConsumerSufficient old consumer →
  C.ConsumerSufficient (λ s → old s , new s) consumer
augmentObservationSufficient oldSufficient x y eq =
  oldSufficient x y (cong proj₁ eq)

-- Integer analogue of convex mixing with a common denominator D.
-- Any nonnegative weighted combination of already valid quadratic
-- bounds is valid; this proves budget algebra, not a real QR theorem.
data WeightedEnvelope (D : Nat) : List (Nat × Nat) → Set where
  noWeights : WeightedEnvelope D []
  addWeight : ∀ {w e rest} → e ≤ D → WeightedEnvelope D rest →
    WeightedEnvelope D ((w , e) ∷ rest)

weightTotal : List (Nat × Nat) → Nat
weightTotal [] = 0
weightTotal ((w , e) ∷ rest) = w + weightTotal rest

weightedTotal : List (Nat × Nat) → Nat
weightedTotal [] = 0
weightedTotal ((w , e) ∷ rest) = w * e + weightedTotal rest

weightedEnvelopeSound : ∀ {D rows} → WeightedEnvelope D rows →
  weightedTotal rows ≤ weightTotal rows * D
weightedEnvelopeSound noWeights = z≤n
weightedEnvelopeSound {D} (addWeight {w} {e} {rest} eb tail) =
  subst (λ z → w * e + weightedTotal rest ≤ z)
    (sym (*-distribʳ-+ D w (weightTotal rest)))
    (+-mono-≤ (*-mono-≤ ≤-refl eb) (weightedEnvelopeSound tail))

-- Controlled acquisition: visible width, hidden depth and pose nuisance.
AcquisitionState : Set
AcquisitionState = Nat × (Nat × Nat)

frontObservation : AcquisitionState → Nat
frontObservation = proj₁

depthConsumer : AcquisitionState → Nat
depthConsumer s = proj₁ (proj₂ s)

freeSideObservation : AcquisitionState → Nat × Nat
freeSideObservation (w , (d , p)) = w , (d + p)

repeatFrontCollision :
  C.ConsumerNonDescentWitness (λ s → frontObservation s , frontObservation s) depthConsumer
repeatFrontCollision =
  C.consumerNonDescentWitness (0 , (0 , 1)) (0 , (1 , 0)) refl (λ ())

freeSideCollision : C.ConsumerNonDescentWitness freeSideObservation depthConsumer
freeSideCollision =
  C.consumerNonDescentWitness (0 , (0 , 1)) (0 , (1 , 0)) refl (λ ())

calibratedSideObservation : AcquisitionState → Nat × Nat
calibratedSideObservation s = frontObservation s , depthConsumer s

calibratedSideSufficient :
  C.ConsumerSufficient calibratedSideObservation depthConsumer
calibratedSideSufficient x y eq = cong proj₂ eq


-- Surface regressor cancellation: two different material point coordinates
-- give the same sum, hence the same average wherever division is defined.
-- This witness is independent of every subsequent skeletal-only observer.
-- Model attribution: Loper, Mahmood, Romero, Pons-Moll, Black,
-- SMPL: A Skinned Multi-Person Linear Model (2015),
-- DOI 10.1145/2816795.2818013. Finite witness here is independent.
regressedPair : Nat × Nat → Nat
regressedPair (a , b) = a + b

surfaceRegressorCollision :
  C.ConsumerNonDescentWitness regressedPair proj₁
surfaceRegressorCollision =
  C.consumerNonDescentWitness (1 , 3) (2 , 2) refl (λ ())

-- Any number of poses/cameras can be packed into Outcome. If the entire
-- observer factors through the same skeletal carrier, the collision survives.
skeletalOnlyCollision :
  ∀ {Outcome : Set} (observe : Nat → Outcome) →
  C.ConsumerNonDescentWitness (λ s → observe (regressedPair s)) proj₁
skeletalOnlyCollision observe =
  C.consumerNonDescentWitness (1 , 3) (2 , 2)
    (cong observe refl) (λ ())

skeletalOnlyCannotRecoverSurface :
  ∀ {Outcome : Set} (observe : Nat → Outcome) →
  C.ConsumerSufficient (λ s → observe (regressedPair s)) proj₁ → ⊥
skeletalOnlyCannotRecoverSurface observe =
  C.nonDescentWitnessBlocksSufficiency (skeletalOnlyCollision observe)

-- Direct addressed observation restores this particular surface consumer.
surfaceAugmentationSufficient :
  C.ConsumerSufficient (λ s → regressedPair s , proj₁ s) proj₁
surfaceAugmentationSufficient x y eq = cong proj₂ eq

-- Squared-length observation contains a quadratic increment. This exact
-- natural scalar specialization uses the existing scale/shape expansion;
-- continuous signed vector inner products remain a separate proof boundary.
squaredSpanExpansion : (d h : Nat) →
  (d + h) * (d + h) ≡ ((d * d + h * d) + d * h) + h * h
squaredSpanExpansion d h = scaleShapeExpansion d h d h


-- Moving silhouette support: finite maximum and common nonnegative
-- remainder interval. Attribution: Aldo Laurentini, The Visual Hull
-- Concept for Silhouette-Based Image Understanding (1994),
-- DOI 10.1109/34.273735. The following finite witnesses are independent.
supportMax : Nat → Nat → Nat
supportMax zero y = y
supportMax (suc x) zero = suc x
supportMax (suc x) (suc y) = suc (supportMax x y)

supportMaxUpper : ∀ {x y bound} →
  x ≤ bound → y ≤ bound → supportMax x y ≤ bound
supportMaxUpper {zero} p q = q
supportMaxUpper {suc x} {zero} p q = p
supportMaxUpper {suc x} {suc y} (s≤s p) (s≤s q) =
  s≤s (supportMaxUpper p q)

supportOfRows : List Nat → Nat
supportOfRows [] = 0
supportOfRows (x ∷ xs) = supportMax x (supportOfRows xs)

data SupportRowsBound (bound : Nat) : List Nat → Set where
  noSupportRows : SupportRowsBound bound []
  boundedSupportRow : ∀ {x xs} → x ≤ bound → SupportRowsBound bound xs →
    SupportRowsBound bound (x ∷ xs)

finiteSupportBound : ∀ {bound xs} → SupportRowsBound bound xs →
  supportOfRows xs ≤ bound
finiteSupportBound noSupportRows = z≤n
finiteSupportBound (boundedSupportRow p ps) =
  supportMaxUpper p (finiteSupportBound ps)

supportStepUpper : (n : Nat) → n ≤ suc n
supportStepUpper zero = z≤n
supportStepUpper (suc n) = s≤s (supportStepUpper n)

supportDifferenceLe : (a b : Nat) → a ∸ b ≤ a
supportDifferenceLe a zero = ≤-refl
supportDifferenceLe zero (suc b) = z≤n
supportDifferenceLe (suc a) (suc b) =
  ≤-trans (supportDifferenceLe a b) (supportStepUpper a)

-- In contrast to the signed two-endpoint triangle budget, two
-- nonnegative remainders in [0,R] differ by at most R in either direction.
commonSupportRemainderBound : ∀ {a b R} →
  a ≤ R → b ≤ R → ((a ∸ b) ≤ R) × ((b ∸ a) ≤ R)
commonSupportRemainderBound {a} {b} pa pb =
  ≤-trans (supportDifferenceLe a b) pa ,
  ≤-trans (supportDifferenceLe b a) pb

-- The maximizer changes; retaining the original first address fails.
movingSupport : Nat × Nat → Nat
movingSupport (a , b) = supportMax a b

baseSupportFirst : movingSupport (2 , 1) ≡ 2
baseSupportFirst = refl

switchedSupportSecond : movingSupport (2 , 3) ≡ 3
switchedSupportSecond = refl

frozenAddressFails : movingSupport (2 , 3) ≡ proj₁ (2 , 3) → ⊥
frozenAddressFails ()

-- An interior addressed point is not recoverable from unchanged support.
interiorSupport : Nat → Nat
interiorSupport x = supportMax 3 (supportMax 0 x)

interiorSupportCollision :
  C.ConsumerNonDescentWitness interiorSupport (λ x → x)
interiorSupportCollision = C.consumerNonDescentWitness 1 2 refl (λ ())

addressedSupportSufficient :
  C.ConsumerSufficient (λ x → interiorSupport x , x) (λ x → x)
addressedSupportSufficient x y eq = cong proj₂ eq


-- RGB perspective: positive-depth denominator clearing reduces the
-- per-camera pixel residual to a depth-scaled numerator budget.
-- Prior art: Richard Hartley and Peter Sturm, Triangulation (1997),
-- DOI 10.1006/cviu.1997.0547. Finite Nat algebra only; the real SVD,
-- calibration and pixel-error premises are not kernel-proved here.
clearedPixelExpansion : (z pixel err : Nat) →
  z * (pixel + err) ≡ z * pixel + z * err
clearedPixelExpansion = *-distribˡ-+

depthScaledPixelBudget :
  ∀ {err eps z Z : Nat} → err ≤ eps → z ≤ Z →
  z * err ≤ Z * eps
depthScaledPixelBudget e d = *-mono-≤ d e

-- Squared norm budgets are monotone before stacking camera blocks.
squaredPixelBudget : ∀ {a A b B : Nat} →
  a ≤ A → b ≤ B → a * a + b * b ≤ A * A + B * B
squaredPixelBudget p q = +-mono-≤ (*-mono-≤ p p) (*-mono-≤ q q)

data UnitCameraBudget (unit : Nat) : List Nat → Set where
  noCameraBudget : UnitCameraBudget unit []
  addCameraBudget : ∀ {e es} → e ≤ unit → UnitCameraBudget unit es →
    UnitCameraBudget unit (e ∷ es)

cameraCount : List Nat → Nat
cameraCount [] = 0
cameraCount (_ ∷ es) = suc (cameraCount es)

stackedCameraBudget : ∀ {unit es} → UnitCameraBudget unit es →
  pathTotal es ≤ cameraCount es * unit
stackedCameraBudget noCameraBudget = z≤n
stackedCameraBudget (addCameraBudget p ps) =
  +-mono-≤ p (stackedCameraBudget ps)

-- A single calibrated ray may still contain different depths. Retaining
-- a ray label does not imply a depth consumer has descended.
data RayDepth : Set where
  nearRay farRay : RayDepth

rayLabel : RayDepth → Nat
rayLabel _ = 1

rayDepth : RayDepth → Nat
rayDepth nearRay = 2
rayDepth farRay = 3

singleRayDepthCollision : C.ConsumerNonDescentWitness rayLabel rayDepth
singleRayDepthCollision = C.consumerNonDescentWitness nearRay farRay refl (λ ())

-- Rectified stereo: the positive-baseline numerator changes under
-- depth scaling, so equal first-ray homogeneous coordinates do not
-- preserve the second ray. Concrete exact control with unit baseline.
secondRayNumerator : RayDepth → Nat
secondRayNumerator p = rayDepth p ∸ 1

secondRayClearedDifference :
  secondRayNumerator nearRay * rayDepth farRay ≡
  secondRayNumerator farRay * rayDepth nearRay → ⊥
secondRayClearedDifference ()


-- Signed material-stencil residual. The positive/negative parts retain
-- all absolute coefficient masses; a cancelled signed sum is not evidence
-- that the individual contributions were absent.
stencilResidualBudget :
  ∀ {D rows} → WeightedEnvelope D rows →
  weightedTotal rows ≤ weightTotal rows * D
stencilResidualBudget = weightedEnvelopeSound

-- A numerator residual comprises the sensor budget and the projected
-- material transport budget. The latter is charged on the actual retained
-- coefficient mass. The real norm bound is a separate analytic premise.
transportedPixelBudget :
  ∀ {actual sensor transport eps Z mass D gain : Nat} →
  actual ≤ sensor + transport →
  sensor ≤ eps * Z →
  transport ≤ gain * (mass * D) →
  actual ≤ eps * Z + gain * (mass * D)
transportedPixelBudget tri s t = ≤-trans tri (+-mono-≤ s t)

-- Positive normalized image coordinate cone: if a hit at depth z
-- lies in the box and its ray ratio lies in [u,v], it necessarily passes
-- the cross-multiplied box test. This is the nonnegative Nat specialization
-- of RTX's signed positive-depth cone. The signed real/machine lowering
-- remains separate.
positiveConeNecessary :
  ∀ {lo hi u v z zl zh x : Nat} →
  zl ≤ z → z ≤ zh → lo ≤ x → x ≤ hi →
  u * z ≤ x → x ≤ v * z →
  (u * zl ≤ hi) × (lo ≤ v * zh)
positiveConeNecessary {u = u} {v = v} dzl dzh l h a b =
  ≤-trans (*-mono-≤ ≤-refl dzl) (≤-trans a h) ,
  ≤-trans l (≤-trans b (*-mono-≤ ≤-refl dzh))

-- Reuse the MERGED RTX refinement interface. The current specialist
-- RTXFiniteVisibilityFrontierExact.Filter (PR 1588, a805e8ae) uses a
-- nearest-hit reduction. For body inversion retain the entire hit list,
-- not a winner with arbitrary material identity tie-breaking. Importing
-- the unmerged specialist module would introduce a branch dependency.
-- A candidate may be omitted only with a proof of miss.
module MaterialVisibilityFilter {Face : Set} (keep : Face → Bool)
  (hit : Face → Maybe Nat)
  (omittedMiss : ∀ a → keep a ≡ false → hit a ≡ nothing) where

  retainedFaces : List Face → List Face
  retainedFaces [] = []
  retainedFaces (a ∷ as) with keep a
  ... | true = a ∷ retainedFaces as
  ... | false = retainedFaces as

  prependHit : Maybe Nat → List Nat → List Nat
  prependHit nothing rest = rest
  prependHit (just rank) rest = rank ∷ rest

  allHits : List Face → List Nat
  allHits [] = []
  allHits (a ∷ as) = prependHit (hit a) (allHits as)

  retainedHitsExact : ∀ as → allHits (retainedFaces as) ≡ allHits as
  retainedHitsExact [] = refl
  retainedHitsExact (a ∷ as) with keep a in eq
  ... | true = cong (prependHit (hit a)) (retainedHitsExact as)
  ... | false rewrite omittedMiss a eq = retainedHitsExact as

  materialVisibilityRefinement : RTX.LightTransportRefinementInterface
  materialVisibilityRefinement =
    RTX.lightTransportRefinementInterface
      (List Face) (List Nat) retainedFaces allHits retainedHitsExact

  repeatedMaterialVisibilityExact : ∀ n as →
    allHits (RTX.refineN materialVisibilityRefinement n as) ≡ allHits as
  repeatedMaterialVisibilityExact =
    RTX.iteratedRefinementPreservesObservation materialVisibilityRefinement


-- Photometric capture: current detector adequacy is not relighting
-- adequacy. Exact finite witnesses, not a continuous skin BRDF theorem.
-- Prior art: Robert J. Woodham, Photometric Method for Determining
-- Surface Orientation from Multiple Images (1980),
-- DOI 10.1117/12.7972479; Paul Debevec, Tim Hawkins, Chris Tchou,
-- Haarm-Pieter Duiker, Westley Sarokin, Mark Sagar, Acquiring the
-- Reflectance Field of a Human Face (2000), DOI 10.1145/344779.344855.
-- RTX donor: PR #6 caea98a1 SpectralObserver / pull_detector / PullIndex;
-- PR #1588 a805e8ae RTXTransportRepresentationExact relightDefect.
-- Do not import the unmerged specialist.

mixedDetector : Nat × Nat → Nat
mixedDetector (x , y) = x + y

canonicalSpectralTarget : Nat × Nat → Nat
canonicalSpectralTarget = proj₁

mixedDetectorCollision :
  C.ConsumerNonDescentWitness mixedDetector canonicalSpectralTarget
mixedDetectorCollision =
  C.consumerNonDescentWitness (1 , 0) (0 , 1) refl (λ ())

additionalSpectralRowSufficient :
  C.ConsumerSufficient
    (λ s → mixedDetector s , canonicalSpectralTarget s)
    canonicalSpectralTarget
additionalSpectralRowSufficient x y eq = cong proj₂ eq

-- A product is a detector reading; neither factor is recoverable
-- solely from the reading without a calibrated lighting premise.
litReading : Nat × Nat → Nat
litReading (reflectance , illumination) = reflectance * illumination

lightingScaleCollision : C.ConsumerNonDescentWitness litReading proj₁
lightingScaleCollision =
  C.consumerNonDescentWitness (1 , 2) (2 , 1) refl (λ ())

-- A target upper bound can be paid by the pulled observation budget
-- and a retained residual. Nat abstraction of LP box support; signed
-- dual/stationarity and real numerical lowering remain separate.
photometricTargetBudget :
  ∀ {target pulled residual observed cap : Nat} →
  target ≤ pulled + residual → pulled ≤ observed → residual ≤ cap →
  target ≤ observed + cap
photometricTargetBudget p q r = ≤-trans p (+-mono-≤ q r)

-- With a unit-box source, an omitted residual coefficient's absolute
-- contribution is no larger than its mass. Reuse the existing sum owner.
photometricResidualMass :
  ∀ {rows : List (Nat × Nat)} → WeightedEnvelope 1 rows →
  weightedTotal rows ≤ weightTotal rows * 1
photometricResidualMass = weightedEnvelopeSound


-- Direct original-stencil perspective and normal fusion (finite chart).
-- Prior art: Fredrik Kahl and Richard Hartley, Multiple-View Geometry
-- Under the L-infinity Norm (2008), DOI 10.1109/TPAMI.2007.70824;
-- Jaesik Park, Sudipta N. Sinha, Yasuyuki Matsushita, Yu-Wing Tai,
-- In So Kweon, Multiview Photometric Stereo Using Planar Mesh
-- Parameterization (ICCV 2013, pp. 1161-1168).
-- Real second-order cone and oriented cross-product constraints are
-- separately derived in the SMII roadmap; no continuous solver theorem.

directTriple : Nat → Nat
directTriple zero = zero
directTriple (suc n) = suc (suc (suc (directTriple n)))

directSucInjective : ∀ {a b : Nat} → suc a ≡ suc b → a ≡ b
directSucInjective refl = refl

directTripleInjective : ∀ {a b} → directTriple a ≡ directTriple b → a ≡ b
directTripleInjective {zero} {zero} p = refl
directTripleInjective {zero} {suc b} ()
directTripleInjective {suc a} {zero} ()
directTripleInjective {suc a} {suc b} p =
  cong suc (directTripleInjective {a} {b}
    (directSucInjective (directSucInjective (directSucInjective p))))

directPrefixCancel : (p : Nat) → ∀ {a b} → p + a ≡ p + b → a ≡ b
directPrefixCancel zero eq = eq
directPrefixCancel (suc p) eq = directPrefixCancel p (directSucInjective eq)

-- A restricted graph chart with fixed unit xy edges and nonnegative
-- height offsets u,v: actual heights (a,a+u,a+v). Cleared centroid
-- is 3a+u+v; the two oriented slopes are independent of base height.
HeightChart : Set
HeightChart = Nat × (Nat × Nat)

clearedHeightCentroid : HeightChart → Nat
clearedHeightCentroid (a , (u , v)) = (u + v) + directTriple a

heightSlope : HeightChart → Nat × Nat
heightSlope = proj₂

heightObservation : HeightChart → Nat × (Nat × Nat)
heightObservation x = clearedHeightCentroid x , heightSlope x

heightCentroidCollision :
  C.ConsumerNonDescentWitness clearedHeightCentroid heightSlope
heightCentroidCollision =
  C.consumerNonDescentWitness (0 , (0 , 3)) (1 , (0 , 0)) refl (λ ())

-- Within this restricted graph chart the added slopes and metric
-- centroid recover every parameter. This does not hold for free xy.
heightObservationSeparates :
  C.ConsumerSufficient heightObservation (λ x → x)
heightObservationSeparates (a , (u , v)) (b , (w , z)) eq
  with cong proj₂ eq
... | refl = cong (λ t → t , (u , v))
  (directTripleInjective {a} {b} (directPrefixCancel (u + v) (cong proj₁ eq)))

-- Free tangent coordinates break the stronger claim: planar triangles
-- (a,0),(b,0),(0,6) with z fixed have cleared centroid (a+b,6)
-- and upward oriented normal whenever (b-a)*6 > 0.
directPositive : Nat → Bool
directPositive zero = false
directPositive (suc _) = true

tangentCentroidNormal : Nat × Nat → Nat × Bool
tangentCentroidNormal (a , b) = a + b , directPositive ((b ∸ a) * 6)

tangentFibreCollision :
  C.ConsumerNonDescentWitness tangentCentroidNormal proj₁
tangentFibreCollision =
  C.consumerNonDescentWitness (0 , 6) (1 , 5) refl (λ ())

tangentFibreNotClosed :
  C.ConsumerSufficient tangentCentroidNormal proj₁ → ⊥
tangentFibreNotClosed = C.nonDescentWitnessBlocksSufficiency tangentFibreCollision


-- Regional observer pull: absolute coefficients of chosen rows and
-- residual vertex-block norms are separately paid. This finite envelope
-- is valid even for a truncated adjoint solve, provided the actual
-- residual contribution is included; real dot/norm duality is analytic.
regionalPulledBudget :
  ∀ {target : Nat} {observed residual : List (Nat × Nat)} →
  WeightedEnvelope 2 observed → WeightedEnvelope 2 residual →
  target ≤ weightedTotal observed + weightedTotal residual →
  target ≤ weightTotal observed * 2 + weightTotal residual * 2
regionalPulledBudget o r p =
  ≤-trans p (+-mono-≤ (weightedEnvelopeSound o) (weightedEnvelopeSound r))

-- Dropping a local row's separator dependence does not identify its
-- interior coordinate. Adding the other endpoint recovers it on this
-- exact finite sum chart (no real inverse or solver claim).
regionalSum : Nat × Nat → Nat
regionalSum (a , s) = a + s

regionalSumCollision : C.ConsumerNonDescentWitness regionalSum proj₁
regionalSumCollision = C.consumerNonDescentWitness (1 , 2) (2 , 1) refl (λ ())

regionalSumWithSeparator : Nat × Nat → Nat × Nat
regionalSumWithSeparator x = regionalSum x , proj₂ x

regionalSumReopen : (x : Nat × Nat) →
  (proj₁ (regionalSumWithSeparator x) ∸ proj₂ (regionalSumWithSeparator x))
  ≡ proj₁ x
regionalSumReopen (a , s) = cancelNuisance a s


-- A finite roster's true material identity must be retained by every
-- necessary filter. A singleton only identifies the identity under
-- this completeness premise. Fullbright is not injective in general.
data MaterialCandidate (a : Nat) : List Nat → Set where
  candidateHere : ∀ {as} → MaterialCandidate a (a ∷ as)
  candidateThere : ∀ {b as} → MaterialCandidate a as →
    MaterialCandidate a (b ∷ as)

singletonMaterial : ∀ {a b} → MaterialCandidate a (b ∷ []) → a ≡ b
singletonMaterial candidateHere = refl
singletonMaterial (candidateThere ())

module CanonicalCandidateFilter (keep : Nat → Bool) where
  retain : List Nat → List Nat
  retain [] = []
  retain (a ∷ as) with keep a
  ... | true = a ∷ retain as
  ... | false = retain as

  retainActual : ∀ {a as} → MaterialCandidate a as →
    keep a ≡ true → MaterialCandidate a (retain as)
  retainActual {a} candidateHere p rewrite p = candidateHere
  retainActual (candidateThere {b} member) p with keep b
  ... | true = candidateThere (retainActual member p)
  ... | false = retainActual member p

  identifyUnique : ∀ {a b as} → MaterialCandidate a as →
    keep a ≡ true → retain as ≡ b ∷ [] → a ≡ b
  identifyUnique {a} member p eq =
    singletonMaterial (subst (MaterialCandidate a) eq (retainActual member p))

-- Equal canonical appearance need not identify two distinct addresses.
-- This is the finite analogue of a uniform-colour surface region.
uniformMaterialAppearance : Nat → Nat
uniformMaterialAppearance _ = 1

uniformAppearanceCollision :
  C.ConsumerNonDescentWitness uniformMaterialAppearance (λ a → a)
uniformAppearanceCollision =
  C.consumerNonDescentWitness 0 1 refl (λ ())
