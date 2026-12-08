module DASHI.Geometry.SeaMeInItWholeGarmentWeldExact where

open import DASHI.Core.Prelude
import DASHI.Reasoning.TypedHyperfabricCore as H
import DASHI.Core.CoarseFineRelativeFibreExact as F
import DASHI.Core.ConsumerDescentMinimalObserverExact as C
import DASHI.Computation.JacquardOperationalSemanticsExact as J
import DASHI.Physics.Textile.JacquardPhysicalFibreBridgeExact as JP
import DASHI.Interop.SeaMeInItBT369SphereUnwrap as Sphere
import DASHI.Applied.Seaminit.SewableCutAtlas as Cut
import DASHI.Geometry.AdaptiveWearableCompilerExact as W
import Data.Fin as Fin

-- A local contact section of the global fabric: body and cloth addresses
-- have DIFFERENT types. A contact edge is an incidence, not identification.
-- A family of these sections may have repeated body or cloth addresses.
data Role : Set where
  capture demand garment chart textile : Role

data Interface : Set where
  bodyAddress clothAddress : Interface

data Inc : Role → Interface → Set where
  captureBody : Inc capture bodyAddress
  demandBody : Inc demand bodyAddress
  garmentBody : Inc garment bodyAddress
  garmentCloth : Inc garment clothAddress
  chartCloth : Inc chart clothAddress
  textileCloth : Inc textile clothAddress

Site : Set → Set → Role → Set
Site B G capture = B
Site B G demand = B
Site B G garment = B × G
Site B G chart = G
Site B G textile = G

InterfaceSite : Set → Set → Interface → Set
InterfaceSite B G bodyAddress = B
InterfaceSite B G clothAddress = G

restrictSite : ∀ {B G r e} → Inc r e → Site B G r → InterfaceSite B G e
restrictSite captureBody b = b
restrictSite demandBody b = b
restrictSite garmentBody p = proj₁ p
restrictSite garmentCloth p = proj₂ p
restrictSite chartCloth g = g
restrictSite textileCloth g = g

contactFabric : (B G : Set) →
  (Local : (r : Role) → Site B G r → Set) → H.TypedHyperfabric Role Interface
contactFabric B G Local = record
  { vertexStalk = λ r → Σ (Site B G r) (Local r)
  ; edgeStalk = InterfaceSite B G
  ; incidence = Inc
  ; restrict = λ i v → restrictSite {B} {G} i (proj₁ v)
  ; edgeProvenance = λ _ → "typed contact and material interfaces" ∷ []
  ; edgeSalience = λ _ → 1
  ; fabricLabel = "personal carrier / ROM / garment / chart / textile"
  }

bodyDemandAgree : ∀ {B G Local}
  (s : H.GlobalSection (contactFabric B G Local)) →
  proj₁ (H.vertexValue s capture) ≡ proj₁ (H.vertexValue s demand)
bodyDemandAgree s =
  trans (H.compatible s captureBody) (sym (H.compatible s demandBody))

chartTextileAgree : ∀ {B G Local}
  (s : H.GlobalSection (contactFabric B G Local)) →
  proj₁ (H.vertexValue s chart) ≡ proj₁ (H.vertexValue s textile)
chartTextileAgree s =
  trans (H.compatible s chartCloth) (sym (H.compatible s textileCloth))

atContact : ∀ {B G Local}
  (s : H.GlobalSection (contactFabric B G Local)) →
  Local garment (H.edgeValue s bodyAddress , H.edgeValue s clothAddress)
atContact {Local = Local} s =
  subst (Local garment)
    (cong₂ _,_ (H.compatible s garmentBody) (H.compatible s garmentCloth))
    (proj₂ (H.vertexValue s garment))

-- The graph of face-corner identifications is generated only across uncut
-- incidences of the SAME source vertex. Every path reopens that source.
-- Runtime union/find must implement the equivalence closure, not weld
-- arbitrary equal positions. Orientations and incidence are independent.
data CornerPath {Corner Vertex : Set}
  (source : Corner → Vertex) (Uncut : Corner → Corner → Set) :
  Corner → Corner → Set where
  stay : ∀ {a} → CornerPath source Uncut a a
  advance : ∀ {a b c} → Uncut a b → source a ≡ source b →
    CornerPath source Uncut b c → CornerPath source Uncut a c

cornerPathPreservesSource : ∀ {Corner Vertex : Set}
  {source : Corner → Vertex} {Uncut : Corner → Corner → Set}
  {a b} → CornerPath source Uncut a b → source a ≡ source b
cornerPathPreservesSource stay = refl
cornerPathPreservesSource (advance _ eq rest) =
  trans eq (cornerPathPreservesSource rest)

-- A chart may duplicate an edge inside ONE connected component. Forgetting
-- oriented half-edge identity loses the sewing consumer.
data CutSide : Set where
  sideA sideB : CutSide

sourceEdge : CutSide → Nat
sourceEdge _ = 0

sideCollision : C.ConsumerNonDescentWitness sourceEdge (λ x → x)
sideCollision = C.consumerNonDescentWitness sideA sideB refl (λ ())

edgeIdNotSewingSide : C.ConsumerSufficient sourceEdge (λ x → x) → ⊥
edgeIdNotSewingSide = C.nonDescentWitnessBlocksSufficiency sideCollision

-- Exact 369 coarse/fine specialization: one parent has nine local children.
-- This is discrete address reopening, not a claim that the spherical metric
-- or a continuous field is determined by its cell index.
CellAddress : Set
CellAddress = Nat × Fin.Fin 9

cellReopening : F.CoarseFineReopening CellAddress
cellReopening = F.coarseFineReopening Nat (Fin.Fin 9)
  proj₁ proj₂ (λ p c → p , c) (λ { (p , c) → refl })

fineCellDetermined : (a b : CellAddress) →
  proj₁ a ≡ proj₁ b → proj₂ a ≡ proj₂ b → a ≡ b
fineCellDetermined a b = F.coarseAndRelativeFineDetermineState cellReopening {left = a} {right = b}

-- Integer rectangle witness, equal area but different directional length.
-- Therefore equal-area serialization cannot discharge material distortion.
area : Nat × Nat → Nat
area (u , v) = u * v

warpLength : Nat × Nat → Nat
warpLength = proj₁

equalAreaCollision : C.ConsumerNonDescentWitness area warpLength
equalAreaCollision = C.consumerNonDescentWitness (2 , 2) (4 , 1) refl (λ ())

areaNotWarpLength : C.ConsumerSufficient area warpLength → ⊥
areaNotWarpLength = C.nonDescentWitnessBlocksSufficiency equalAreaCollision

-- Same pick count and warp-over count, different crossing order.
-- Reuse actual Jacquard execution and its compiled word, not an analogy.
pick : Bool → J.JacquardInstruction 1
pick b = J.liftMask (λ _ → b)

blockWeave alternatingWeave : J.JacquardProgram 1
blockWeave = pick true ∷ pick true ∷ pick false ∷ pick false ∷ []
alternatingWeave = pick true ∷ pick false ∷ pick true ∷ pick false ∷ []

word : J.JacquardProgram 1 → List J.Crossing
word p = J.crossingWordAt Fin.zero (J.executeProgram p)

countOver : List J.Crossing → Nat
countOver [] = 0
countOver (J.warpOver ∷ xs) = suc (countOver xs)
countOver (J.weftOver ∷ xs) = countOver xs

change : J.Crossing → J.Crossing → Nat
change J.warpOver J.warpOver = 0
change J.weftOver J.weftOver = 0
change J.warpOver J.weftOver = 1
change J.weftOver J.warpOver = 1

changesFrom : J.Crossing → List J.Crossing → Nat
changesFrom _ [] = 0
changesFrom a (b ∷ xs) = change a b + changesFrom b xs

changes : List J.Crossing → Nat
changes [] = 0
changes (a ∷ xs) = changesFrom a xs

sameOverCount : countOver (word blockWeave) ≡ countOver (word alternatingWeave)
sameOverCount = refl

differentTransitionCount : changes (word blockWeave) ≡
  changes (word alternatingWeave) → ⊥
differentTransitionCount ()

compiledChangesAgree : (p : J.JacquardProgram 1) →
  changes (J.crossingWordAt Fin.zero (J.executeSchedule (J.compile p))) ≡
  changes (word p)
compiledChangesAgree p = cong changes (J.compiledCrossingWordAgrees Fin.zero p)

-- Physical calibration remains indexed by the same actual program;
-- compiled topology cannot be substituted by a different lift schedule.
compiledPhysicalTopology :
  ∀ {Scalar n} {p : J.JacquardProgram n}
  (a : JP.PhysicalJacquardRealisation Scalar n p) →
  J.executeSchedule (J.compile p) ≡ JP.wovenRows a
compiledPhysicalTopology {p = p} a =
  trans (JP.compiledPhysicalRowsAgree p) (sym (JP.wovenRowsAreProgramExecution a))

-- Whole-domain optimization over a finite declared family of INHABITED
-- feasible designs. Costs do not buy off safety or manufacturability.
-- The finite family must still be generated and evaluated by geometry.
data Member {A : Set} (a : A) : List A → Set where
  here : ∀ {xs} → Member a (a ∷ xs)
  there : ∀ {x xs} → Member a xs → Member a (x ∷ xs)

record Minimum {A : Set} (cost : A → Nat) (xs : List A) : Set where
  constructor minimum
  field
    selected : A
    selectedInFamily : Member selected xs
    minimal : (a : A) → Member a xs → cost selected ≤ cost a

chooseMinimum : ∀ {A : Set} (cost : A → Nat) (a : A) (xs : List A) →
  Minimum cost (a ∷ xs)
chooseMinimum cost a [] = minimum a here (λ { .a here → ≤-refl ; _ (there ()) })
chooseMinimum cost a (b ∷ bs) with chooseMinimum cost b bs
... | minimum c member lower with ≤-total (cost a) (cost c)
...   | inj₁ a≤c =
  minimum a here (λ { .a here → ≤-refl ; x (there m) → ≤-trans a≤c (lower x m) })
...   | inj₂ c≤a =
  minimum c (there member) (λ { .a here → c≤a ; x (there m) → lower x m })

Feasible : ∀ {Design : Set} → (Design → Set) → Set
Feasible {Design} P = Σ Design P

chooseFeasible : ∀ {Design : Set} {P : Design → Set}
  (cost : Design → Nat) (a : Feasible P) (xs : List (Feasible P)) →
  Minimum (λ x → cost (proj₁ x)) (a ∷ xs)
chooseFeasible cost a xs = chooseMinimum (λ x → cost (proj₁ x)) a xs

-- A prohibited footprint site is a constructive obstruction independently
-- of any objective. This is quantified over seam footprint and histories.
SafeFootprint : ∀ {Design History Site : Set} →
  (Design → History → Site → Set) →
  (History → Site → Set) → Design → Set
SafeFootprint {History = History} {Site = Site} footprint prohibited d =
  (h : History) (p : Site) → footprint d h p → prohibited h p → ⊥

riskBlocks : ∀ {Design History Site : Set}
  {footprint : Design → History → Site → Set}
  {prohibited : History → Site → Set} {d h p} →
  footprint d h p → prohibited h p → SafeFootprint footprint prohibited d → ⊥
riskBlocks {h = h} {p = p} inside risk safe = safe h p inside risk

-- This source supplies finite exact welds, not the continuous fabric PDE,
-- a complete search family, empirical calibration or global isometry.

-- Bind the original sphere benchmark's actual unwrap map to the existing
-- exact residual reopening owner. The recovery law must be paid by the
-- particular producer; a rectangle image cannot imply it.
sphereReopening : ∀ {candidate : Sphere.SphereUnwrapCandidate}
  {Residual : Set}
  (fine : Sphere.Atlas candidate → Residual)
  (recover : Sphere.Rect candidate → Residual → Sphere.Atlas candidate)
  (law : (p : Sphere.Atlas candidate) →
     recover (Sphere.unwrap candidate p) (fine p) ≡ p) →
  F.CoarseFineReopening (Sphere.Atlas candidate)
sphereReopening {candidate} {Residual} fine recover law =
  F.coarseFineReopening (Sphere.Rect candidate) Residual
    (Sphere.unwrap candidate) fine recover law

sphereConsumerReadback : ∀ {candidate : Sphere.SphereUnwrapCandidate}
  {Residual Outcome : Set}
  (fine : Sphere.Atlas candidate → Residual)
  (recover : Sphere.Rect candidate → Residual → Sphere.Atlas candidate)
  (law : (p : Sphere.Atlas candidate) →
     recover (Sphere.unwrap candidate p) (fine p) ≡ p)
  (q : Sphere.Atlas candidate → Outcome) →
  C.ConsumerSufficient
    (F.coarseFineObserver (sphereReopening {candidate = candidate} fine recover law)) q
sphereConsumerReadback {candidate} fine recover law q a b eq =
  cong q (F.coarseFineObserverSeparating
    (sphereReopening {candidate = candidate} fine recover law) a b eq)

-- The pre-existing SewableCutAtlas now requires the actual inequality.
-- A lower objective cannot authorize a cut outside its declared budget.
seamBudgetReadback : ∀ {mesh : Cut.SurfaceMesh}
  {atlas : Cut.CutAtlas mesh} {budget : Cut.ComplexityBudget} →
  Cut.AntiStarburst atlas budget →
  Cut.CutAtlas.seamCount atlas ≤ Cut.ComplexityBudget.maxSeams budget
seamBudgetReadback proof = Cut.BoundedBy.witness (Cut.AntiStarburst.seamBudget proof)

-- The existing ROM reduction is evaluated pointwise on the same body
-- address used by contact. Transport through a chart is ordinary pullback.
romTotalPullback : ∀ {Pose Body Cloth : Set}
  (f : Pose → Body → Nat) (map : Cloth → Body)
  (poses : List Pose) (x : Cloth) →
  W.romSumOver (λ p c → f p (map c)) poses x ≡
  W.romSumOver f poses (map x)
romTotalPullback f map [] x = refl
romTotalPullback f map (p ∷ ps) x =
  cong (λ n → f p (map x) + n) (romTotalPullback f map ps x)

-- Decomposable coarse/fine plan algebra: a node either stays coarse or
-- chooses the independent product of its nine child decisions. The product
-- is represented by repeated binary conjunction; coupled seam/cloth choices
-- require their actual shared interface state, not a false independence.
data Plan : Set where
  atomic : Nat → Plan
  alternative together : Plan → Plan → Plan

data Realise : Plan → Set where
  atom : ∀ {n} → Realise (atomic n)
  useLeft : ∀ {a b} → Realise a → Realise (alternative a b)
  useRight : ∀ {a b} → Realise b → Realise (alternative a b)
  combine : ∀ {a b} → Realise a → Realise b → Realise (together a b)

planCost : ∀ {p} → Realise p → Nat
planCost (atom {n}) = n
planCost (useLeft a) = planCost a
planCost (useRight b) = planCost b
planCost (combine a b) = planCost a + planCost b

record BestPlan (p : Plan) : Set where
  constructor bestPlan
  field
    choice : Realise p
    noLarger : (other : Realise p) → planCost choice ≤ planCost other

solvePlan : (p : Plan) → BestPlan p
solvePlan (atomic n) = bestPlan atom (λ { atom → ≤-refl })
solvePlan (alternative a b) with solvePlan a | solvePlan b
... | bestPlan x lx | bestPlan y ly with ≤-total (planCost x) (planCost y)
...   | inj₁ x≤y =
  bestPlan (useLeft x) (λ { (useLeft q) → lx q ; (useRight q) → ≤-trans x≤y (ly q) })
...   | inj₂ y≤x =
  bestPlan (useRight y) (λ { (useLeft q) → ≤-trans y≤x (lx q) ; (useRight q) → ly q })
solvePlan (together a b) with solvePlan a | solvePlan b
... | bestPlan x lx | bestPlan y ly =
  bestPlan (combine x y) (λ { (combine u v) → +-mono-≤ (lx u) (ly v) })

-- Exact bound transport: a coarse lower bound may prune only if it bounds
-- every actual descendant. A retained physical approximation residual must
-- be accounted for BEFORE comparison against the hard cap.
pruningSound : ∀ {incumbent bound descendant : Nat} →
  incumbent ≤ bound → bound ≤ descendant → incumbent ≤ descendant
pruningSound = ≤-trans

residualSafe : ∀ {actual estimate residual cap : Nat} →
  actual ≤ estimate + residual → estimate + residual ≤ cap → actual ≤ cap
residualSafe = ≤-trans


-- Actual outer selection score, not the distinct finite initializer
-- potential. Stored mechanical and process summands are nonnegative.
-- Nat costs are exact nonnegative numerators under a common scale.
outerScore : Nat → Nat → Nat → Nat
outerScore seam stored process = seam + (stored + process)

outerSeamFloor : (seam stored process : Nat) →
  seam ≤ outerScore seam stored process
outerSeamFloor seam stored process =
  subst (λ n → n ≤ seam + (stored + process)) (+-identityʳ seam)
    (+-mono-≤ ≤-refl z≤n)

-- Strict domination preserves equal-score tie selection, whereas the
-- older non-strict pruning lemma only establishes objective optimality.
outerStrictPrune : (incumbent seam stored process : Nat) →
  incumbent < seam → incumbent < outerScore seam stored process
outerStrictPrune incumbent seam stored process p =
  ≤-trans p (outerSeamFloor seam stored process)

zeroRemainderTies : (seam : Nat) → outerScore seam 0 0 ≡ seam
zeroRemainderTies = +-identityʳ
