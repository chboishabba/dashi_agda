module DASHI.Reasoning.IndexedHistoryOverlapExact where

------------------------------------------------------------------------
-- Johl Brown / DASHI, ChatGPT-assisted, 2026-12-14.
-- Original TransportPath, ResolutionTower, TypedHyperfabric and boundary
-- phase history remain owners. This is their finite chronological weld.
-- Duta, Cassara, Silvestri, Lio, Sheaf Hypergraph Networks,
-- DOI 10.48550/arXiv.2309.17116: existing typed stalk calibration.
-- Mac Lane and Goresky/MacPherson attribution retained in Tower.
-- No physical time, external chronology or infinite existence inferred.
------------------------------------------------------------------------

open import DASHI.Core.Prelude using
  (Nat; zero; suc; ⊤; tt; ⊥; Σ; _×_; _,_; proj₁; proj₂;
   []; _∷_; _≡_; refl; sym; trans; cong)
import DASHI.Reasoning.CoherentUniversalInhabitationExact as U
import DASHI.Reasoning.TypedHyperfabricCore as H
import DASHI.Foundations.StratifiedResolutionTowerExact as Tower
import DASHI.Core.ConsumerGuidedReopenableRefinementExact as Guide
import DASHI.Mathematics.CrossPollination.PolySignBoundaryPhaseHistoryExact as Phase
import DASHI.Foundations.Base369TriTruthField as F
import Base369 as Base
import DASHI.Foundations.StageAtlasZeroToEleven as Atlas
import DASHI.Foundations.StageValuationBundleAtlas as Guard

-- Two genuinely independent local payloads, with the ACTUAL overlap
-- as the original hyperfabric edge stalk. No constant seam observer.
module Overlap (Left Right Shared : Set)
    (leftRead : Left → Shared) (rightRead : Right → Shared) where

  data Vertex : Set where left right : Vertex

  stalk : Vertex → Set
  stalk left = Left
  stalk right = Right

  restrict : ∀ {v : Vertex} → ⊤ → stalk v → Shared
  restrict {left} tt x = leftRead x
  restrict {right} tt x = rightRead x

  fabric : H.TypedHyperfabric Vertex ⊤
  fabric = record
    { vertexStalk = stalk
    ; edgeStalk = λ _ → Shared
    ; incidence = λ _ _ → ⊤
    ; restrict = restrict
    ; edgeProvenance = λ _ → "actual shared temporal coordinates" ∷ []
    ; edgeSalience = λ _ → 1
    ; fabricLabel = "independent history windows with exact overlap" }

  Matched : Set
  Matched = Σ Left (λ l → Σ Right (λ r → leftRead l ≡ rightRead r))

  fromSection : H.GlobalSection fabric → Matched
  fromSection s = H.vertexValue s left , (H.vertexValue s right ,
    trans (H.compatible s {vertex = left} {edge = tt} tt)
      (sym (H.compatible s {vertex = right} {edge = tt} tt)))

  toSection : Matched → H.GlobalSection fabric
  toSection (l , (r , eq)) = record
    { vertexValue = λ { left → l ; right → r }
    ; edgeValue = λ _ → leftRead l
    ; compatible = λ { {vertex = left} {edge = tt} tt → refl
                     ; {vertex = right} {edge = tt} tt → sym eq }
    ; sectionReceipt = "actual shared overlap equality" }

  leftReadback : (m : Matched) →
    H.vertexValue (toSection m) left ≡ proj₁ m
  leftReadback (l , (r , eq)) = refl

  rightReadback : (m : Matched) →
    H.vertexValue (toSection m) right ≡ proj₁ (proj₂ m)
  rightReadback (l , (r , eq)) = refl

-- Time index is part of the context, not inferred from a phase label.
-- Allowed is the original application's admission obligation. A path
-- with forgotten admission proofs is NOT enough to reconstruct them.
module Clocked (State Control : Nat → Set)
    (advance : (t : Nat) → State t → Control t → State (suc t))
    (Allowed : (t : Nat) → State t → Control t → Set)
    (seed : State zero) where

  data Arrow : Nat → Nat → Set where
    tick : ∀ {t} → Control t → Arrow t (suc t)

  diagram : U.ContextDiagram Nat Arrow State
  diagram = record { transport = λ { {c = t} (tick u) x → advance t x u } }

  -- Dependent snoc specialization of the original certified trace
  -- pattern: time, reached state and admission remain in the type.
  data History : (t : Nat) → State t → Set where
    initial : History zero seed
    next : ∀ {t x} → History t x → (u : Control t) →
      Allowed t x u → History (suc t) (advance t x u)

  path : ∀ {t x} → History t x → U.TransportPath Arrow zero t
  path initial = U.stay
  path (next h u ok) = U.extendPath (path h) (tick u)

  endpoint : ∀ {t x} (h : History t x) → U.pathMap diagram (path h) seed ≡ x
  endpoint initial = refl
  endpoint (next {t} h u ok) =
    trans (U.extendPathLaw diagram (path h) (tick u) seed)
      (cong (λ x → advance t x u) (endpoint h))

  Prefix : Nat → Set
  Prefix t = Σ (State t) (History t)

  drop : ∀ {t} → Prefix (suc t) → Prefix t
  drop (_ , next {x = x} h u ok) = x , h

  lastControl : ∀ {t} → Prefix (suc t) → Control t
  lastControl (_ , next h u ok) = u

  lastStep : ∀ {t} (h : Prefix (suc t)) →
    advance t (proj₁ (drop h)) (lastControl h) ≡ proj₁ h
  lastStep (_ , next h u ok) = refl

  tower : Tower.ResolutionTower
  tower = record { Carrier = Prefix ; project = drop }

  -- Existence of a compatible tower is a hypothesis, not automatic
  -- from a family of inhabited finite levels.
  fromCompatible : (h : Tower.InverseLimitPoint tower) (t : Nat) →
    Σ (U.TransportPath Arrow zero t)
      (λ p → U.pathMap diagram p seed ≡ proj₁ (Tower.atResolution h t))
  fromCompatible h t = path (proj₂ (Tower.atResolution h t)) ,
    endpoint (proj₂ (Tower.atResolution h t))

  module Adjacent (t : Nat) where
    module O = Overlap (Prefix t) (Prefix (suc t)) (Prefix t)
      (λ h → h) drop

    compatible : (h : Prefix (suc t)) → H.GlobalSection O.fabric
    compatible h = O.toSection (drop h , (h , refl))

    actualOverlap : (s : H.GlobalSection O.fabric) →
      H.vertexValue s O.left ≡ drop (H.vertexValue s O.right)
    actualOverlap s = proj₂ (proj₂ (O.fromSection s))

------------------------------------------------------------------------
-- Actual C3 history fixture, using the existing phase increment owner.
-- Two histories reach the same phase but disagree at the shared earlier
-- time. Endpoint matching cannot authorize replacing that overlap.
------------------------------------------------------------------------
module PhaseFixture where

  T : Set
  T = Base.TriTruth

  step : Nat → T → T → T
  step _ = F.triAdd

  module C = Clocked (λ _ → T) (λ _ → T) step
    (λ _ _ _ → ⊤) F.triZero

  h0 : C.History zero F.triZero
  h0 = C.initial

  earlyOne : C.History 1 Base.tri-mid
  earlyOne = C.next h0 Base.tri-mid tt

  earlyTwo : C.History 1 Base.tri-high
  earlyTwo = C.next h0 Base.tri-high tt

  hA hB : C.History 2 F.triZero
  hA = C.next earlyOne Base.tri-high tt
  hB = C.next earlyTwo Base.tri-mid tt

  a b : C.Prefix 2
  a = F.triZero , hA
  b = F.triZero , hB

  terminal : C.Prefix 2 → T
  terminal = proj₁

  sameTerminal : terminal a ≡ terminal b
  sameTerminal = refl

  previous : C.Prefix 2 → T
  previous h = proj₁ (C.drop h)

  differentOverlap : previous a ≡ previous b → ⊥
  differentOverlap ()

  -- The old observation remains a projection of the refined one.
  -- This is an actual original TOE strict-refinement certificate.
  guide : Guide.ConsumerGuidedRefinement terminal
    (λ h → terminal h , previous h) previous
  guide = Guide.consumerGuidedRefinement
    (Guide.strictProjectionRefinement proj₁ (λ _ → refl)
      a b sameTerminal (λ eq → differentOverlap (cong proj₂ eq)))
    differentOverlap

  module S = C.Adjacent 1

  noMixedSection : (s : H.GlobalSection S.O.fabric) →
    H.vertexValue s S.O.left ≡ C.drop a →
    H.vertexValue s S.O.right ≡ b → ⊥
  noMixedSection s l r =
    differentOverlap (cong proj₁
      (trans (sym l) (trans (S.actualOverlap s) (cong C.drop r))))

  -- Boundary increment reopening is exactly the prior manuscript
  -- owner's difference law, not a new phase algebra.
  controlFromBoundary : ∀ {t} (h : C.Prefix (suc t)) →
    Phase.difference (proj₁ (C.drop h)) (proj₁ h) ≡ C.lastControl h
  controlFromBoundary h =
    trans (cong (Phase.difference (proj₁ (C.drop h))) (sym (C.lastStep h)))
      (Phase.differenceAfterStep (proj₁ (C.drop h)) (C.lastControl h))


------------------------------------------------------------------------
-- Original guarded stage topology, instantiated in the same Clocked
-- history owner. Edge constructors witness topology only; valuation,
-- memory, learned transport and authority remain independent guards.
-- No stage/person classification or therapeutic inference.
------------------------------------------------------------------------

module GuardedAtlasHistory where
  S : Set
  S = Atlas.StageAtlasZeroToEleven

  module C = Clocked (λ _ → S) (λ _ → S) (λ _ _ target → target)
    (λ _ source target → Guard.GuardedStageEdge source target) Atlas.atlas-0

  h0 : C.History zero Atlas.atlas-0
  h0 = C.initial

  h1 : C.History 1 Atlas.atlas-1
  h1 = C.next h0 Atlas.atlas-1 Guard.instantiate
  h2 : C.History 2 Atlas.atlas-2
  h2 = C.next h1 Atlas.atlas-2 Guard.openRelation
  h3 : C.History 3 Atlas.atlas-3
  h3 = C.next h2 Atlas.atlas-3 Guard.articulateLocal
  h4 : C.History 4 Atlas.atlas-4
  h4 = C.next h3 Atlas.atlas-4 Guard.exposeCounterframe

  -- Both length-ten paths reach stage 6; one revisits the earlier
  -- relation, the other spends the extra four steps at stage 6.
  arrest5 : C.History 5 Atlas.atlas-1
  arrest5 = C.next h4 Atlas.atlas-1 Guard.arrestedTetralemma
  arrest6 : C.History 6 Atlas.atlas-2
  arrest6 = C.next arrest5 Atlas.atlas-2 Guard.openRelation
  arrest7 : C.History 7 Atlas.atlas-3
  arrest7 = C.next arrest6 Atlas.atlas-3 Guard.articulateLocal
  arrest8 : C.History 8 Atlas.atlas-4
  arrest8 = C.next arrest7 Atlas.atlas-4 Guard.exposeCounterframe
  arrest9 : C.History 9 Atlas.atlas-5
  arrest9 = C.next arrest8 Atlas.atlas-5 Guard.preserveTetralemma
  arrest10 : C.History 10 Atlas.atlas-6
  arrest10 = C.next arrest9 Atlas.atlas-6 Guard.branchAfterDecision

  forward5 : C.History 5 Atlas.atlas-5
  forward5 = C.next h4 Atlas.atlas-5 Guard.preserveTetralemma
  forward6 : C.History 6 Atlas.atlas-6
  forward6 = C.next forward5 Atlas.atlas-6 Guard.branchAfterDecision
  loop7 : C.History 7 Atlas.atlas-6
  loop7 = C.next forward6 Atlas.atlas-6 Guard.reflexiveOscillation
  loop8 : C.History 8 Atlas.atlas-6
  loop8 = C.next loop7 Atlas.atlas-6 Guard.reflexiveOscillation
  loop9 : C.History 9 Atlas.atlas-6
  loop9 = C.next loop8 Atlas.atlas-6 Guard.reflexiveOscillation
  loop10 : C.History 10 Atlas.atlas-6
  loop10 = C.next loop9 Atlas.atlas-6 Guard.reflexiveOscillation

  a b : C.Prefix 10
  a = Atlas.atlas-6 , arrest10
  b = Atlas.atlas-6 , loop10

  checkpoint5 : C.Prefix 10 → C.Prefix 5
  checkpoint5 h = C.drop (C.drop (C.drop (C.drop (C.drop h))))

  observedCheckpoint : C.Prefix 10 → S
  observedCheckpoint h = proj₁ (checkpoint5 h)

  equalTerminal : proj₁ a ≡ proj₁ b
  equalTerminal = refl

  differentCheckpoint : observedCheckpoint a ≡ observedCheckpoint b → ⊥
  differentCheckpoint ()

  historyConsumer : Guide.ConsumerGuidedRefinement
    (λ (h : C.Prefix 10) → proj₁ h) (λ h → proj₁ h , observedCheckpoint h)
    observedCheckpoint
  historyConsumer = Guide.consumerGuidedRefinement
    (Guide.strictProjectionRefinement proj₁ (λ _ → refl)
      a b equalTerminal (λ eq → differentCheckpoint (cong proj₂ eq)))
    differentCheckpoint

  module O = Overlap (C.Prefix 5) (C.Prefix 10) (C.Prefix 5)
    (λ h → h) checkpoint5

  noMixedHistory : (s : H.GlobalSection O.fabric) →
    H.vertexValue s O.left ≡ checkpoint5 a →
    H.vertexValue s O.right ≡ b → ⊥
  noMixedHistory s l r = differentCheckpoint (cong proj₁
    (trans (sym l) (trans (proj₂ (proj₂ (O.fromSection s))) (cong checkpoint5 r))))


------------------------------------------------------------------------
-- Collective overlap on actual coordinate identities.
-- Every local stalk retains its own admitted payload; the common
-- coordinate is an edge, not a newly invented fine object.
------------------------------------------------------------------------
module SharedCoordinates (Window Key Value : Set)
    (Local : Window → Set)
    (Present : Window → Key → Set)
    (read : ∀ {w k} → Present w k → Local w → Value)
    (owner : (k : Key) → Σ Window (λ w → Present w k)) where

  fabric : H.TypedHyperfabric Window Key
  fabric = record
    { vertexStalk = Local
    ; edgeStalk = λ _ → Value
    ; incidence = Present
    ; restrict = read
    ; edgeProvenance = λ _ → "original shared coordinate" ∷ []
    ; edgeSalience = λ _ → 1
    ; fabricLabel = "collective indexed history overlap" }

  Assignment : Set
  Assignment = Σ ((w : Window) → Local w) (λ locals →
    Σ (Key → Value) (λ global →
      ∀ {w k} (i : Present w k) → read i (locals w) ≡ global k))

  assemble : Assignment → H.GlobalSection fabric
  assemble (locals , (global , matches)) = record
    { vertexValue = locals
    ; edgeValue = global
    ; compatible = matches
    ; sectionReceipt = "all original coordinate incidences agree" }

  extract : H.GlobalSection fabric → Assignment
  extract s = H.vertexValue s , (H.edgeValue s , H.compatible s)

  localReadback : (a : Assignment) (w : Window) →
    H.vertexValue (assemble a) w ≡ proj₁ a w
  localReadback a w = refl

  globalReadback : (a : Assignment) (k : Key) →
    H.edgeValue (assemble a) k ≡ proj₁ (proj₂ a) k
  globalReadback a k = refl

  -- Coordinate coverage forces the common assignment pointwise,
  -- without an extensional equality axiom for dependent functions.
  commonUnique : (s t : H.GlobalSection fabric) →
    ((w : Window) → H.vertexValue s w ≡ H.vertexValue t w) →
    (k : Key) → H.edgeValue s k ≡ H.edgeValue t k
  commonUnique s t same k with owner k
  ... | w , i = trans (sym (H.compatible s i))
    (trans (cong (read i) (same w)) (H.compatible t i))

  -- Pairwise agreement for ONE simultaneous selection is sufficient;
  -- separate pairwise existential witnesses are not.
  fromJointAgreement : (locals : (w : Window) → Local w) →
    (∀ {u v k} (i : Present u k) (j : Present v k) →
      read i (locals u) ≡ read j (locals v)) →
    H.GlobalSection fabric
  fromJointAgreement locals agree = assemble (locals , (common , matches))
    where
      common : Key → Value
      common k = read (proj₂ (owner k)) (locals (proj₁ (owner k)))

      matches : ∀ {w k} (i : Present w k) →
        read i (locals w) ≡ common k
      matches {k = k} i = agree i (proj₂ (owner k))

------------------------------------------------------------------------
-- Three independent local history windows with full pairwise support,
-- yet no global section. Each edge constraint is an actual incidence.
-- The collective affine obstruction is x=y=z and x=z+1.
------------------------------------------------------------------------
module CollectiveCycle where

  T : Set
  T = Base.TriTruth

  data Window : Set where ab bc ca : Window
  data Key : Set where a b c : Key

  data Present : Window → Key → Set where
    abA : Present ab a
    abB : Present ab b
    bcB : Present bc b
    bcC : Present bc c
    caC : Present ca c
    caA : Present ca a

  read : ∀ {w k} → Present w k → T → T
  read abA x = x
  read abB x = x
  read bcB x = x
  read bcC x = x
  read caC x = x
  read caA x = F.triAdd x F.triOne

  owner : (k : Key) → Σ Window (λ w → Present w k)
  owner a = ab , abA
  owner b = ab , abB
  owner c = bc , bcC

  module Joint = SharedCoordinates Window Key T (λ _ → T) Present read owner

  -- Every incident restriction is onto; in particular every
  -- one-coordinate overlap has full support in each local window.
  onto : ∀ {w k} (i : Present w k) (x : T) →
    Σ T (λ y → read i y ≡ x)
  onto abA x = x , refl
  onto abB x = x , refl
  onto bcB x = x , refl
  onto bcC x = x , refl
  onto caC x = x , refl
  onto caA Base.tri-low = Base.tri-high , refl
  onto caA Base.tri-mid = Base.tri-low , refl
  onto caA Base.tri-high = Base.tri-mid , refl

  localPair : ∀ {u v k} (i : Present u k) (j : Present v k)
    (x : T) → Σ T (λ y → read i x ≡ read j y)
  localPair i j x with onto j (read i x)
  ... | y , eq = y , sym eq

  noUnitFixed : (x : T) → x ≡ F.triAdd x F.triOne → ⊥
  noUnitFixed Base.tri-low ()
  noUnitFixed Base.tri-mid ()
  noUnitFixed Base.tri-high ()

  noCollectiveSection : H.GlobalSection Joint.fabric → ⊥
  noCollectiveSection s = noUnitFixed (H.vertexValue s ab)
    (trans abToCa (trans caShift
      (cong (λ x → F.triAdd x F.triOne) (sym abToCa))))
    where
      abToBc : H.vertexValue s ab ≡ H.vertexValue s bc
      abToBc = trans (H.compatible s abB) (sym (H.compatible s bcB))

      bcToCa : H.vertexValue s bc ≡ H.vertexValue s ca
      bcToCa = trans (H.compatible s bcC) (sym (H.compatible s caC))

      abToCa : H.vertexValue s ab ≡ H.vertexValue s ca
      abToCa = trans abToBc bcToCa

      -- a at ab agrees with the shifted a at ca, whereas
      -- the other two overlaps already force ab=ca.
      caShift : H.vertexValue s ca ≡ F.triAdd (H.vertexValue s ca) F.triOne
      caShift = trans (sym abToCa)
        (trans (H.compatible s abA) (sym (H.compatible s caA)))


------------------------------------------------------------------------
-- The overlap alone need not determine a collective consumer. This
-- fixture uses actual compatible assignments of the same typed fabric,
-- with two independently retained private coordinates.
------------------------------------------------------------------------
module PrivateConsumer where

  T : Set
  T = Base.TriTruth

  data Window : Set where left right : Window
  data Key : Set where common leftPrivate rightPrivate : Key

  data Present : Window → Key → Set where
    leftCommon : Present left common
    rightCommon : Present right common
    leftOwn : Present left leftPrivate
    rightOwn : Present right rightPrivate

  read : ∀ {w k} → Present w k → T × T → T
  read leftCommon = proj₁
  read rightCommon = proj₁
  read leftOwn = proj₂
  read rightOwn = proj₂

  owner : (k : Key) → Σ Window (λ w → Present w k)
  owner common = left , leftCommon
  owner leftPrivate = left , leftOwn
  owner rightPrivate = right , rightOwn

  module Joint = SharedCoordinates Window Key T (λ _ → T × T) Present read owner

  assign : T → T → T → Joint.Assignment
  assign s p q = (λ { left → s , p ; right → s , q }) ,
    ((λ { common → s ; leftPrivate → p ; rightPrivate → q }) ,
     (λ { leftCommon → refl ; rightCommon → refl ; leftOwn → refl ; rightOwn → refl }))

  boundary : Joint.Assignment → T
  boundary a = proj₁ (proj₂ a) common

  demand : Joint.Assignment → T × T
  demand a = proj₁ (proj₂ a) leftPrivate , proj₁ (proj₂ a) rightPrivate

  interaction : Joint.Assignment → T
  interaction a = F.triMul (proj₁ (demand a)) (proj₂ (demand a))

  one zeroProduct : Joint.Assignment
  one = assign Base.tri-low Base.tri-mid Base.tri-mid
  zeroProduct = assign Base.tri-low Base.tri-mid Base.tri-low

  sameBoundary : boundary one ≡ boundary zeroProduct
  sameBoundary = refl

  differentInteraction : interaction one ≡ interaction zeroProduct → ⊥
  differentInteraction ()

  refinement : Guide.ConsumerGuidedRefinement boundary
    (λ a → boundary a , demand a) interaction
  refinement = Guide.consumerGuidedRefinement
    (Guide.strictProjectionRefinement proj₁ (λ _ → refl)
      one zeroProduct sameBoundary
      (λ eq → differentInteraction
        (cong (λ v → F.triMul (proj₁ (proj₂ v)) (proj₂ (proj₂ v))) eq)))
    differentInteraction

  -- The joint private demand is sufficient for this particular
  -- interaction. It is not claimed to be necessary for every query.
  interactionReadback : (a : Joint.Assignment) →
    interaction a ≡ F.triMul (proj₁ (demand a)) (proj₂ (demand a))
  interactionReadback a = refl


------------------------------------------------------------------------
-- Quadratic consumer contraction after the actual affine chart has
-- been acquired. Reuse Paper 11's one-axis quadratic population and
-- the C3 histogram owner, not a second spectral algebra.
-- General congruence diagonalization and its source-chart certificates
-- are separate receiver obligations (reference checker).
------------------------------------------------------------------------

import DASHI.Mathematics.Complexity.PNPQuadraticMobiusExact as Quad
import DASHI.Mathematics.Complexity.PNPSignedCharacterTailExact as Hist
import DASHI.Mathematics.Complexity.PNPDualSyndromeFourierExact as Dual
import DASHI.Mathematics.Complexity.PNPF3SyndromeBoundaryExact as Syndrome
import Data.Vec.Base as Vec
import Data.Rational.Base as Rat

module QuadraticPhaseFold where

  T : Set
  T = Base.TriTruth

  Coeff : Set
  Coeff = T × T

  axis : Coeff → Hist.Hist
  axis (a , b) = Quad.axisQuad a b

  axisMass : (p : Coeff) → Syndrome.mass (axis p) ≡ Dual.three
  axisMass (Base.tri-low , Base.tri-low) = refl
  axisMass (Base.tri-low , Base.tri-mid) = refl
  axisMass (Base.tri-low , Base.tri-high) = refl
  axisMass (Base.tri-mid , Base.tri-low) = refl
  axisMass (Base.tri-mid , Base.tri-mid) = refl
  axisMass (Base.tri-mid , Base.tri-high) = refl
  axisMass (Base.tri-high , Base.tri-low) = refl
  axisMass (Base.tri-high , Base.tri-mid) = refl
  axisMass (Base.tri-high , Base.tri-high) = refl

  fold : ∀ {n} → Vec.Vec Coeff n → Hist.Hist
  fold Vec.[] = Dual.phase Base.tri-low
  fold (p Vec.∷ ps) = Hist.conv (axis p) (fold ps)

  foldMass : ∀ {n} (ps : Vec.Vec Coeff n) →
    Syndrome.mass (fold ps) ≡ Dual.pow3 n
  foldMass Vec.[] = refl
  foldMass (p Vec.∷ ps)
    rewrite Syndrome.massProduct (axis p) (fold ps)
          | axisMass p | foldMass ps = refl

  -- A linear phase on the quadratic radical cancels the nontrivial
  -- character without making the underlying coordinate set empty.
  radicalMidA : Hist.ca (axis (Base.tri-low , Base.tri-mid)) ≡ Rat.0ℚ
  radicalMidA = refl

  radicalMidB : Hist.cb (axis (Base.tri-low , Base.tri-mid)) ≡ Rat.0ℚ
  radicalMidB = refl

  radicalHighA : Hist.ca (axis (Base.tri-low , Base.tri-high)) ≡ Rat.0ℚ
  radicalHighA = refl

  radicalHighB : Hist.cb (axis (Base.tri-low , Base.tri-high)) ≡ Rat.0ℚ
  radicalHighB = refl

  radicalCancels : (h : Hist.Hist) →
    (Hist.ca (Hist.conv (axis (Base.tri-low , Base.tri-mid)) h) ≡ Rat.0ℚ) ×
    (Hist.cb (Hist.conv (axis (Base.tri-low , Base.tri-mid)) h) ≡ Rat.0ℚ)
  radicalCancels h = Dual.zeroCharacterLeft
    (axis (Base.tri-low , Base.tri-mid)) h radicalMidA radicalMidB

  -- The retained phase population supplies the actual total mass
  -- alongside both character coordinates. A character alone is not
  -- an existence witness.
  phaseSummary : Hist.Hist → Rat.ℚ × (Rat.ℚ × Rat.ℚ)
  phaseSummary h = Syndrome.mass h , (Hist.ca h , Hist.cb h)


------------------------------------------------------------------------
-- The attached geometry viewer uses INTEGER coordinate differences
-- for the real diagonal shadow. Here the original F3 field gives a
-- DIFFERENT quotient. Actual quadratic non-descent is witnessed in
-- that finite-field quotient, without claiming a real-chart identity.
------------------------------------------------------------------------
module DiagonalConsumer where
  T : Set
  T = Base.TriTruth

  Triple : Set
  Triple = T × (T × T)

  diff : T → T → T
  diff x y = F.triAdd (F.triNeg y) x

  diffShift : (x y t : T) →
    diff (F.triAdd x t) (F.triAdd y t) ≡ diff x y
  diffShift Base.tri-low Base.tri-low Base.tri-low = refl
  diffShift Base.tri-low Base.tri-low Base.tri-mid = refl
  diffShift Base.tri-low Base.tri-low Base.tri-high = refl
  diffShift Base.tri-low Base.tri-mid Base.tri-low = refl
  diffShift Base.tri-low Base.tri-mid Base.tri-mid = refl
  diffShift Base.tri-low Base.tri-mid Base.tri-high = refl
  diffShift Base.tri-low Base.tri-high Base.tri-low = refl
  diffShift Base.tri-low Base.tri-high Base.tri-mid = refl
  diffShift Base.tri-low Base.tri-high Base.tri-high = refl
  diffShift Base.tri-mid Base.tri-low Base.tri-low = refl
  diffShift Base.tri-mid Base.tri-low Base.tri-mid = refl
  diffShift Base.tri-mid Base.tri-low Base.tri-high = refl
  diffShift Base.tri-mid Base.tri-mid Base.tri-low = refl
  diffShift Base.tri-mid Base.tri-mid Base.tri-mid = refl
  diffShift Base.tri-mid Base.tri-mid Base.tri-high = refl
  diffShift Base.tri-mid Base.tri-high Base.tri-low = refl
  diffShift Base.tri-mid Base.tri-high Base.tri-mid = refl
  diffShift Base.tri-mid Base.tri-high Base.tri-high = refl
  diffShift Base.tri-high Base.tri-low Base.tri-low = refl
  diffShift Base.tri-high Base.tri-low Base.tri-mid = refl
  diffShift Base.tri-high Base.tri-low Base.tri-high = refl
  diffShift Base.tri-high Base.tri-mid Base.tri-low = refl
  diffShift Base.tri-high Base.tri-mid Base.tri-mid = refl
  diffShift Base.tri-high Base.tri-mid Base.tri-high = refl
  diffShift Base.tri-high Base.tri-high Base.tri-low = refl
  diffShift Base.tri-high Base.tri-high Base.tri-mid = refl
  diffShift Base.tri-high Base.tri-high Base.tri-high = refl

  shadow : Triple → T × T
  shadow (x , (y , z)) = diff x z , diff y z

  shift : Triple → T → Triple
  shift (x , (y , z)) t = F.triAdd x t ,
    (F.triAdd y t , F.triAdd z t)

  shadowInvariant : (p : Triple) (t : T) →
    shadow (shift p t) ≡ shadow p
  shadowInvariant (x , (y , z)) t
    rewrite diffShift x z t | diffShift y z t = refl

  sum3 : Triple → T
  sum3 (x , (y , z)) = F.triAdd x (F.triAdd y z)

  phaseNorm : Triple → T
  phaseNorm (x , (y , z)) =
    F.triAdd (Quad.square x) (F.triAdd (Quad.square y) (Quad.square z))

  -- 3 t^2 = 0 in the field, not in the real cube.
  normShift : (p : Triple) (t : T) →
    phaseNorm (shift p t) ≡ F.triAdd (phaseNorm p)
      (F.triMul Base.tri-high (F.triMul t (sum3 p)))
  normShift (Base.tri-low , (Base.tri-low , Base.tri-low)) Base.tri-low = refl
  normShift (Base.tri-low , (Base.tri-low , Base.tri-low)) Base.tri-mid = refl
  normShift (Base.tri-low , (Base.tri-low , Base.tri-low)) Base.tri-high = refl
  normShift (Base.tri-low , (Base.tri-low , Base.tri-mid)) Base.tri-low = refl
  normShift (Base.tri-low , (Base.tri-low , Base.tri-mid)) Base.tri-mid = refl
  normShift (Base.tri-low , (Base.tri-low , Base.tri-mid)) Base.tri-high = refl
  normShift (Base.tri-low , (Base.tri-low , Base.tri-high)) Base.tri-low = refl
  normShift (Base.tri-low , (Base.tri-low , Base.tri-high)) Base.tri-mid = refl
  normShift (Base.tri-low , (Base.tri-low , Base.tri-high)) Base.tri-high = refl
  normShift (Base.tri-low , (Base.tri-mid , Base.tri-low)) Base.tri-low = refl
  normShift (Base.tri-low , (Base.tri-mid , Base.tri-low)) Base.tri-mid = refl
  normShift (Base.tri-low , (Base.tri-mid , Base.tri-low)) Base.tri-high = refl
  normShift (Base.tri-low , (Base.tri-mid , Base.tri-mid)) Base.tri-low = refl
  normShift (Base.tri-low , (Base.tri-mid , Base.tri-mid)) Base.tri-mid = refl
  normShift (Base.tri-low , (Base.tri-mid , Base.tri-mid)) Base.tri-high = refl
  normShift (Base.tri-low , (Base.tri-mid , Base.tri-high)) Base.tri-low = refl
  normShift (Base.tri-low , (Base.tri-mid , Base.tri-high)) Base.tri-mid = refl
  normShift (Base.tri-low , (Base.tri-mid , Base.tri-high)) Base.tri-high = refl
  normShift (Base.tri-low , (Base.tri-high , Base.tri-low)) Base.tri-low = refl
  normShift (Base.tri-low , (Base.tri-high , Base.tri-low)) Base.tri-mid = refl
  normShift (Base.tri-low , (Base.tri-high , Base.tri-low)) Base.tri-high = refl
  normShift (Base.tri-low , (Base.tri-high , Base.tri-mid)) Base.tri-low = refl
  normShift (Base.tri-low , (Base.tri-high , Base.tri-mid)) Base.tri-mid = refl
  normShift (Base.tri-low , (Base.tri-high , Base.tri-mid)) Base.tri-high = refl
  normShift (Base.tri-low , (Base.tri-high , Base.tri-high)) Base.tri-low = refl
  normShift (Base.tri-low , (Base.tri-high , Base.tri-high)) Base.tri-mid = refl
  normShift (Base.tri-low , (Base.tri-high , Base.tri-high)) Base.tri-high = refl
  normShift (Base.tri-mid , (Base.tri-low , Base.tri-low)) Base.tri-low = refl
  normShift (Base.tri-mid , (Base.tri-low , Base.tri-low)) Base.tri-mid = refl
  normShift (Base.tri-mid , (Base.tri-low , Base.tri-low)) Base.tri-high = refl
  normShift (Base.tri-mid , (Base.tri-low , Base.tri-mid)) Base.tri-low = refl
  normShift (Base.tri-mid , (Base.tri-low , Base.tri-mid)) Base.tri-mid = refl
  normShift (Base.tri-mid , (Base.tri-low , Base.tri-mid)) Base.tri-high = refl
  normShift (Base.tri-mid , (Base.tri-low , Base.tri-high)) Base.tri-low = refl
  normShift (Base.tri-mid , (Base.tri-low , Base.tri-high)) Base.tri-mid = refl
  normShift (Base.tri-mid , (Base.tri-low , Base.tri-high)) Base.tri-high = refl
  normShift (Base.tri-mid , (Base.tri-mid , Base.tri-low)) Base.tri-low = refl
  normShift (Base.tri-mid , (Base.tri-mid , Base.tri-low)) Base.tri-mid = refl
  normShift (Base.tri-mid , (Base.tri-mid , Base.tri-low)) Base.tri-high = refl
  normShift (Base.tri-mid , (Base.tri-mid , Base.tri-mid)) Base.tri-low = refl
  normShift (Base.tri-mid , (Base.tri-mid , Base.tri-mid)) Base.tri-mid = refl
  normShift (Base.tri-mid , (Base.tri-mid , Base.tri-mid)) Base.tri-high = refl
  normShift (Base.tri-mid , (Base.tri-mid , Base.tri-high)) Base.tri-low = refl
  normShift (Base.tri-mid , (Base.tri-mid , Base.tri-high)) Base.tri-mid = refl
  normShift (Base.tri-mid , (Base.tri-mid , Base.tri-high)) Base.tri-high = refl
  normShift (Base.tri-mid , (Base.tri-high , Base.tri-low)) Base.tri-low = refl
  normShift (Base.tri-mid , (Base.tri-high , Base.tri-low)) Base.tri-mid = refl
  normShift (Base.tri-mid , (Base.tri-high , Base.tri-low)) Base.tri-high = refl
  normShift (Base.tri-mid , (Base.tri-high , Base.tri-mid)) Base.tri-low = refl
  normShift (Base.tri-mid , (Base.tri-high , Base.tri-mid)) Base.tri-mid = refl
  normShift (Base.tri-mid , (Base.tri-high , Base.tri-mid)) Base.tri-high = refl
  normShift (Base.tri-mid , (Base.tri-high , Base.tri-high)) Base.tri-low = refl
  normShift (Base.tri-mid , (Base.tri-high , Base.tri-high)) Base.tri-mid = refl
  normShift (Base.tri-mid , (Base.tri-high , Base.tri-high)) Base.tri-high = refl
  normShift (Base.tri-high , (Base.tri-low , Base.tri-low)) Base.tri-low = refl
  normShift (Base.tri-high , (Base.tri-low , Base.tri-low)) Base.tri-mid = refl
  normShift (Base.tri-high , (Base.tri-low , Base.tri-low)) Base.tri-high = refl
  normShift (Base.tri-high , (Base.tri-low , Base.tri-mid)) Base.tri-low = refl
  normShift (Base.tri-high , (Base.tri-low , Base.tri-mid)) Base.tri-mid = refl
  normShift (Base.tri-high , (Base.tri-low , Base.tri-mid)) Base.tri-high = refl
  normShift (Base.tri-high , (Base.tri-low , Base.tri-high)) Base.tri-low = refl
  normShift (Base.tri-high , (Base.tri-low , Base.tri-high)) Base.tri-mid = refl
  normShift (Base.tri-high , (Base.tri-low , Base.tri-high)) Base.tri-high = refl
  normShift (Base.tri-high , (Base.tri-mid , Base.tri-low)) Base.tri-low = refl
  normShift (Base.tri-high , (Base.tri-mid , Base.tri-low)) Base.tri-mid = refl
  normShift (Base.tri-high , (Base.tri-mid , Base.tri-low)) Base.tri-high = refl
  normShift (Base.tri-high , (Base.tri-mid , Base.tri-mid)) Base.tri-low = refl
  normShift (Base.tri-high , (Base.tri-mid , Base.tri-mid)) Base.tri-mid = refl
  normShift (Base.tri-high , (Base.tri-mid , Base.tri-mid)) Base.tri-high = refl
  normShift (Base.tri-high , (Base.tri-mid , Base.tri-high)) Base.tri-low = refl
  normShift (Base.tri-high , (Base.tri-mid , Base.tri-high)) Base.tri-mid = refl
  normShift (Base.tri-high , (Base.tri-mid , Base.tri-high)) Base.tri-high = refl
  normShift (Base.tri-high , (Base.tri-high , Base.tri-low)) Base.tri-low = refl
  normShift (Base.tri-high , (Base.tri-high , Base.tri-low)) Base.tri-mid = refl
  normShift (Base.tri-high , (Base.tri-high , Base.tri-low)) Base.tri-high = refl
  normShift (Base.tri-high , (Base.tri-high , Base.tri-mid)) Base.tri-low = refl
  normShift (Base.tri-high , (Base.tri-high , Base.tri-mid)) Base.tri-mid = refl
  normShift (Base.tri-high , (Base.tri-high , Base.tri-mid)) Base.tri-high = refl
  normShift (Base.tri-high , (Base.tri-high , Base.tri-high)) Base.tri-low = refl
  normShift (Base.tri-high , (Base.tri-high , Base.tri-high)) Base.tri-mid = refl
  normShift (Base.tri-high , (Base.tri-high , Base.tri-high)) Base.tri-high = refl

  origin point : Triple
  origin = Base.tri-low , (Base.tri-low , Base.tri-low)
  point = Base.tri-mid , (Base.tri-low , Base.tri-low)

  originConstant : (t : T) → phaseNorm (shift origin t) ≡ Base.tri-low
  originConstant Base.tri-low = refl
  originConstant Base.tri-mid = refl
  originConstant Base.tri-high = refl

  pointPhase0 : phaseNorm (shift point Base.tri-low) ≡ Base.tri-mid
  pointPhase0 = refl

  pointPhase1 : phaseNorm (shift point Base.tri-mid) ≡ Base.tri-low
  pointPhase1 = refl

  pointPhase2 : phaseNorm (shift point Base.tri-high) ≡ Base.tri-high
  pointPhase2 = refl

  differentNorm : phaseNorm point ≡ phaseNorm (shift point Base.tri-mid) → ⊥
  differentNorm ()

  -- Same original finite-field shadow, distinct consumer outcomes.
  -- Reuse the existing strict refinement owner.
  refineShadow : Guide.ConsumerGuidedRefinement shadow
    (λ p → shadow p , phaseNorm p) phaseNorm
  refineShadow = Guide.consumerGuidedRefinement
    (Guide.strictProjectionRefinement proj₁ (λ _ → refl)
      point (shift point Base.tri-mid)
      (sym (shadowInvariant point Base.tri-mid))
      (λ eq → differentNorm (cong proj₂ eq)))
    differentNorm


------------------------------------------------------------------------
-- Joint phase populations: original C3 face reopening and quadratic
-- axis algebra. Distinct pairwise witnesses cannot determine a joint
-- phase relation. The finite Fourier receiver contracts actual source
-- forms; native general matrix and finite-table acceptance separate.
------------------------------------------------------------------------

import DASHI.Reasoning.ZetaFaceReopeningExact as Face
import Data.Rational.Tactic.RingSolver as Ring

module JointPhaseSupport where

  T : Set
  T = Base.TriTruth

  LocalSource : Set
  LocalSource = T × T

  Source : Set
  Source = LocalSource × LocalSource

  localPhase : LocalSource → T
  localPhase (x , y) = F.triAdd x (Quad.square y)

  localWitness : T → LocalSource
  localWitness t = t , F.triZero

  localExact : (t : T) → localPhase (localWitness t) ≡ t
  localExact t = F.triAdd-identityʳ t

  first second : Source → T
  first x = localPhase (proj₁ x)
  second x = localPhase (proj₂ x)

  third : T → Source → T
  third offset x = F.triAdd offset (F.triAdd (first x) (second x))

  realize : T → T → Source
  realize a b = localWitness a , localWitness b

  thirdExact : (offset a b : T) →
    third offset (realize a b) ≡ F.triAdd offset (F.triAdd a b)
  thirdExact offset a b rewrite localExact a | localExact b = refl

  pairAB : (a b : T) →
    Σ Source (λ x → (first x ≡ a) × (second x ≡ b))
  pairAB a b = realize a b , (localExact a , localExact b)

  pairAC : (offset a c : T) →
    Σ Source (λ x → (first x ≡ a) × (third offset x ≡ c))
  pairAC offset a c = realize a b , (localExact a ,
    trans (thirdExact offset a b)
      (trans (cong (F.triAdd offset) (Syndrome.restoreTrit a (F.triAdd (F.triNeg offset) c)))
        (Syndrome.restoreTrit offset c)))
    where
      b = F.triAdd (F.triNeg a) (F.triAdd (F.triNeg offset) c)

  pairBC : (offset b c : T) →
    Σ Source (λ x → (second x ≡ b) × (third offset x ≡ c))
  pairBC offset b c = realize a b , (localExact b ,
    trans (thirdExact offset a b)
      (trans (cong (F.triAdd offset) (F.triAdd-comm a b))
        (trans (cong (F.triAdd offset) (Syndrome.restoreTrit b (F.triAdd (F.triNeg offset) c)))
          (Syndrome.restoreTrit offset c))))
    where
      a = F.triAdd (F.triNeg b) (F.triAdd (F.triNeg offset) c)

  noShiftEqual : (a : T) → F.triAdd F.triZero a ≡ F.triAdd F.triOne a → ⊥
  noShiftEqual Base.tri-low ()
  noShiftEqual Base.tri-mid ()
  noShiftEqual Base.tri-high ()

  disjoint : (x y : Source) → first x ≡ first y → second x ≡ second y →
    third F.triZero x ≡ third F.triOne y → ⊥
  disjoint x y e f g rewrite e | f =
    noShiftEqual (F.triAdd (first y) (second y)) g

  -- The phase offset is retained as a constitutive condition of the
  -- world, not erased by an observation of its first two outcomes.
  World : Set
  World = T × Source

  observePair : World → T × T
  observePair w = first (proj₂ w) , second (proj₂ w)

  observeThird : World → T
  observeThird w = third (proj₁ w) (proj₂ w)

  w0 w1 : World
  w0 = F.triZero , realize F.triZero F.triZero
  w1 = F.triOne , realize F.triZero F.triZero

  samePair : observePair w0 ≡ observePair w1
  samePair = refl

  differentThird : observeThird w0 ≡ observeThird w1 → ⊥
  differentThird ()

  guided : Guide.ConsumerGuidedRefinement observePair
    (λ w → observePair w , observeThird w) observeThird
  guided = Guide.consumerGuidedRefinement
    (Guide.strictProjectionRefinement proj₁ (λ _ → refl) w0 w1
      samePair (λ eq → differentThird (cong proj₂ eq))) differentThird

  -- Reuse the original exact face decoder. Pairwise populations plus
  -- the retained eight anchors determine the full phase table.
  faceReopen : (f : Face.Cube) (a b c : Face.Phase) →
    Face.reopen (Face.observe f) a b c ≡ f a b c
  faceReopen = Face.reopenExact

module PairedDualLine where
  open Rat using (ℚ; _+_; _-_; _*_; 1ℚ)

  -- Pairing opposite dual characters contributes 3 h0 - mass after
  -- the requested phase rotation. No floating complex arithmetic.
  pairExact : (h : Hist.Hist) →
    Dual.three * Hist.h0 h - Syndrome.mass h ≡ Hist.u h
  pairExact (Hist.hist a b c) = Ring.solve (a ∷ b ∷ c ∷ [])


------------------------------------------------------------------------
-- Present nuclear observation is not future-complete under the
-- original Yijing trigram exchange. Reopen using actual line reads.
-- This is a finite symbolic operator theorem, not divination authority.
------------------------------------------------------------------------

import DASHI.Biology.DASHIYijingRelationalOperatorsExact as YijingOps
import DASHI.Biology.DASHIYijingTernaryDivinationExact as YijingCarrier
import DASHI.Biology.TriadicKernelLiftQuotientExact as YijingTrit

module NuclearFutureObservation where

  Hex : Set
  Hex = YijingCarrier.TernaryHexagram

  observe : Hex → Hex × Hex
  observe x = YijingOps.nuclearHexagram x ,
    YijingOps.nuclearHexagram (YijingOps.exchangeTrigrams x)

  reopen : Hex × Hex → Hex
  reopen (u , v) =
    YijingOps.lineAt YijingOps.lineThree v Vec.∷
    YijingOps.lineAt YijingOps.lineOne u Vec.∷
    YijingOps.lineAt YijingOps.lineTwo u Vec.∷
    YijingOps.lineAt YijingOps.lineThree u Vec.∷
    YijingOps.lineAt YijingOps.lineSix u Vec.∷
    YijingOps.lineAt YijingOps.lineTwo v Vec.∷ Vec.[]

  reopenExact : (x : Hex) → reopen (observe x) ≡ x
  reopenExact (a Vec.∷ b Vec.∷ c Vec.∷ d Vec.∷ e Vec.∷ f Vec.∷ Vec.[]) = refl

  futureInjective : (x y : Hex) → observe x ≡ observe y → x ≡ y
  futureInjective x y eq =
    trans (sym (reopenExact x)) (trans (cong reopen eq) (reopenExact y))

  x0 x1 : Hex
  x0 = YijingTrit.negativeTrit Vec.∷ YijingTrit.negativeTrit Vec.∷
    YijingTrit.negativeTrit Vec.∷ YijingTrit.negativeTrit Vec.∷
    YijingTrit.negativeTrit Vec.∷ YijingTrit.negativeTrit Vec.∷ Vec.[]
  x1 = YijingTrit.positiveTrit Vec.∷ YijingTrit.negativeTrit Vec.∷
    YijingTrit.negativeTrit Vec.∷ YijingTrit.negativeTrit Vec.∷
    YijingTrit.negativeTrit Vec.∷ YijingTrit.negativeTrit Vec.∷ Vec.[]

  samePresent : YijingOps.nuclearHexagram x0 ≡ YijingOps.nuclearHexagram x1
  samePresent = refl

  differentFuture :
    YijingOps.nuclearHexagram (YijingOps.exchangeTrigrams x0) ≡
    YijingOps.nuclearHexagram (YijingOps.exchangeTrigrams x1) → ⊥
  differentFuture ()

  futureRefinement : Guide.ConsumerGuidedRefinement
    YijingOps.nuclearHexagram observe
    (λ x → YijingOps.nuclearHexagram (YijingOps.exchangeTrigrams x))
  futureRefinement = Guide.consumerGuidedRefinement
    (Guide.strictProjectionRefinement proj₁ (λ _ → refl)
      x0 x1 samePresent (λ eq → differentFuture (cong proj₂ eq)))
    differentFuture


------------------------------------------------------------------------
-- Recursive ordinal constituent geometry. The decimal word is a
-- positional observation, not a chronological history. Each digit
-- reuses the original ten-state carrier and both exact readbacks.
------------------------------------------------------------------------

import DASHI.Biology.NonaryCompletionPhaseQuotientExact as Completion
import DASHI.Biology.BalancedTernaryHarmonicCarrierExact as Harmonic
import DASHI.Foundations.StageAtlasZeroToTwelve as Stage012
import DASHI.Foundations.StageZeroToTwelveTransitionCore as StageEdges
import Data.List.Base as OrdList

module CompositionalOrdinal where

  Word : Set
  Word = OrdList.List Completion.DecimalCompletionState

  Geometry : Set
  Geometry = OrdList.List Harmonic.CoarseChannel

  ModePhase : Set
  ModePhase = OrdList.List (Completion.ComplementMode5 × Completion.BinaryPhase)

  encodeGeometry : Word → Geometry
  encodeGeometry OrdList.[] = OrdList.[]
  encodeGeometry (d OrdList.∷ ds) =
    Completion.toCoarseChannel d OrdList.∷ encodeGeometry ds

  decodeGeometry : Geometry → Word
  decodeGeometry OrdList.[] = OrdList.[]
  decodeGeometry (g OrdList.∷ gs) =
    Completion.fromCoarseChannel g OrdList.∷ decodeGeometry gs

  geometryReadback : (w : Word) → decodeGeometry (encodeGeometry w) ≡ w
  geometryReadback OrdList.[] = refl
  geometryReadback (d OrdList.∷ ds)
    rewrite Completion.fromAfterToCoarseChannel d | geometryReadback ds = refl

  wordReadback : (g : Geometry) → encodeGeometry (decodeGeometry g) ≡ g
  wordReadback OrdList.[] = refl
  wordReadback (g OrdList.∷ gs)
    rewrite Completion.toAfterFromCoarseChannel g | wordReadback gs = refl

  encodePhase : Word → ModePhase
  encodePhase OrdList.[] = OrdList.[]
  encodePhase (d OrdList.∷ ds) =
    Completion.encodeModePhase d OrdList.∷ encodePhase ds

  decodePhase : ModePhase → Word
  decodePhase OrdList.[] = OrdList.[]
  decodePhase (p OrdList.∷ ps) =
    Completion.decodeModePhase p OrdList.∷ decodePhase ps

  phaseReadback : (w : Word) → decodePhase (encodePhase w) ≡ w
  phaseReadback OrdList.[] = refl
  phaseReadback (d OrdList.∷ ds)
    rewrite Completion.decodeAfterEncode d | phaseReadback ds = refl

  modeReadback : (ps : ModePhase) → encodePhase (decodePhase ps) ≡ ps
  modeReadback OrdList.[] = refl
  modeReadback (p OrdList.∷ ps)
    rewrite Completion.encodeAfterDecode p | modeReadback ps = refl

  -- Typed symbolic constituent lookup, not an assertion that
  -- the stage and ten-state coordinate have the same action.
  role : Completion.DecimalCompletionState → Stage012.StageAtlasZeroToTwelve
  role Completion.d0 = Stage012.stage-0
  role Completion.d1 = Stage012.stage-1
  role Completion.d2 = Stage012.stage-2
  role Completion.d3 = Stage012.stage-3
  role Completion.d4 = Stage012.stage-4
  role Completion.d5 = Stage012.stage-5
  role Completion.d6 = Stage012.stage-6
  role Completion.d7 = Stage012.stage-7
  role Completion.d8 = Stage012.stage-8
  role Completion.j9 = Stage012.stage-9

  carryRole : Stage012.StageAtlasZeroToTwelve
  carryRole = Stage012.stage-10

  twentyFour : Word
  twentyFour = Completion.d2 OrdList.∷ Completion.d4 OrdList.∷ OrdList.[]

  twentyFourGeometry : encodeGeometry twentyFour ≡
    Harmonic.ordinaryChannel
      (Harmonic.balancedPair Harmonic.negativeTrit Harmonic.positiveTrit)
    OrdList.∷ Harmonic.ordinaryChannel
      (Harmonic.balancedPair Harmonic.zeroTrit Harmonic.zeroTrit)
    OrdList.∷ OrdList.[]
  twentyFourGeometry = refl

  twentyFourPhase : encodePhase twentyFour ≡
    (Completion.mode27 , Completion.directPhase) OrdList.∷
    (Completion.mode45 , Completion.directPhase) OrdList.∷ OrdList.[]
  twentyFourPhase = refl

  -- Actual local edge constructors. A promoted version would need
  -- its own valuation/memory/admission and actual history.
  localTemplate23 : StageEdges.GuardedStage012Edge Stage012.stage-2 Stage012.stage-3
  localTemplate23 = StageEdges.articulateLocal

  localTemplate34 : StageEdges.GuardedStage012Edge Stage012.stage-3 Stage012.stage-4
  localTemplate34 = StageEdges.exposeCounterframe

  -- Original payload is retained, never generated by a numeral.
  -- A consumer may supply admitted history, sign, face, residual,
  -- or independent phase data as Payload.
  module Retain (Payload : Set) where

    Fine : Set
    Fine = Word × Payload

    View : Set
    View = Geometry × Payload

    observe : Fine → View
    observe (w , p) = encodeGeometry w , p

    reopen : View → Fine
    reopen (g , p) = decodeGeometry g , p

    exact : (x : Fine) → reopen (observe x) ≡ x
    exact (w , p) rewrite geometryReadback w = refl


------------------------------------------------------------------------
-- A residual may control the admission of a new scale even if it
-- is invisible to the present consumer. Use the ORIGINAL dependency,
-- reachability and future-language owners. This is a declared finite
-- promotion fixture, not a historical stage or external relay rule.
------------------------------------------------------------------------
import DASHI.Core.TypedDependencyCore as PromotionDependency
import DASHI.Core.AdmissibleReachability as PromotionReach
import DASHI.Core.FutureObservationLanguageQuotientExact as PromotionFuture

module GuardedPromotionFixture where

  T : Set
  T = Base.TriTruth

  data State : Set where
    ready : T → T → State
    carried : T → T → T → State

  data Action : Set where
    promote : Action

  admission : State → Action → Set
  admission (ready x r) promote = r ≡ F.triOne
  admission (carried x r fresh) promote = ⊥

  target : State → State
  target (ready x r) = carried x r F.triOne
  target (carried x r fresh) = carried x r fresh

  system : PromotionDependency.DependentActionSystem State Action
  system = record
    { Precondition = admission
    ; Postcondition = λ before action after → after ≡ target before
    ; actionLabel = λ _ → "guarded fixture scale promotion" }

  visible : State → T
  visible (ready x r) = x
  visible (carried x r fresh) = x

  good bad : State
  good = ready F.triZero F.triOne
  bad = ready F.triZero F.triZero

  samePresent : visible good ≡ visible bad
  samePresent = refl

  admitted : PromotionDependency.AdmissibleAction system good promote
  admitted = record
    { precondition = refl
    ; after = carried F.triZero F.triOne F.triOne
    ; postcondition = refl
    ; dependencyReceipt = "actual residual is one; fresh coordinate retained" }

  goodFuture : PromotionFuture.FutureObservation system visible good
    (promote OrdList.∷ OrdList.[]) F.triZero
  goodFuture = PromotionFuture.futureObservation
    (carried F.triZero F.triOne F.triOne)
    (PromotionReach.executesCons admitted PromotionReach.executesNil) refl

  badNoAdmission : F.triZero ≡ F.triOne → ⊥
  badNoAdmission ()

  noBadFuture : PromotionFuture.FutureObservation system visible bad
    (promote OrdList.∷ OrdList.[]) F.triZero → ⊥
  noBadFuture (PromotionFuture.futureObservation after
    (PromotionReach.executesCons step rest) eq) =
    badNoAdmission (PromotionDependency.precondition step)

  notFutureEquivalent :
    PromotionFuture.FutureObservationEquivalent system visible good bad → ⊥
  notFutureEquivalent equiv = noBadFuture
    (PromotionFuture.forward
      (PromotionFuture.sameFutureLanguage equiv
        (promote OrdList.∷ OrdList.[]) F.triZero) goodFuture)

  -- The actual source pair, including the hidden guard, can be
  -- reopened from the promoted state in this particular fixture.
  reopenSource : State → State
  reopenSource (ready x r) = ready x r
  reopenSource (carried x r fresh) = ready x r

  promotionReadback : (x r : T) →
    reopenSource (target (ready x r)) ≡ ready x r
  promotionReadback x r = refl


------------------------------------------------------------------------
-- Johl Brown / DASHI, ChatGPT-assisted, 14 December 2026.
-- Coordinate receiver for the selected row/column sum + independent
-- face-tag law in QEFGCPEDConnectedTransportExact (#1598,
-- 1d06aadd9ddba8224d01089bd88d1cb37424d4d8).
-- Do not import that unmerged branch. Reuse the common original T18,
-- Grothendieck, boundary-anchored mediation and carry owners here.
-- The chosen law is not a general semantic face law.
------------------------------------------------------------------------
import DASHI.Reasoning.TrialecticThreeCellHyperformSynthesisExact as CarryCell
import DASHI.Reasoning.TrialecticGrothendieckThreeCellDescentExact as CarryGroth
import DASHI.Reasoning.TrialecticGrothendieckBoundaryAnchoredMediationExact as CarryAnchor
import DASHI.Reasoning.TrialecticThreeCellCarryDepthExact as CarryDepth
import DASHI.Reasoning.TrialecticBoundaryFaceNonfactorabilityExact as CarryFace
import DASHI.Foundations.Base369Ternary27HypervoxelFabricGeometryExact as CarryCube
import DASHI.Foundations.SSPTritCarrier as CarrySSP

module SelectedMediatedCarryFibre where

  T : Set
  T = CarrySSP.SSPTrit

  C : Set
  C = CarryCell.TrialecticBasis3Cell

  fromSSP : T → Base.TriTruth
  fromSSP CarrySSP.sspNegOne = Base.tri-high
  fromSSP CarrySSP.sspZero = Base.tri-low
  fromSSP CarrySSP.sspPosOne = Base.tri-mid

  toSSP : Base.TriTruth → T
  toSSP Base.tri-low = CarrySSP.sspZero
  toSSP Base.tri-mid = CarrySSP.sspPosOne
  toSSP Base.tri-high = CarrySSP.sspNegOne

  fromTo : (x : Base.TriTruth) → fromSSP (toSSP x) ≡ x
  fromTo Base.tri-low = refl
  fromTo Base.tri-mid = refl
  fromTo Base.tri-high = refl

  toFrom : (x : T) → toSSP (fromSSP x) ≡ x
  toFrom CarrySSP.sspNegOne = refl
  toFrom CarrySSP.sspZero = refl
  toFrom CarrySSP.sspPosOne = refl

  subtotal : T → T → Base.TriTruth
  subtotal a b = F.triAdd (fromSSP a) (fromSSP b)

  sum3 : T → T → T → T
  sum3 a b c = toSSP (F.triAdd (subtotal a b) (fromSSP c))

  missing : T → T → T → T
  missing a b s = toSSP (F.triAdd (F.triNeg (subtotal a b)) (fromSSP s))

  recoverMissing : (a b c : T) → missing a b (sum3 a b c) ≡ c
  recoverMissing a b c
    rewrite fromTo (F.triAdd (subtotal a b) (fromSSP c))
          | Syndrome.cancelTrit (subtotal a b) (fromSSP c)
          | toFrom c = refl

  restoreSum : (a b s : T) → sum3 a b (missing a b s) ≡ s
  restoreSum a b s
    rewrite fromTo (F.triAdd (F.triNeg (subtotal a b)) (fromSSP s))
          | Syndrome.restoreTrit (subtotal a b) (fromSSP s)
          | toFrom s = refl

  tag : CarryFace.TriadicFaceRelation → T
  tag CarryFace.reciprocalFace = CarrySSP.sspPosOne
  tag CarryFace.underdeterminedFace = CarrySSP.sspZero
  tag CarryFace.coerciveFace = CarrySSP.sspNegOne

  untag : T → CarryFace.TriadicFaceRelation
  untag CarrySSP.sspPosOne = CarryFace.reciprocalFace
  untag CarrySSP.sspZero = CarryFace.underdeterminedFace
  untag CarrySSP.sspNegOne = CarryFace.coerciveFace

  untagTag : (f : CarryFace.TriadicFaceRelation) → untag (tag f) ≡ f
  untagTag CarryFace.reciprocalFace = refl
  untagTag CarryFace.underdeterminedFace = refl
  untagTag CarryFace.coerciveFace = refl

  tagUntag : (t : T) → tag (untag t) ≡ t
  tagUntag CarrySSP.sspPosOne = refl
  tagUntag CarrySSP.sspZero = refl
  tagUntag CarrySSP.sspNegOne = refl

  Source : Set
  Source = CarryCell.StructuredBoundaryCoordinates × CarryFace.TriadicFaceRelation

  record Residual16 : Set where
    constructor residual16
    field
      a b : C
      cz : T
      sab sbc sca : C

  project : Source → C
  project (CarryCell.structured-boundary-coordinates a b c sab sbc sca , f) =
    CarryCube.ternary27Point
      (sum3 (CarryCube.x a) (CarryCube.x b) (CarryCube.x c))
      (sum3 (CarryCube.y a) (CarryCube.y b) (CarryCube.y c))
      (tag f)

  pack : Source → C × Residual16
  pack src@(CarryCell.structured-boundary-coordinates a b c sab sbc sca , f) =
    project src , residual16 a b (CarryCube.z c) sab sbc sca

  reopen : C × Residual16 → Source
  reopen (CarryCube.ternary27Point sx sy sf , residual16 a b cz sab sbc sca) =
    CarryCell.structured-boundary-coordinates a b
      (CarryCube.ternary27Point
        (missing (CarryCube.x a) (CarryCube.x b) sx)
        (missing (CarryCube.y a) (CarryCube.y b) sy) cz)
      sab sbc sca , untag sf

  reopenExact : (src : Source) → reopen (pack src) ≡ src
  reopenExact (CarryCell.structured-boundary-coordinates a b
      (CarryCube.ternary27Point cx cy cz) sab sbc sca , f)
    rewrite recoverMissing (CarryCube.x a) (CarryCube.x b) cx
          | recoverMissing (CarryCube.y a) (CarryCube.y b) cy
          | untagTag f = refl

  packExact : (p : C × Residual16) → pack (reopen p) ≡ p
  packExact (CarryCube.ternary27Point sx sy sf , residual16 a b cz sab sbc sca)
    rewrite restoreSum (CarryCube.x a) (CarryCube.x b) sx
          | restoreSum (CarryCube.y a) (CarryCube.y b) sy
          | tagUntag sf = refl

  exactChart : Tower.FibreEquivalence Source (C × Residual16)
  exactChart = Tower.fibreEquivalence pack reopen reopenExact packExact

  sourceCoordinates : CarryCell.StructuredTrialecticState → Source
  sourceCoordinates s = CarryCell.compatibleBoundaryToCoordinates
    (CarryCell.structuredBoundary s) , CarryCell.triadicFace s

  sourceState : Source → CarryCell.StructuredTrialecticState
  sourceState (b , f) = CarryCell.structured-trialectic-state
    (CarryCell.coordinatesToCompatibleBoundary b) f

  stateReadback : (s : CarryCell.StructuredTrialecticState) →
    sourceState (sourceCoordinates s) ≡ s
  stateReadback (CarryCell.structured-trialectic-state b f)
    rewrite CarryCell.boundaryCoordinatesRoundTrip b = refl

  -- The coordinate version of the selected #1598 law. Actual supplied
  -- mediation and all three edge identities remain in the original
  -- boundary-anchored gluing witness, not in a Boolean inferred from y.
  law : CarryGroth.FaceMediationLaw
  law b f y = y ≡ project (CarryCell.compatibleBoundaryToCoordinates b , f)

  Section : Set₁
  Section = CarryGroth.GrothendieckFaceMediatedSection law

  carry : (d : Nat) (s : Section) →
    CarryDepth.TrialecticCellCarryStep d
      (CarryGroth.mediatedStructuredState s)
      (CarryAnchor.toBoundaryAnchoredSecondOrderCellGluing s)
  carry d s = CarryDepth.promoteWithFaceGluing d
    (CarryGroth.mediatedStructuredState s)
    (CarryAnchor.toBoundaryAnchoredSecondOrderCellGluing s)

  residual : Section → Residual16
  residual s = proj₂ (pack (sourceCoordinates (CarryGroth.mediatedStructuredState s)))

  reopenCarry : (d : Nat) (s : Section) →
    reopen (CarryDepth.nextDepthCell (carry d s) , residual s) ≡
      sourceCoordinates (CarryDepth.retainedSource (carry d s))
  reopenCarry d s =
    trans (cong (λ y → reopen (y , residual s)) (CarryGroth.faceMediation s))
      (reopenExact (sourceCoordinates (CarryGroth.mediatedStructuredState s)))

  reopenWholeState : (d : Nat) (s : Section) →
    sourceState (reopen (CarryDepth.nextDepthCell (carry d s) , residual s)) ≡
      CarryDepth.retainedSource (carry d s)
  reopenWholeState d s =
    trans (cong sourceState (reopenCarry d s))
      (stateReadback (CarryDepth.retainedSource (carry d s)))


  -- A selected chain uses the previous output as participant A.
  -- Each next boundary supplies B,C, the three synthesis cells, and
  -- the independent face. These are 16 fresh ternary coordinates.
  -- This is a coordinate chain, not automatic admission at every depth.
  record Fresh16 : Set where
    constructor fresh16
    field
      b c sab sbc sca : C
      face : CarryFace.TriadicFaceRelation

  plug : C × Fresh16 → Source
  plug (a , fresh16 b c sab sbc sca f) =
    CarryCell.structured-boundary-coordinates a b c sab sbc sca , f

  unplug : Source → C × Fresh16
  unplug (CarryCell.structured-boundary-coordinates a b c sab sbc sca , f) =
    a , fresh16 b c sab sbc sca f

  unplugPlug : (p : C × Fresh16) → unplug (plug p) ≡ p
  unplugPlug (a , fresh16 b c sab sbc sca f) = refl

  plugUnplug : (s : Source) → plug (unplug s) ≡ s
  plugUnplug (CarryCell.structured-boundary-coordinates a b c sab sbc sca , f) = refl

  advance : C × Fresh16 → C × Residual16
  advance p = pack (plug p)

  undo : C × Residual16 → C × Fresh16
  undo p = unplug (reopen p)

  undoAdvance : (p : C × Fresh16) → undo (advance p) ≡ p
  undoAdvance p = trans (cong unplug (reopenExact (plug p))) (unplugPlug p)

  advanceUndo : (p : C × Residual16) → advance (undo p) ≡ p
  advanceUndo p = trans (cong pack (plugUnplug (reopen p))) (packExact p)

  run : C → OrdList.List Fresh16 → C × OrdList.List Residual16
  run a OrdList.[] = a , OrdList.[]
  run a (f OrdList.∷ fs) =
    let p = advance (a , f)
        q = run (proj₁ p) fs
    in proj₁ q , (proj₂ p OrdList.∷ proj₂ q)

  rewind : C → OrdList.List Residual16 → C × OrdList.List Fresh16
  rewind y OrdList.[] = y , OrdList.[]
  rewind y (r OrdList.∷ rs) =
    let q = rewind y rs
        p = undo (proj₁ q , r)
    in proj₁ p , (proj₂ p OrdList.∷ proj₂ q)

  runReopens : (a : C) (fs : OrdList.List Fresh16) →
    rewind (proj₁ (run a fs)) (proj₂ (run a fs)) ≡ (a , fs)
  runReopens a OrdList.[] = refl
  runReopens a (f OrdList.∷ fs)
    rewrite runReopens (proj₁ (advance (a , f))) fs
          | undoAdvance (a , f) = refl

  rewindRuns : (y : C) (rs : OrdList.List Residual16) →
    run (proj₁ (rewind y rs)) (proj₂ (rewind y rs)) ≡ (y , rs)
  rewindRuns y OrdList.[] = refl
  rewindRuns y (r OrdList.∷ rs)
    rewrite advanceUndo (proj₁ (rewind y rs) , r)
          | rewindRuns y rs = refl


------------------------------------------------------------------------
-- Johl Brown / DASHI, ChatGPT-assisted. Branching selected carry uses
-- actual shared node identities, not independent copies of histories.
-- Original TypedHyperfabricCore (Duta et al., arXiv:2309.17116
-- calibration) and SelectedMediatedCarryFibre are the owners.
-- This is an incidence/readback theorem, not a universal existence
-- theorem for arbitrary cyclic networks or an external admission rule.
------------------------------------------------------------------------
module BranchingMediatedCarry (Node Gate : Set)
    (aNode bNode cNode abNode bcNode caNode outNode : Gate → Node) where

  module M = SelectedMediatedCarryFibre

  data Port : Set where
    aPort bPort cPort abPort bcPort caPort outputPort : Port

  portNode : Gate → Port → Node
  portNode g aPort = aNode g
  portNode g bPort = bNode g
  portNode g cPort = cNode g
  portNode g abPort = abNode g
  portNode g bcPort = bcNode g
  portNode g caPort = caNode g
  portNode g outputPort = outNode g

  readPort : Port → M.Source → M.C
  readPort aPort s = CarryCell.cellA (proj₁ s)
  readPort bPort s = CarryCell.cellB (proj₁ s)
  readPort cPort s = CarryCell.cellC (proj₁ s)
  readPort abPort s = CarryCell.cellSAB (proj₁ s)
  readPort bcPort s = CarryCell.cellSBC (proj₁ s)
  readPort caPort s = CarryCell.cellSCA (proj₁ s)
  readPort outputPort s = M.project s

  data Vertex : Set where
    cell : Node → Vertex
    gate : Gate → Vertex

  stalk : Vertex → Set
  stalk (cell _) = M.C
  stalk (gate _) = M.Source

  data Incidence : Vertex → Node → Set where
    atCell : (n : Node) → Incidence (cell n) n
    atPort : (g : Gate) (p : Port) →
      Incidence (gate g) (portNode g p)

  restrict : ∀ {v n} → Incidence v n → stalk v → M.C
  restrict (atCell n) x = x
  restrict (atPort g p) s = readPort p s

  fabric : H.TypedHyperfabric Vertex Node
  fabric = record
    { vertexStalk = stalk
    ; edgeStalk = λ _ → M.C
    ; incidence = Incidence
    ; restrict = restrict
    ; edgeProvenance = λ _ → "shared indexed cell, not a copied path" ∷ []
    ; edgeSalience = λ _ → 1
    ; fabricLabel = "selected mediated carry on shared cell incidence" }

  Section : Set₁
  Section = H.GlobalSection fabric

  cellAt : Section → Node → M.C
  cellAt s n = H.vertexValue s (cell n)

  sourceAt : Section → Gate → M.Source
  sourceAt s g = H.vertexValue s (gate g)

  portAgreement : (s : Section) (g : Gate) (p : Port) →
    readPort p (sourceAt s g) ≡ cellAt s (portNode g p)
  portAgreement s g p =
    trans (H.compatible s (atPort g p))
      (sym (H.compatible s (atCell (portNode g p))))

  sharedPortAgreement : (s : Section) (g h : Gate) (p q : Port) →
    portNode g p ≡ portNode h q →
    readPort p (sourceAt s g) ≡ readPort q (sourceAt s h)
  sharedPortAgreement s g h p q eq =
    trans (portAgreement s g p)
      (trans (cong (cellAt s) eq) (sym (portAgreement s h q)))

  -- Every incident gate sees the same shared cell. A consumer may
  -- reopen the whole original local source using its actual residual.
  gateReopens : (s : Section) (g : Gate) →
    M.reopen (cellAt s (outNode g) ,
      proj₂ (M.pack (sourceAt s g))) ≡ sourceAt s g
  gateReopens s g =
    trans (cong (λ y → M.reopen (y , proj₂ (M.pack (sourceAt s g))))
      (sym (portAgreement s g outputPort)))
      (M.reopenExact (sourceAt s g))

  -- The numerical coordinate law cannot produce an authority receipt.
  -- An admitted network retains the actual external obligations on
  -- the SAME original gate sources of the compatible section.
  record AdmittedNetwork
      (Allowed : (g : Gate) → M.Source → Set) : Set₁ where
    field
      section : Section
      allowedAt : (g : Gate) → Allowed g (sourceAt section g)


------------------------------------------------------------------------
-- 3-6-9 spiral: the source stage graph owns structural edges; actual
-- admission is supplied on the SAME fine states. A macro is a dependent
-- composition of three receipts, not a new bypass edge. The 4-beat
-- temporal quotient is separately non-equivariant at overflow.
------------------------------------------------------------------------

module StageSpiralBidi
    (Fibre : Stage012.StageAtlasZeroToTwelve → Set)
    (Admits : ∀ {s t} → StageEdges.GuardedStage012Edge s t →
      Fibre s → Fibre t → Set) where

  State : Set
  State = Σ Stage012.StageAtlasZeroToTwelve Fibre

  data Action : Set where
    edgeAction : ∀ {s t} → StageEdges.GuardedStage012Edge s t → Action

  beforeStage : Action → Stage012.StageAtlasZeroToTwelve
  beforeStage (edgeAction {s = s} e) = s

  Actual : State → Action → State → Set
  Actual before (edgeAction {s = s} {t = t} e) after =
    Σ (Fibre s) (λ x → Σ (Fibre t) (λ y →
      (before ≡ (s , x)) × ((after ≡ (t , y)) × Admits e x y)))

  system : PromotionDependency.DependentActionSystem State Action
  system = record
    { Precondition = λ x a → proj₁ x ≡ beforeStage a
    ; Postcondition = Actual
    ; actionLabel = λ _ → "original stage edge with supplied fine admission" }

  witness : ∀ {s t} (e : StageEdges.GuardedStage012Edge s t)
    (x : Fibre s) (y : Fibre t) → Admits e x y →
    PromotionDependency.AdmissibleAction system (s , x) (edgeAction e)
  witness {s} {t} e x y ok = record
    { precondition = refl
    ; after = t , y
    ; postcondition = x , (y , (refl , (refl , ok)))
    ; dependencyReceipt = "indexed source, target and actual admission retained" }

  -- These are the two BIDI seam variables: the actual reached states,
  -- not just their stage labels or a coarse phase.
  Requirements : State → Action → Action → Action → State → Set
  Requirements x a b c z =
    Σ (PromotionDependency.AdmissibleAction system x a) (λ p →
      Σ (PromotionDependency.AdmissibleAction system
        (PromotionDependency.after p) b) (λ q →
      Σ (PromotionDependency.AdmissibleAction system
        (PromotionDependency.after q) c) (λ r →
          PromotionDependency.after r ≡ z)))

  Macro : State → Action → Action → Action → State → Set
  Macro x a b c z = PromotionReach.Executes system
    (a OrdList.∷ b OrdList.∷ c OrdList.∷ OrdList.[]) x z

  forward : ∀ {x a b c z} → Requirements x a b c z → Macro x a b c z
  forward (p , (q , (r , refl))) =
    PromotionReach.executesCons p (PromotionReach.executesCons q
      (PromotionReach.executesCons r PromotionReach.executesNil))

  backward : ∀ {x a b c z} → Macro x a b c z → Requirements x a b c z
  backward (PromotionReach.executesCons p (PromotionReach.executesCons q
    (PromotionReach.executesCons r PromotionReach.executesNil))) =
    p , (q , (r , refl))

  backwardForward : ∀ {x a b c z} (w : Requirements x a b c z) →
    backward (forward w) ≡ w
  backwardForward (p , (q , (r , refl))) = refl

  forwardBackward : ∀ {x a b c z} (w : Macro x a b c z) →
    forward (backward w) ≡ w
  forwardBackward (PromotionReach.executesCons p (PromotionReach.executesCons q
    (PromotionReach.executesCons r PromotionReach.executesNil))) = refl

  threeToSix : State → State → Set
  threeToSix x y = Macro x
    (edgeAction StageEdges.exposeCounterframe)
    (edgeAction StageEdges.preserveTetralemma)
    (edgeAction StageEdges.branchAfterDecision) y

  sixToNine : State → State → Set
  sixToNine x y = Macro x
    (edgeAction StageEdges.inspectSheetExchange)
    (edgeAction StageEdges.isolateResidual)
    (edgeAction StageEdges.retainResidualInSynthesis) y

  sevenToTen : State → State → Set
  sevenToTen x y = Macro x
    (edgeAction StageEdges.isolateResidual)
    (edgeAction StageEdges.retainResidualInSynthesis)
    (edgeAction StageEdges.admitExternalCoordinate) y

  threeToNineRequirements : State → State → Set
  threeToNineRequirements x z = Σ State (λ y →
    threeToSix x y × sixToNine y z)

  threeToNine : State → State → Set
  threeToNine x z = PromotionReach.Executes system
    (edgeAction StageEdges.exposeCounterframe OrdList.∷
     edgeAction StageEdges.preserveTetralemma OrdList.∷
     edgeAction StageEdges.branchAfterDecision OrdList.∷
     edgeAction StageEdges.inspectSheetExchange OrdList.∷
     edgeAction StageEdges.isolateResidual OrdList.∷
     edgeAction StageEdges.retainResidualInSynthesis OrdList.∷ OrdList.[]) x z

  compose369 : ∀ {x z} → threeToNineRequirements x z → threeToNine x z
  compose369 (y , (PromotionReach.executesCons p
    (PromotionReach.executesCons q
      (PromotionReach.executesCons r PromotionReach.executesNil)) , suffix)) =
    PromotionReach.executesCons p (PromotionReach.executesCons q
      (PromotionReach.executesCons r suffix))

  reopen369 : ∀ {x z} → threeToNine x z → threeToNineRequirements x z
  reopen369 (PromotionReach.executesCons p (PromotionReach.executesCons q
    (PromotionReach.executesCons r suffix))) =
    PromotionDependency.after r ,
      (PromotionReach.executesCons p (PromotionReach.executesCons q
        (PromotionReach.executesCons r PromotionReach.executesNil)) , suffix)

  reopenCompose369 : ∀ {x z} (w : threeToNineRequirements x z) →
    reopen369 (compose369 w) ≡ w
  reopenCompose369 (y , (PromotionReach.executesCons p
    (PromotionReach.executesCons q
      (PromotionReach.executesCons r PromotionReach.executesNil)) , suffix)) = refl

  composeReopen369 : ∀ {x z} (w : threeToNine x z) →
    compose369 (reopen369 w) ≡ w
  composeReopen369 (PromotionReach.executesCons p (PromotionReach.executesCons q
    (PromotionReach.executesCons r suffix))) = refl

  -- No identification of same stage with same fine state: a closed
  -- execution must return to the actual original state.
  ClosedExecution : OrdList.List Action → State → Set
  ClosedExecution actions x = PromotionReach.Executes system actions x x


------------------------------------------------------------------------
-- Selected source-specific 8..12 weld. Original repair permission and
-- valuation/learning/authority policy must be supplied. No numeral,
-- Bool field or existence of a coordinate creates those witnesses.
------------------------------------------------------------------------
import DASHI.Foundations.MarkedUnitExtensionCore as StageMark
import DASHI.Biology.IndexedJExternalGluingExact as StageJ
import DASHI.Foundations.RelationalStageTwelveSiteExact as StageCover
import DASHI.Foundations.StageTwelveGrothendieckRelationHyperformExact as StageRelation

module StageAdmissionWeld
    (Repair : StageCover.TriadicLocals CarryCell.CellDialectic →
      StageCover.TriadicLocals CarryCell.CellDialectic → Set) where

  Locals : Set
  Locals = StageCover.TriadicLocals CarryCell.CellDialectic

  Eight : Set
  Eight = Locals × CarryFace.TriadicFaceRelation

  record Nine : Set where
    field
      old8 : Eight
      repaired : Locals
      repairReceipt : Repair (proj₁ old8) repaired
      compatible : StageCover.CompatibleOnTriadicCover
        CarryGroth.cellOverlapSystem repaired
      output : SelectedMediatedCarryFibre.C
      mediation : SelectedMediatedCarryFibre.law
        (CarryGroth.glueStructured repaired compatible) (proj₂ old8) output

  section : Nine → SelectedMediatedCarryFibre.Section
  section n = CarryGroth.grothendieck-face-mediated-section
    (Nine.repaired n) (Nine.compatible n) (proj₂ (Nine.old8 n))
    (Nine.output n) (Nine.mediation n)

  carriedSourceReopens : (d : Nat) (n : Nine) →
    SelectedMediatedCarryFibre.sourceState
      (SelectedMediatedCarryFibre.reopen
        (CarryDepth.nextDepthCell
          (SelectedMediatedCarryFibre.carry d (section n)) ,
         SelectedMediatedCarryFibre.residual (section n)))
      ≡ CarryDepth.retainedSource
        (SelectedMediatedCarryFibre.carry d (section n))
  carriedSourceReopens d n =
    SelectedMediatedCarryFibre.reopenWholeState d (section n)

  record Ten : Set where
    field
      old9 : Nine
      external : StageJ.JRepresentation
      transported : external ≡ StageJ.transportedTen
      mark : StageMark.MarkedUnitExtension
      externalOrigin : StageMark.unitOrigin mark ≡ StageMark.freshExternalUnit
      fromNine : StageMark.carrierMeasure mark ≡ 9
      toTen : StageMark.extendedMeasure mark ≡ 10

  record Eleven : Set where
    field
      old10 : Ten
      joined : StageJ.JoinedCoordinate
      sameGuest : StageJ.externalCoordinate joined ≡ Ten.external old10
      localOne : StageJ.intrinsicCoordinate joined ≡ StageJ.r1
      mark : StageMark.MarkedUnitExtension
      fromTen : StageMark.carrierMeasure mark ≡ 10
      toEleven : StageMark.extendedMeasure mark ≡ 11

  record Twelve : Set where
    field
      old11 : Eleven
      nextLocals : Locals
      compatible : StageCover.CompatibleOnTriadicCover
        CarryGroth.cellOverlapSystem nextLocals
      carriedParticipant : CarryCell.leftCell (StageCover.localAB nextLocals)
        ≡ Nine.output (Ten.old9 (Eleven.old10 old11))
      relationAnchor : StageRelation.StageRelation144

  opened : Twelve → StageCover.StageTwelveAnchoredGlobal
    CarryCell.CompatibleThreeCellTrialecticBoundary
  opened t = Twelve.relationAnchor t ,
    CarryGroth.glueStructured (Twelve.nextLocals t) (Twelve.compatible t)

  readAB : (t : Twelve) →
    CarryCell.edgeAB (proj₂ (opened t)) ≡ StageCover.localAB (Twelve.nextLocals t)
  readAB t = CarryGroth.glueStructuredRestrictsAB
    (Twelve.nextLocals t) (Twelve.compatible t)

  readBC : (t : Twelve) →
    CarryCell.edgeBC (proj₂ (opened t)) ≡ StageCover.localBC (Twelve.nextLocals t)
  readBC t = CarryGroth.glueStructuredRestrictsBC
    (Twelve.nextLocals t) (Twelve.compatible t)

  readCA : (t : Twelve) →
    CarryCell.edgeCA (proj₂ (opened t)) ≡ StageCover.localCA (Twelve.nextLocals t)
  readCA t = CarryGroth.glueStructuredRestrictsCA
    (Twelve.nextLocals t) (Twelve.compatible t)

  readCarriedParticipant : (t : Twelve) →
    CarryCell.leftCell (CarryCell.edgeAB (proj₂ (opened t)))
      ≡ Nine.output (Ten.old9 (Eleven.old10 (Twelve.old11 t)))
  readCarriedParticipant t =
    trans (cong CarryCell.leftCell (readAB t)) (Twelve.carriedParticipant t)

  originalEight : Twelve → Eight
  originalEight t = Nine.old8 (Ten.old9 (Eleven.old10 (Twelve.old11 t)))

  Fibre : Stage012.StageAtlasZeroToTwelve → Set
  Fibre Stage012.stage-8 = Eight
  Fibre Stage012.stage-9 = Nine
  Fibre Stage012.stage-10 = Ten
  Fibre Stage012.stage-11 = Eleven
  Fibre Stage012.stage-12 = Twelve
  Fibre _ = ⊤

  -- Explicit domain-specific proofs still needed for the particular
  -- selected edge. These may be valuation, learning, memory or permission
  -- witnesses. A geometric join is not a proof of any of those policies.
  module WithEvidence
      (E89 : Eight → Nine → Set)
      (E910 : Nine → Ten → Set)
      (E1011 : Ten → Eleven → Set)
      (E1112 : Eleven → Twelve → Set) where

    Admits : ∀ {s t} → StageEdges.GuardedStage012Edge s t →
      Fibre s → Fibre t → Set
    Admits StageEdges.retainResidualInSynthesis x y =
      (Nine.old8 y ≡ x) × E89 x y
    Admits StageEdges.admitExternalCoordinate x y =
      (Ten.old9 y ≡ x) × E910 x y
    Admits StageEdges.addFreshLocalUnit x y =
      (Eleven.old10 y ≡ x) × E1011 x y
    Admits StageEdges.openCrossScaleRelation x y =
      (Twelve.old11 y ≡ x) × E1112 x y
    Admits _ _ _ = ⊥

    module Spiral = StageSpiralBidi Fibre Admits

    -- Backward requirements of the actual supplied terminal section.
    -- All intermediate states are re-opened from its retained payloads.
    Requirements : Twelve → Set
    Requirements t =
      E89 (originalEight t) (Ten.old9 (Eleven.old10 (Twelve.old11 t))) ×
      (E910 (Ten.old9 (Eleven.old10 (Twelve.old11 t))) (Eleven.old10 (Twelve.old11 t)) ×
      (E1011 (Eleven.old10 (Twelve.old11 t)) (Twelve.old11 t) ×
       E1112 (Twelve.old11 t) t))

    Route : Twelve → Set
    Route t = PromotionReach.Executes Spiral.system
      (Spiral.edgeAction StageEdges.retainResidualInSynthesis OrdList.∷
       Spiral.edgeAction StageEdges.admitExternalCoordinate OrdList.∷
       Spiral.edgeAction StageEdges.addFreshLocalUnit OrdList.∷
       Spiral.edgeAction StageEdges.openCrossScaleRelation OrdList.∷ OrdList.[])
      (Stage012.stage-8 , originalEight t) (Stage012.stage-12 , t)

    forward : (t : Twelve) → Requirements t → Route t
    forward t (p , (q , (r , s))) =
      PromotionReach.executesCons
        (Spiral.witness StageEdges.retainResidualInSynthesis
          (originalEight t) (Ten.old9 (Eleven.old10 (Twelve.old11 t))) (refl , p))
        (PromotionReach.executesCons
          (Spiral.witness StageEdges.admitExternalCoordinate
            (Ten.old9 (Eleven.old10 (Twelve.old11 t))) (Eleven.old10 (Twelve.old11 t)) (refl , q))
          (PromotionReach.executesCons
            (Spiral.witness StageEdges.addFreshLocalUnit
              (Eleven.old10 (Twelve.old11 t)) (Twelve.old11 t) (refl , r))
            (PromotionReach.executesCons
              (Spiral.witness StageEdges.openCrossScaleRelation (Twelve.old11 t) t (refl , s))
              PromotionReach.executesNil)))


    move : ∀ {A : Set} (P : A → Set) {x y : A} →
      x ≡ y → P x → P y
    move P refl p = p

    back89 : ∀ {before} (y : Nine) →
      Spiral.Actual before (Spiral.edgeAction StageEdges.retainResidualInSynthesis)
        (Stage012.stage-9 , y) →
      (before ≡ (Stage012.stage-8 , Nine.old8 y)) × E89 (Nine.old8 y) y
    back89 y (x , (z , (p , (refl , (refl , e))))) = p , e

    back910 : ∀ {before} (y : Ten) →
      Spiral.Actual before (Spiral.edgeAction StageEdges.admitExternalCoordinate)
        (Stage012.stage-10 , y) →
      (before ≡ (Stage012.stage-9 , Ten.old9 y)) × E910 (Ten.old9 y) y
    back910 y (x , (z , (p , (refl , (refl , e))))) = p , e

    back1011 : ∀ {before} (y : Eleven) →
      Spiral.Actual before (Spiral.edgeAction StageEdges.addFreshLocalUnit)
        (Stage012.stage-11 , y) →
      (before ≡ (Stage012.stage-10 , Eleven.old10 y)) × E1011 (Eleven.old10 y) y
    back1011 y (x , (z , (p , (refl , (refl , e))))) = p , e

    back1112 : ∀ {before} (y : Twelve) →
      Spiral.Actual before (Spiral.edgeAction StageEdges.openCrossScaleRelation)
        (Stage012.stage-12 , y) →
      (before ≡ (Stage012.stage-11 , Twelve.old11 y)) × E1112 (Twelve.old11 y) y
    back1112 y (x , (z , (p , (refl , (refl , e))))) = p , e

    -- Backward acquisition uses the target-retained predecessor equality
    -- to transport the actual preceding receipt, not its stage number.
    backward : (t : Twelve) → Route t → Requirements t
    backward t (PromotionReach.executesCons p
      (PromotionReach.executesCons q
        (PromotionReach.executesCons r
          (PromotionReach.executesCons s PromotionReach.executesNil)))) =
      let
        d = back1112 t (PromotionDependency.postcondition s)
        c = back1011 (Twelve.old11 t)
          (move (Spiral.Actual (PromotionDependency.after q)
            (Spiral.edgeAction StageEdges.addFreshLocalUnit))
            (proj₁ d) (PromotionDependency.postcondition r))
        b = back910 (Eleven.old10 (Twelve.old11 t))
          (move (Spiral.Actual (PromotionDependency.after p)
            (Spiral.edgeAction StageEdges.admitExternalCoordinate))
            (proj₁ c) (PromotionDependency.postcondition q))
        a = back89 (Ten.old9 (Eleven.old10 (Twelve.old11 t)))
          (move (Spiral.Actual (Stage012.stage-8 , originalEight t)
            (Spiral.edgeAction StageEdges.retainResidualInSynthesis))
            (proj₁ b) (PromotionDependency.postcondition p))
      in proj₂ a , (proj₂ b , (proj₂ c , proj₂ d))

    backwardForward : (t : Twelve) (w : Requirements t) →
      backward t (forward t w) ≡ w
    backwardForward t (p , (q , (r , s))) = refl
