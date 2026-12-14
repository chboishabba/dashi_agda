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
