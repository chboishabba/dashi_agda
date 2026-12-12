module DASHI.Geometry.SeaMeInItDomainHyperfabricExact where

open import DASHI.Core.Prelude
import DASHI.Reasoning.TypedHyperfabricCore as H
import DASHI.Reasoning.TypedHyperfabricCompositionExact as C

-- JMD / DASHI. Independent internal hypergraphs are retained. Site and
-- History must be the actual persistent body and admitted history indices;
-- history includes pose/time when needed. Reference and Kinematic payloads
-- are typed by their site, not by interchangeable unindexed tags.
module Personal
  {Site History BodyEdge MotionEdge DemandEdge : Set}
  (Body : H.TypedHyperfabric Site BodyEdge)
  (Motion : H.TypedHyperfabric (Site × History) MotionEdge)
  (Demand : H.TypedHyperfabric (Site × History) DemandEdge)
  (Reference : Site → Set)
  (Kinematic : Site × History → Set)
  (bodyReference : (x : Site) → H.vertexStalk Body x → Reference x)
  (motionReference : (i : Site × History) →
    H.vertexStalk Motion i → Reference (proj₁ i))
  (motionKinematics : (i : Site × History) →
    H.vertexStalk Motion i → Kinematic i)
  (demandKinematics : (i : Site × History) →
    H.vertexStalk Demand i → Kinematic i) where

  module BR = C.Composition {P = Site} Body Motion

  referencePorts : BR.Ports
  referencePorts = record
    { portStalk = Reference
    ; leftInc = λ x p → x ≡ p
    ; rightInc = λ i p → proj₁ i ≡ p
    ; leftRestrict = λ {v} eq x → subst Reference eq (bodyReference v x)
    ; rightRestrict = λ {v} eq x → subst Reference eq (motionReference v x)
    ; provenance = λ _ → "persistent body reference" ∷ []
    ; salience = λ _ → 1
    }

  module BM = BR.WithPorts referencePorts

  -- Every body site and every site/history sample has an inhabited port.
  referenceAgreement : (s : H.GlobalSection BM.joined)
    (i : Site × History) →
    bodyReference (proj₁ i) (H.vertexValue (BM.projectLeft s) (proj₁ i)) ≡
    motionReference i (H.vertexValue (BM.projectRight s) i)
  referenceAgreement s i =
    trans (H.compatible s (BM.leftPort {v = proj₁ i} {p = proj₁ i} refl))
          (sym (H.compatible s (BM.rightPort {v = i} {p = proj₁ i} refl)))

  assembleReference : (b : H.GlobalSection Body) →
    (m : H.GlobalSection Motion) →
    ((i : Site × History) →
      bodyReference (proj₁ i) (H.vertexValue b (proj₁ i)) ≡
      motionReference i (H.vertexValue m i)) →
    H.GlobalSection BM.joined
  assembleReference b m agrees = BM.assemble record
    { leftSection = b
    ; rightSection = m
    ; portValue = λ p → bodyReference p (H.vertexValue b p)
    ; leftAgrees = λ { refl → refl }
    ; rightAgrees = λ { {v} refl → sym (agrees v) }
    }

  module MD = C.Composition {P = Site × History} BM.joined Demand

  data MotionInc : BM.V → Site × History → Set where
    atMotion : ∀ {i} → MotionInc (inj₂ i) i

  kinematicPorts : MD.Ports
  kinematicPorts = record
    { portStalk = Kinematic
    ; leftInc = MotionInc
    ; rightInc = λ i j → i ≡ j
    ; leftRestrict = λ { atMotion x → motionKinematics _ x }
    ; rightRestrict = λ {v} eq x → subst Kinematic eq (demandKinematics v x)
    ; provenance = λ _ → "same site and admitted history" ∷ []
    ; salience = λ _ → 1
    }

  module Whole = MD.WithPorts kinematicPorts

  bodySection : H.GlobalSection Whole.joined → H.GlobalSection Body
  bodySection s = BM.projectLeft (Whole.projectLeft s)

  motionSection : H.GlobalSection Whole.joined → H.GlobalSection Motion
  motionSection s = BM.projectRight (Whole.projectLeft s)

  demandSection : H.GlobalSection Whole.joined → H.GlobalSection Demand
  demandSection = Whole.projectRight

  kinematicAgreement : (s : H.GlobalSection Whole.joined)
    (i : Site × History) →
    motionKinematics i (H.vertexValue (motionSection s) i) ≡
    demandKinematics i (H.vertexValue (demandSection s) i)
  kinematicAgreement s i =
    trans (H.compatible s (Whole.leftPort (atMotion {i = i})))
          (sym (H.compatible s (Whole.rightPort {v = i} {p = i} refl)))

  assemblePersonal : (b : H.GlobalSection Body) →
    (m : H.GlobalSection Motion) → (d : H.GlobalSection Demand) →
    ((i : Site × History) →
      bodyReference (proj₁ i) (H.vertexValue b (proj₁ i)) ≡
      motionReference i (H.vertexValue m i)) →
    ((i : Site × History) →
      motionKinematics i (H.vertexValue m i) ≡
      demandKinematics i (H.vertexValue d i)) →
    H.GlobalSection Whole.joined
  assemblePersonal b m d br md = Whole.assemble record
    { leftSection = assembleReference b m br
    ; rightSection = d
    ; portValue = λ i → motionKinematics i (H.vertexValue m i)
    ; leftAgrees = λ { atMotion → refl }
    ; rightAgrees = λ { {v} refl → sym (md v) }
    }

  bodyReadback : (b : H.GlobalSection Body) (m : H.GlobalSection Motion)
    (d : H.GlobalSection Demand)
    (br : (i : Site × History) →
      bodyReference (proj₁ i) (H.vertexValue b (proj₁ i)) ≡
      motionReference i (H.vertexValue m i))
    (md : (i : Site × History) →
      motionKinematics i (H.vertexValue m i) ≡
      demandKinematics i (H.vertexValue d i))
    (x : Site) →
    H.vertexValue (bodySection (assemblePersonal b m d br md)) x ≡
    H.vertexValue b x
  bodyReadback b m d br md x = refl

  -- Demand changes need not redefine the independently owned body.
  -- Reopening preserves the actual component data, not section receipt strings.
  -- No assertion of continuous geometry, physical demand, or solvability.

-- Contact is a relation on DISTINCT identities, not a shared vertex
-- address. A history-specific relation may be many-to-many or empty.
module Contact {Body Cloth History : Set}
  (Touches : Body → Cloth → History → Set) where

  ContactSite : Set
  ContactSite = Σ Body (λ b → Σ Cloth (λ c → Σ History (Touches b c)))

  bodyAt : ContactSite → Body
  bodyAt = proj₁

  clothAt : ContactSite → Cloth
  clothAt p = proj₁ (proj₂ p)

  historyAt : ContactSite → History
  historyAt p = proj₁ (proj₂ (proj₂ p))

  witnessAt : (p : ContactSite) → Touches (bodyAt p) (clothAt p) (historyAt p)
  witnessAt p = proj₂ (proj₂ (proj₂ p))

  -- Independent body and cloth payloads remain available at every contact.
  data ContactRole : Set where
    bodySide clothSide : ContactRole

  contactPayload : (Body → Set) → (Cloth → Set) → ContactSite → ContactRole → Set
  contactPayload B G p bodySide = B (bodyAt p)
  contactPayload B G p clothSide = G (clothAt p)
