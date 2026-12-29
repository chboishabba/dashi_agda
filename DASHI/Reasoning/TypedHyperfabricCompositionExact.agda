module DASHI.Reasoning.TypedHyperfabricCompositionExact where

open import DASHI.Core.Prelude
import DASHI.Reasoning.TypedHyperfabricCore as H

-- JMD / DASHI: composition of independently owned typed hyperfabrics.
-- Reuses the incidence/stalk/restriction pattern of TypedHyperfabricCore,
-- which cites Duta, Cassarà, Silvestri, Liò, Sheaf Hypergraph Networks,
-- DOI 10.48550/arXiv.2309.17116. No learning/physical authority imported.
-- Ports are additional hyperedges, not identification of source vertices.

module Composition {VL EL VR ER P : Set}
  (L : H.TypedHyperfabric VL EL)
  (R : H.TypedHyperfabric VR ER) where

  record Ports : Set₁ where
    field
      portStalk : P → Set
      leftInc : VL → P → Set
      rightInc : VR → P → Set
      leftRestrict : ∀ {v p} → leftInc v p →
        H.vertexStalk L v → portStalk p
      rightRestrict : ∀ {v p} → rightInc v p →
        H.vertexStalk R v → portStalk p
      provenance : P → List String
      salience : P → Nat

  open Ports

  module WithPorts (C : Ports) where

    V : Set
    V = VL ⊎ VR

    E : Set
    E = EL ⊎ (ER ⊎ P)

    data Inc : V → E → Set where
      leftInternal : ∀ {v e} → H.incidence L v e →
        Inc (inj₁ v) (inj₁ e)
      rightInternal : ∀ {v e} → H.incidence R v e →
        Inc (inj₂ v) (inj₂ (inj₁ e))
      leftPort : ∀ {v p} → leftInc C v p →
        Inc (inj₁ v) (inj₂ (inj₂ p))
      rightPort : ∀ {v p} → rightInc C v p →
        Inc (inj₂ v) (inj₂ (inj₂ p))

    vStalk : V → Set
    vStalk (inj₁ v) = H.vertexStalk L v
    vStalk (inj₂ v) = H.vertexStalk R v

    eStalk : E → Set
    eStalk (inj₁ e) = H.edgeStalk L e
    eStalk (inj₂ (inj₁ e)) = H.edgeStalk R e
    eStalk (inj₂ (inj₂ p)) = portStalk C p

    restriction : ∀ {v e} → Inc v e → vStalk v → eStalk e
    restriction (leftInternal i) = H.restrict L i
    restriction (rightInternal i) = H.restrict R i
    restriction (leftPort i) = leftRestrict C i
    restriction (rightPort i) = rightRestrict C i

    joined : H.TypedHyperfabric V E
    joined = record
      { vertexStalk = vStalk
      ; edgeStalk = eStalk
      ; incidence = Inc
      ; restrict = restriction
      ; edgeProvenance = λ
          { (inj₁ e) → H.edgeProvenance L e
          ; (inj₂ (inj₁ e)) → H.edgeProvenance R e
          ; (inj₂ (inj₂ p)) → provenance C p }
      ; edgeSalience = λ
          { (inj₁ e) → H.edgeSalience L e
          ; (inj₂ (inj₁ e)) → H.edgeSalience R e
          ; (inj₂ (inj₂ p)) → salience C p }
      ; fabricLabel = "typed hyperfabric composition"
      }

    record CoupledSections : Set₁ where
      field
        leftSection : H.GlobalSection L
        rightSection : H.GlobalSection R
        portValue : (p : P) → portStalk C p
        leftAgrees : ∀ {v p} (i : leftInc C v p) →
          leftRestrict C i (H.vertexValue leftSection v) ≡ portValue p
        rightAgrees : ∀ {v p} (i : rightInc C v p) →
          rightRestrict C i (H.vertexValue rightSection v) ≡ portValue p

    open CoupledSections

    assemble : CoupledSections → H.GlobalSection joined
    assemble s = record
      { vertexValue = λ
          { (inj₁ v) → H.vertexValue (leftSection s) v
          ; (inj₂ v) → H.vertexValue (rightSection s) v }
      ; edgeValue = λ
          { (inj₁ e) → H.edgeValue (leftSection s) e
          ; (inj₂ (inj₁ e)) → H.edgeValue (rightSection s) e
          ; (inj₂ (inj₂ p)) → portValue s p }
      ; compatible = λ
          { (leftInternal i) → H.compatible (leftSection s) i
          ; (rightInternal i) → H.compatible (rightSection s) i
          ; (leftPort i) → leftAgrees s i
          ; (rightPort i) → rightAgrees s i }
      ; sectionReceipt = "internal sections and all port restrictions agree"
      }

    projectLeft : H.GlobalSection joined → H.GlobalSection L
    projectLeft s = record
      { vertexValue = λ v → H.vertexValue s (inj₁ v)
      ; edgeValue = λ e → H.edgeValue s (inj₁ e)
      ; compatible = λ i → H.compatible s (leftInternal i)
      ; sectionReceipt = H.sectionReceipt s
      }

    projectRight : H.GlobalSection joined → H.GlobalSection R
    projectRight s = record
      { vertexValue = λ v → H.vertexValue s (inj₂ v)
      ; edgeValue = λ e → H.edgeValue s (inj₂ (inj₁ e))
      ; compatible = λ i → H.compatible s (rightInternal i)
      ; sectionReceipt = H.sectionReceipt s
      }

    separate : H.GlobalSection joined → CoupledSections
    separate s = record
      { leftSection = projectLeft s
      ; rightSection = projectRight s
      ; portValue = λ p → H.edgeValue s (inj₂ (inj₂ p))
      ; leftAgrees = λ i → H.compatible s (leftPort i)
      ; rightAgrees = λ i → H.compatible s (rightPort i)
      }

    vertexRoundTrip : (s : H.GlobalSection joined) (v : V) →
      H.vertexValue (assemble (separate s)) v ≡ H.vertexValue s v
    vertexRoundTrip s (inj₁ v) = refl
    vertexRoundTrip s (inj₂ v) = refl

    edgeRoundTrip : (s : H.GlobalSection joined) (e : E) →
      H.edgeValue (assemble (separate s)) e ≡ H.edgeValue s e
    edgeRoundTrip s (inj₁ e) = refl
    edgeRoundTrip s (inj₂ (inj₁ e)) = refl
    edgeRoundTrip s (inj₂ (inj₂ p)) = refl

    portConflict : (s : CoupledSections) →
      ∀ {v w p} (i : leftInc C v p) (j : rightInc C w p) →
      (leftRestrict C i (H.vertexValue (leftSection s) v) ≡
       rightRestrict C j (H.vertexValue (rightSection s) w) → ⊥) → ⊥
    portConflict s i j unequal =
      unequal (trans (leftAgrees s i) (sym (rightAgrees s j)))

-- The construction is binary and iteratable; no assertion of arbitrary
-- physical solvability, existence of port incidences, or unique sections.
-- Each application must supply its actual typed interfaces and witnesses.
