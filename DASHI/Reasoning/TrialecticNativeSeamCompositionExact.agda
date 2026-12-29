module DASHI.Reasoning.TrialecticNativeSeamCompositionExact where

------------------------------------------------------------------------
-- Johl Brown / DASHI, ChatGPT-assisted. Native same-object weld.
-- Existing reflection, XY/Z, attached-cell and pants owners are unchanged.
-- TypedHyperfabricCore source calibration: Duta, Cassarà, Silvestri,
-- Liò, Sheaf Hypergraph Networks, DOI 10.48550/arXiv.2309.17116.
-- This is a finite typed incidence construction, not a smooth cobordism
-- theorem, empirical relationship model, or domain authority receipt.
------------------------------------------------------------------------

open import DASHI.Core.Prelude using
  (_×_; _,_; proj₁; proj₂; []; _∷_; _≡_; refl; sym; trans; cong)
import DASHI.Reasoning.TypedHyperfabricCore as H
import DASHI.Reasoning.TypedHyperfabricPantsGluingBridgeExact as Glue
import DASHI.Reasoning.RelationalBranchCobordismGeometry as Pants
import DASHI.Reasoning.TrialecticReflectionSynthesisTransportExact as Step
import DASHI.Reasoning.TrialecticKernel5ReflectionCodecExact as R
import DASHI.Reasoning.Trialectic369DyadicLocalComplementFactorizationExact as L
import DASHI.Reasoning.DialecticXYInteractionZTransportExact as XY
import DASHI.Reasoning.TrialecticAttachedTwoCellExact as Cell
import DASHI.Reasoning.TrialecticProductiveJoinDescentExact as Trial
import DASHI.Codec.TriadicPAdicCodec as K

-- One incidence owner for both existing face carriers, without copying them.
module WithFace (Face : Set) where

  Source : Set
  Source = L.Kernel5 × Face

  Trace : Set
  Trace = L.Kernel5 × K.Kernel 3

  Payload : Set
  Payload = Trace × Face

  advance : XY.DialecticInteractionRule → Source → Payload
  advance rule (k , face) = Step.stepWithTrace rule k , face

  reopen : Payload → Source
  reopen (tr , face) = Step.reopen tr , face

  advanceReopens : (rule : XY.DialecticInteractionRule) (src : Source) →
    reopen (advance rule src) ≡ src
  advanceReopens rule (k , face) = cong (λ x → x , face) (Step.reopenExact rule k)

  data Vertex : Set where input junction output : Vertex
  data Edge : Set where outgoing incoming : Edge
  data Incidence : Vertex → Edge → Set where
    inputOut : Incidence input outgoing
    joinOut : Incidence junction outgoing
    joinIn : Incidence junction incoming
    outputIn : Incidence output incoming

  stalk : Vertex → Set
  stalk input = Source
  stalk junction = Payload
  stalk output = Payload

  -- All incidences carry the ACTUAL typed transition payload. The
  -- source restriction is the existing transition, not a constant map.
  fabric : XY.DialecticInteractionRule → H.TypedHyperfabric Vertex Edge
  fabric rule = record
    { vertexStalk = stalk
    ; edgeStalk = λ _ → Payload
    ; incidence = Incidence
    ; restrict = λ
      { inputOut x → advance rule x
      ; joinOut x → x
      ; joinIn x → x
      ; outputIn x → x }
    ; edgeProvenance = λ
      { outgoing → "native synthesis with original trace and attached face" ∷ []
      ; incoming → "same retained seam payload" ∷ [] }
    ; edgeSalience = λ _ → 1
    ; fabricLabel = "native same-object synthesis seam"
    }

  section : (rule : XY.DialecticInteractionRule) → Source → H.GlobalSection (fabric rule)
  section rule src = record
    { vertexValue = λ { input → src ; junction → advance rule src ; output → advance rule src }
    ; edgeValue = λ _ → advance rule src
    ; compatible = λ { inputOut → refl ; joinOut → refl ; joinIn → refl ; outputIn → refl }
    ; sectionReceipt = "one native transition, one incidence-checked payload"
    }

  -- Conversely, every compatible section, not just our constructor,
  -- must carry the same output on both sides of the seam.
  seamEquality : ∀ {rule} (s : H.GlobalSection (fabric rule)) →
    H.edgeValue s outgoing ≡ H.edgeValue s incoming
  seamEquality s = trans (sym (H.compatible s joinOut)) (H.compatible s joinIn)

  forcedOutput : ∀ {rule} (s : H.GlobalSection (fabric rule)) →
    advance rule (H.vertexValue s input) ≡ H.vertexValue s output
  forcedOutput s =
    trans (H.compatible s inputOut)
      (trans (seamEquality s) (sym (H.compatible s outputIn)))

  sourceReopens : ∀ {rule} (s : H.GlobalSection (fabric rule)) →
    reopen (H.vertexValue s output) ≡ H.vertexValue s input
  sourceReopens {rule} s =
    trans (cong reopen (sym (forcedOutput s))) (advanceReopens rule (H.vertexValue s input))

  -- The full original attached two-cell is retained, not a face guessed
  -- from an edge marginal or from the selected Z interaction role.
  faceRetained : ∀ {rule} (s : H.GlobalSection (fabric rule)) →
    proj₂ (H.vertexValue s output) ≡ proj₂ (H.vertexValue s input)
  faceRetained s = cong proj₂ (sym (forcedOutput s))

  directedRetained : ∀ {rule} (s : H.GlobalSection (fabric rule)) →
    R.ReflectionChart.residual (R.encode (proj₁ (proj₁ (H.vertexValue s output)))) ≡
    R.ReflectionChart.residual (R.encode (proj₁ (H.vertexValue s input)))
  directedRetained {rule} s =
    trans (cong (λ p → R.ReflectionChart.residual (R.encode (proj₁ (proj₁ p))))
      (sym (forcedOutput s)))
      (trans (cong R.ReflectionChart.residual (Step.ruleCommutes rule (proj₁ (H.vertexValue s input))))
        (Step.ruleKeepsDirected rule (R.encode (proj₁ (H.vertexValue s input)))))

  interfaceFromEquality : ∀ {a b : Pants.BranchChannel} → a ≡ b → Pants.InterfaceMatch a b
  interfaceFromEquality refl = Pants.interfaceMatch refl refl refl refl refl

  -- A domain projection is supplied explicitly. Its five-coordinate
  -- match follows from actual incidence equality, NOT an unrelated
  -- prepackaged match. Payload equality remains stronger than channel
  -- equality even when the domain projection forgets information.
  glueSection : ∀ {rule} (s : H.GlobalSection (fabric rule)) →
    (channel : Payload → Pants.BranchChannel) → Glue.HyperfabricPantsGluing s
  glueSection s channel = record
    { leftEdge = outgoing
    ; rightEdge = incoming
    ; realizeChannel = λ _ → channel
    ; seamInterface = interfaceFromEquality (cong channel (seamEquality s))
    ; gluingReceipt = "five-coordinate interface derived from common native payload"
    }

  -- Domain-specific relevance is paid on that same projection: if a
  -- declared query cannot reopen through its channel, do not promote
  -- the channel to a sufficient interface for that query.
  record ChannelRead (Query : Set) (query : Payload → Query)
      (channel : Payload → Pants.BranchChannel) : Set where
    field
      read : Pants.BranchChannel → Query
      exact : (p : Payload) → read (channel p) ≡ query p

  -- A source admission cannot be produced by the compatible section.
  -- The allowed rule and attached face must be justified externally to
  -- the synthetic incidence construction.
  module Admitted (Allowed : XY.DialecticInteractionRule → Source → Set) where
    record Realization (rule : XY.DialecticInteractionRule) (src : Source) : Set₁ where
      field
        allowed : Allowed rule src
        nativeSection : H.GlobalSection (fabric rule)
        exactInput : H.vertexValue nativeSection input ≡ src

    realize : (rule : XY.DialecticInteractionRule) (src : Source) →
      Allowed rule src → Realization rule src
    realize rule src a = record
      { allowed = a ; nativeSection = section rule src ; exactInput = refl }

    actualOutput : ∀ {rule src} (r : Realization rule src) →
      H.vertexValue (Realization.nativeSection r) output ≡ advance rule src
    actualOutput {rule} r =
      trans (sym (forcedOutput (Realization.nativeSection r)))
        (cong (advance rule) (Realization.exactInput r))


module Attached = WithFace Cell.TrialecticAttachedTwoCell
module Productive (View : Set) = WithFace (Trial.TrialecticDescentState View)
