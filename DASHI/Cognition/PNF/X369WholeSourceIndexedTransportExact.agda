module DASHI.Cognition.PNF.X369WholeSourceIndexedTransportExact where

-- Exact retained source transport, independent semantic context.
-- Original Leech-LILA: Anatolii Kornienko. DASHI extension.
-- Reuse original input-indexed trace semantics. The concrete section
-- must supply a genuine retraction; no reduced-state descent assumed.
-- SLR source and physical/refinement/time indices remain independent.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
import DASHI.Cognition.PNF.X369InputIndexedFutureConsumerExact as Future
import DASHI.Reasoning.TypedHyperfabricCore as HF
import DASHI.Core.CoarseFineRelativeFibreExact as CF
import DASHI.Reasoning.TrialecticAttachedTwoCellExact as Cell
import DASHI.Core.ConsumerDescentMinimalObserverExact as Descent
open import Data.Empty using (⊥)
open import Agda.Builtin.String using (String)

module ExactTransport
  (H C S U O : Set)
  (encode : H → C)
  (decode : C → H)
  (decodeEncode : (h : H) → decode (encode h) ≡ h)
  (step : U → H → H)
  (observe : U → H → O)
  (semanticStep : U → S → S) where

  Joint : Set
  Joint = H × S

  Packet : Set
  Packet = C × S

  pack : Joint → Packet
  pack (h , s) = encode h , s

  reopen : Packet → Joint
  reopen (c , s) = decode c , s

  jointStep : U → Joint → Joint
  jointStep u (h , s) = step u h , semanticStep u s

  jointObserve : U → Joint → O
  jointObserve u (h , s) = observe u h

  packetStep : U → Packet → Packet
  packetStep u p = pack (jointStep u (reopen p))

  packetObserve : U → Packet → O
  packetObserve u p = jointObserve u (reopen p)

  exactJointReopen : (j : Joint) → reopen (pack j) ≡ j
  exactJointReopen (h , s) = Future.cong (λ x → x , s) (decodeEncode h)

  sourceStepSquare : (u : U) (j : Joint) →
    packetStep u (pack j) ≡ pack (jointStep u j)
  sourceStepSquare u j =
    Future.cong (λ x → pack (jointStep u x)) (exactJointReopen j)

  sourceObserveSquare : (u : U) (j : Joint) →
    packetObserve u (pack j) ≡ jointObserve u j
  sourceObserveSquare u j = Future.cong (jointObserve u) (exactJointReopen j)

  jointAdvance : List U → Joint → Joint
  jointAdvance [] j = j
  jointAdvance (u ∷ us) j = jointAdvance us (jointStep u j)

  packetAdvance : List U → Packet → Packet
  packetAdvance [] p = p
  packetAdvance (u ∷ us) p = packetAdvance us (packetStep u p)

  everyPacketEndpoint : (us : List U) (j : Joint) →
    packetAdvance us (pack j) ≡ pack (jointAdvance us j)
  everyPacketEndpoint [] j = refl
  everyPacketEndpoint (u ∷ us) j rewrite sourceStepSquare u j =
    everyPacketEndpoint us (jointStep u j)

  everyOriginalReadout : (us : List U) (j : Joint) →
    Future.trace packetStep packetObserve us (pack j) ≡
    Future.trace jointStep jointObserve us j
  everyOriginalReadout [] j = refl
  everyOriginalReadout (u ∷ us) j
    rewrite sourceObserveSquare u j | sourceStepSquare u j =
      Future.cong (λ tail → jointObserve u j ∷ tail)
        (everyOriginalReadout us (jointStep u j))

  everyNeuralReadout : (us : List U) (h : H) (s : S) →
    Future.trace jointStep jointObserve us (h , s) ≡
    Future.trace step observe us h
  everyNeuralReadout [] h s = refl
  everyNeuralReadout (u ∷ us) h s =
    Future.cong (λ tail → observe u h ∷ tail)
      (everyNeuralReadout us (step u h) (semanticStep u s))

  -- Equal original history does not force equal semantic/index context.
  -- The retained independent index component reopens without coercion.
  independentContextReopens : (h : H) (s : S) →
    proj₂ (reopen (pack (h , s))) ≡ s
  independentContextReopens h s = refl

  equalHistoryDifferentContext : (h : H) (s t : S) →
    proj₁ (reopen (pack (h , s))) ≡ proj₁ (reopen (pack (h , t)))
  equalHistoryDifferentContext h s t = refl

-- This closes the full RETAINED transport given decodeEncode. It does
-- not inhabit the actual SLR semantic readers or the concrete Python
-- codec's Agda retraction. Reduced K+orientation still needs both
-- source squares of X369InputIndexedFutureConsumerExact.


-- Heterogeneous operational stalks, following the guarded transport
-- construction in PR1560; instantiated on the SAME original local
-- neural operator, not an independent machine or semantic observer.
-- Source activation + history are a coupled input, because either
-- can affect orientation, emitted value and next history.
module LocalTransport (A H O S : Set)
  (local : A → H → O × (H × S)) where

  data Port : Set where
    outputPort historyPort orientationPort : Port

  PortValue : Port → Set
  PortValue outputPort = O
  PortValue historyPort = H
  PortValue orientationPort = S

  data Endpoint : Set where
    input : Endpoint
    output : Port → Endpoint

  Stalk : Endpoint → Set
  Stalk input = A × H
  Stalk (output p) = PortValue p

  data Touch : Endpoint → Port → Set where
    sourceTouch : (p : Port) → Touch input p
    targetTouch : (p : Port) → Touch (output p) p

  read : (p : Port) → O × (H × S) → PortValue p
  read outputPort q = proj₁ q
  read historyPort q = proj₁ (proj₂ q)
  read orientationPort q = proj₂ (proj₂ q)

  restrict : ∀ {v p} → Touch v p → Stalk v → PortValue p
  restrict (sourceTouch p) ah = read p (local (proj₁ ah) (proj₂ ah))
  restrict (targetTouch p) x = x

  fabric : HF.TypedHyperfabric Endpoint Port
  fabric = record
    { vertexStalk = Stalk
    ; edgeStalk = PortValue
    ; incidence = Touch
    ; restrict = restrict
    ; edgeProvenance = λ _ → "original local activation/history transport" ∷ []
    ; edgeSalience = λ _ → 1
    ; fabricLabel = "heterogeneous neural local port"
    }

  section : A → H → HF.GlobalSection fabric
  section a h = record
    { vertexValue = λ { input → a , h ; (output p) → read p (local a h) }
    ; edgeValue = λ p → read p (local a h)
    ; compatible = λ { (sourceTouch p) → refl ; (targetTouch p) → refl }
    ; sectionReceipt = "same source local transport, no sign erasure"
    }

  reopenInput : HF.GlobalSection fabric → A × H
  reopenInput q = HF.vertexValue q input

  reopenOutput : HF.GlobalSection fabric → O × (H × S)
  reopenOutput q =
    HF.vertexValue q (output outputPort) ,
    (HF.vertexValue q (output historyPort) ,
     HF.vertexValue q (output orientationPort))

  sectionInputBidi : (a : A) (h : H) → reopenInput (section a h) ≡ (a , h)
  sectionInputBidi a h = refl

  sectionOutputBidi : (a : A) (h : H) → reopenOutput (section a h) ≡ local a h
  sectionOutputBidi a h with local a h
  ... | o , (h' , s) = refl

  sym : ∀ {X : Set} {x y : X} → x ≡ y → y ≡ x
  sym refl = refl

  trans : ∀ {X : Set} {x y z : X} → x ≡ y → y ≡ z → x ≡ z
  trans refl q = q

  portLaw : (q : HF.GlobalSection fabric) (p : Port) →
    read p (local (proj₁ (reopenInput q)) (proj₂ (reopenInput q))) ≡
    HF.vertexValue q (output p)
  portLaw q p = trans (HF.compatible q (sourceTouch p))
    (sym (HF.compatible q (targetTouch p)))

  -- Every compatible section has the actual original local outputs.
  -- Pointwise, not proof/section identity.
  sectionSound : (q : HF.GlobalSection fabric) →
    local (proj₁ (reopenInput q)) (proj₂ (reopenInput q)) ≡ reopenOutput q
  productEta : (r : O × (H × S)) →
    r ≡ (proj₁ r , (proj₁ (proj₂ r) , proj₂ (proj₂ r)))
  productEta (o , (h , s)) = refl

  sectionSound q = trans
    (productEta (local (proj₁ (reopenInput q)) (proj₂ (reopenInput q))))
    (Future.cong₂ _,_ (portLaw q outputPort)
      (Future.cong₂ _,_ (portLaw q historyPort) (portLaw q orientationPort)))

  -- Cache reuse is legitimate with a frozen operator and exact input
  -- equality; equality of chart/sign/shape alone does not pay this.
  reuseExact : (a b : A) (h k : H) →
    a ≡ b → h ≡ k → local a h ≡ local b k
  reuseExact a b h k refl refl = refl

  transition : A → H → H
  transition a h = proj₁ (proj₂ (local a h))

  observe : A → H → O × S
  observe a h = proj₁ (local a h) , proj₂ (proj₂ (local a h))

  -- Reuse the exact future-word owner for an alternative local
  -- implementation that pays the complete port equation.
  module Alternate (candidate : A → H → O × (H × S))
    (agrees : (a : A) (h : H) → candidate a h ≡ local a h) where

    next : A → H → H
    next a h = proj₁ (proj₂ (candidate a h))

    readout : A → H → O × S
    readout a h = proj₁ (candidate a h) , proj₂ (proj₂ (candidate a h))

    traceCorrect : (us : List A) (h : H) →
      Future.trace next readout us h ≡ Future.trace transition observe us h
    traceCorrect [] h = refl
    traceCorrect (u ∷ us) h =
      Future.cong₂ _∷_
        (Future.cong (λ q → proj₁ q , proj₂ (proj₂ q)) (agrees u h))
        (trans (Future.cong (Future.trace next readout us)
          (Future.cong (λ q → proj₁ (proj₂ q)) (agrees u h)))
          (traceCorrect us (transition u h)))

-- Segmented attention and retained recurrent memory are distinct
-- coordinates. A rollover changes the former, not the latter or
-- logical history. This is a policy, not unlimited-attention parity.
module SegmentedMemory (KV H Clock : Set) (emptyKV : KV) where
  State : Set
  State = KV × (H × Clock)

  roll : State → State
  roll (kv , (h , t)) = emptyKV , (h , t)

  recurrent : State → H
  recurrent q = proj₁ (proj₂ q)

  clock : State → Clock
  clock q = proj₂ (proj₂ q)

  rollKeepsHistory : (s : State) → recurrent (roll s) ≡ recurrent s
  rollKeepsHistory (kv , (h , t)) = refl

  rollKeepsClock : (s : State) → clock (roll s) ≡ clock s
  rollKeepsClock (kv , (h , t)) = refl

  -- Exact coarse/fine reopening requires retained old attention, not
  -- silently claiming the rollover itself has a two-sided inverse.
  packet : CF.CoarseFineReopening State
  packet = CF.coarseFineReopening (H × Clock) KV proj₂ proj₁
    (λ ht kv → kv , ht) (λ { (kv , ht) → refl })

-- Existing independent interaction consumer veto; a third training
-- target cannot be manufactured by a decoder of dyadic boundaries.
interactionCannotBeDerivedFromBoundary :
  Descent.FactorsThrough Cell.attachedBoundaryObserver Cell.attachedFaceConsumer → ⊥
interactionCannotBeDerivedFromBoundary = Cell.attachedFaceDoesNotFactorThroughBoundary


-- Temporal KV prediction is a *representation* of the original
-- indexed source, not an identification of unequal keys or values.
-- Reuse the existing PredictiveResidual cancellation premise on
-- each actual storage word, then compose chronologically.
module KVSegmentResidual
  (Bytes Index H Clock Logits : Set)
  (_xor_ : Bytes → Bytes → Bytes)
  (cancel : (actual predicted : Bytes) →
    (actual xor predicted) xor predicted ≡ actual)
  (keyAnchor valueAnchor : Index → Bytes) where

  lagEncode : Bytes → List Bytes → List Bytes
  lagEncode prior [] = []
  lagEncode prior (x ∷ xs) = (x xor prior) ∷ lagEncode x xs

  lagReopen : Bytes → List Bytes → List Bytes
  lagReopen prior [] = []
  lagReopen prior (r ∷ rs) =
    (r xor prior) ∷ lagReopen (r xor prior) rs

  lagBidi : (prior : Bytes) (xs : List Bytes) →
    lagReopen prior (lagEncode prior xs) ≡ xs
  lagBidi prior [] = refl
  lagBidi prior (x ∷ xs) rewrite cancel x prior =
    Future.cong (λ tail → x ∷ tail) (lagBidi x xs)

  -- Index includes source revision, anchor recipe, segment and
  -- original ordered chunk path. No implicit positional reset of
  -- the fine source. Independent history, clock, logits retained.
  State : Set
  State = Index × ((List Bytes × List Bytes) × (H × (Clock × Logits)))

  pack : State → State
  pack (i , ((ks , vs) , tail)) =
    i , ((lagEncode (keyAnchor i) ks , lagEncode (valueAnchor i) vs) , tail)

  reopen : State → State
  reopen (i , ((ks , vs) , tail)) =
    i , ((lagReopen (keyAnchor i) ks , lagReopen (valueAnchor i) vs) , tail)

  archiveBidi : (s : State) → reopen (pack s) ≡ s
  archiveBidi (i , ((ks , vs) , tail))
    rewrite lagBidi (keyAnchor i) ks | lagBidi (valueAnchor i) vs = refl

  -- Every original deterministic consumer descends through exact
  -- reopen, including next-token readout. Native strides and the
  -- actual FP execution contract must be part of the interpretation.
  consumerBidi : {O : Set} (consumer : State → O) (s : State) →
    consumer (reopen (pack s)) ≡ consumer s
  consumerBidi consumer s = Future.cong consumer (archiveBidi s)

  module Source (U O : Set) (step : U → State → State) (observe : U → State → O) where
    packetStep : U → State → State
    packetStep u p = pack (step u (reopen p))

    packetObserve : U → State → O
    packetObserve u p = observe u (reopen p)

    everyWord : (us : List U) (s : State) →
      Future.trace packetStep packetObserve us (pack s) ≡
      Future.trace step observe us s
    everyWord [] s = refl
    everyWord (u ∷ us) s rewrite archiveBidi s =
      Future.cong (λ tail → observe u s ∷ tail) (everyWord us (step u s))

-- No compression ratio, GPU stride equivalence or learned action
-- inferred from BIDI. A shared trained predictor is simply a new
-- revision-bound reference with retained exact defect, already
-- covered by PredictiveResidual in the original arbitrary-word owner.
