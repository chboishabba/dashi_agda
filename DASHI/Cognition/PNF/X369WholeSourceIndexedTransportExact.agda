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


-- Direct attention: historical keys/values are derived from a shared
-- generating fibre. Parameterize the actual linear maps and the
-- pullback/affine homomorphism laws; do not assume FP reassociation.
module DirectFibreAttention
  (X Q K V W : Set)
  (key : X → K) (value : X → V)
  (score : Q → K → W) (pulled : Q → X → W)
  (pullLaw : (q : Q) (x : X) → score q (key x) ≡ pulled q x)
  (zeroX : X) (zeroV : V)
  (_+X_ : X → X → X) (_+V_ : V → V → V)
  (scaleX : W → X → X) (scaleV : W → V → V)
  (zeroLaw : value zeroX ≡ zeroV)
  (addLaw : (a b : X) → value (a +X b) ≡ (value a +V value b))
  (scaleLaw : (w : W) (x : X) → value (scaleX w x) ≡ scaleV w (value x)) where

  keyScores : Q → List X → List W
  keyScores q [] = []
  keyScores q (x ∷ xs) = score q (key x) ∷ keyScores q xs

  fibreScores : Q → List X → List W
  fibreScores q [] = []
  fibreScores q (x ∷ xs) = pulled q x ∷ fibreScores q xs

  scoreSquare : (q : Q) (xs : List X) → keyScores q xs ≡ fibreScores q xs
  scoreSquare q [] = refl
  scoreSquare q (x ∷ xs) =
    Future.cong₂ _∷_ (pullLaw q x) (scoreSquare q xs)

  weightedFibre : List (W × X) → X
  weightedFibre [] = zeroX
  weightedFibre ((w , x) ∷ xs) = scaleX w x +X weightedFibre xs

  weightedValues : List (W × X) → V
  weightedValues [] = zeroV
  weightedValues ((w , x) ∷ xs) = scaleV w (value x) +V weightedValues xs

  valueSquare : (xs : List (W × X)) → value (weightedFibre xs) ≡ weightedValues xs
  valueSquare [] = zeroLaw
  valueSquare ((w , x) ∷ xs)
    rewrite addLaw (scaleX w x) (weightedFibre xs)
          | scaleLaw w x
          | valueSquare xs = refl

  -- Affine biases are accounted for separately through the scalar
  -- sum of weights; the present linear value law is not an affine
  -- linearity assertion. Common score bias requires softmax gauge.

-- A finite feature kernel factors through a pair of additive
-- moments. This is an exact fold for the DECLARED feature kernel,
-- not an identification with unrestricted exponential softmax.
module RecurrentMomentAttention
  (U Q M Z N D O : Set)
  (zeroM : M) (zeroZ : Z) (zeroN : N) (zeroD : D)
  (_+M_ : M → M → M) (_+Z_ : Z → Z → Z)
  (_+N_ : N → N → N) (_+D_ : D → D → D)
  (mix : U → M) (mass : U → Z)
  (num : Q → M → N) (den : Q → Z → D)
  (readout : N → D → O)
  (numZero : (q : Q) → num q zeroM ≡ zeroN)
  (denZero : (q : Q) → den q zeroZ ≡ zeroD)
  (numAdd : (q : Q) (a b : M) → num q (a +M b) ≡ (num q a +N num q b))
  (denAdd : (q : Q) (a b : Z) → den q (a +Z b) ≡ (den q a +D den q b)) where

  State : Set
  State = M × Z

  initial : State
  initial = zeroM , zeroZ

  update : U → State → State
  update u (m , z) = (mix u +M m) , (mass u +Z z)

  -- Newest first; ordered source history remains an independent
  -- fine coordinate when kept. No commutativity premise needed.
  fold : List U → State
  fold [] = initial
  fold (u ∷ us) = update u (fold us)

  directNum : Q → List U → N
  directNum q [] = zeroN
  directNum q (u ∷ us) = num q (mix u) +N directNum q us

  directDen : Q → List U → D
  directDen q [] = zeroD
  directDen q (u ∷ us) = den q (mass u) +D directDen q us

  numeratorSquare : (q : Q) (us : List U) →
    num q (proj₁ (fold us)) ≡ directNum q us
  numeratorSquare q [] = numZero q
  numeratorSquare q (u ∷ us)
    rewrite numAdd q (mix u) (proj₁ (fold us)) | numeratorSquare q us = refl

  denominatorSquare : (q : Q) (us : List U) →
    den q (proj₂ (fold us)) ≡ directDen q us
  denominatorSquare q [] = denZero q
  denominatorSquare q (u ∷ us)
    rewrite denAdd q (mass u) (proj₂ (fold us)) | denominatorSquare q us = refl

  observe : Q → State → O
  observe q (m , z) = readout (num q m) (den q z)

  readSquare : (q : Q) (us : List U) →
    observe q (fold us) ≡ readout (directNum q us) (directDen q us)
  readSquare q us =
    Future.cong₂ readout (numeratorSquare q us) (denominatorSquare q us)

  nextSquare : (u : U) (us : List U) → update u (fold us) ≡ fold (u ∷ us)
  nextSquare u us = refl

  -- Position is a local chart, not historical count or active mass.
  module Position (P Clock : Set) (zeroP : P) where
    Indexed : Set
    Indexed = P × (Clock × State)

    roll : Indexed → Indexed
    roll (p , rest) = zeroP , rest

    rollRetains : (s : Indexed) → proj₂ (roll s) ≡ proj₂ s
    rollRetains (p , rest) = refl

-- Concrete normalized averaging uses common scaling in the quotient.
-- Positivity and the actual 369 kernel law, floating execution and
-- nonlinear downstream propagation are separate interpretations.
-- A coarse mean/radius bound is not a noninjective universal source
-- quotient. Fine fibres must remain available for the original query.


-- Compact sign-separated feature bank. Simultaneous C2 swaps both
-- positive and negative banks, preserving their paired contraction.
-- The actual squared positive-part normalization is a separate
-- real/FP interpretation. C3 is a simultaneous coordinate permutation.
module SignedBankKernel
  (A : Set)
  (_+_ _*_ : A → A → A)
  (zero : A)
  (comm : (a b : A) → (a + b) ≡ (b + a)) where

  Bank : Set
  Bank = A × A

  swap : Bank → Bank
  swap (a , b) = b , a

  swapInvolution : (b : Bank) → swap (swap b) ≡ b
  swapInvolution (a , b) = refl

  local : Bank → Bank → A
  local (a , b) (c , d) = (a * c) + (b * d)

  localSwap : (a b : Bank) → local (swap a) (swap b) ≡ local a b
  localSwap (a , b) (c , d) = comm (b * d) (a * c)

  Coupled : Set
  Coupled = List (Bank × Bank)

  swapBoth : Coupled → Coupled
  swapBoth [] = []
  swapBoth ((a , b) ∷ xs) = (swap a , swap b) ∷ swapBoth xs

  contract : Coupled → A
  contract [] = zero
  contract ((a , b) ∷ xs) = local a b + contract xs

  simultaneousSwap : (xs : Coupled) → contract (swapBoth xs) ≡ contract xs
  simultaneousSwap [] = refl
  simultaneousSwap ((a , b) ∷ xs) =
    Future.cong₂ _+_ (localSwap a b) (simultaneousSwap xs)

  withDC : A → Coupled → A
  withDC dc xs = dc + contract xs

  dcSwap : (dc : A) (xs : Coupled) → withDC dc (swapBoth xs) ≡ withDC dc xs
  dcSwap dc xs = Future.cong (λ y → dc + y) (simultaneousSwap xs)

-- Selective fine reopening is not equality of the hybrid with
-- the unrestricted original softmax or base moment kernel.
-- A declared hybrid readout is invariant under exact PACKET
-- representation of its selected fine argument, while global
-- moment state, index and summary are carried independently.
module HybridFineRead
  (Index Moment Fine Packet Summary Q O : Set)
  (encode : Fine → Packet) (decode : Packet → Fine)
  (decodeEncode : (x : Fine) → decode (encode x) ≡ x)
  (summary : Fine → Summary)
  (hybrid : Q → Moment → Fine → O) where

  Original : Set
  Original = Index × (Moment × Fine)

  Stored : Set
  Stored = Index × (Moment × (Summary × Packet))

  pack : Original → Stored
  pack (i , (m , x)) = i , (m , (summary x , encode x))

  reopen : Stored → Original
  reopen (i , (m , (s , p))) = i , (m , decode p)

  fineBidi : (x : Original) → reopen (pack x) ≡ x
  fineBidi (i , (m , x)) =
    Future.cong (λ y → i , (m , y)) (decodeEncode x)

  storedSummary : Stored → Summary
  storedSummary x = proj₁ (proj₂ (proj₂ x))

  read : Q → Original → O
  read q (i , (m , x)) = hybrid q m x

  readStored : Q → Stored → O
  readStored q p = read q (reopen p)

  readSquare : (q : Q) (x : Original) → readStored q (pack x) ≡ read q x
  readSquare q x = Future.cong (read q) (fineBidi x)

  summarySquare : (x : Original) →
    storedSummary (pack x) ≡ summary (proj₂ (proj₂ x))
  summarySquare (i , (m , x)) = refl

  summaryReopen : (x : Original) →
    summary (proj₂ (proj₂ (reopen (pack x)))) ≡ storedSummary (pack x)
  summaryReopen (i , (m , x)) = Future.cong summary (decodeEncode x)

-- Exact stored-fine reopening pays the representation square
-- only for an actually selected index. No assertion that bounded
-- catalog search sees every relevant historical fibre, that the
-- convex hybrid equals the unrestricted softmax, or that C2/C3
-- action on projected features equals semantic action.


-- The selective attention defect is a normalized, signed quotient
-- defect, not an ambient distance between two state vectors.
-- rho denotes exp(score error) - 1; no scalar order or exp laws
-- are assumed by this algebraic module. Instantiate the module laws
-- and analytic exponential/triangle/denominator bounds separately.
module CenteredAttentionResidual
  (S V : Set)
  (one : S) (zeroV : V)
  (_+S_ _*S_ : S → S → S)
  (_+V_ _-V_ : V → V → V)
  (scale : S → V → V)
  (mulOne : (a : S) → (a *S one) ≡ a)
  (mulDist : (a b c : S) → (a *S (b +S c)) ≡ ((a *S b) +S (a *S c)))
  (centerPlus : (v d y : V) → ((v +V d) -V y) ≡ ((v -V y) +V d))
  (scaleAddV : (a : S) (x y : V) → scale a (x +V y) ≡ (scale a x +V scale a y))
  (scaleAddS : (a b : S) (x : V) → scale (a +S b) x ≡ (scale a x +V scale b x))
  (assoc : (a b c : V) → ((a +V b) +V c) ≡ (a +V (b +V c)))
  (zeroLeft : (a : V) → (zeroV +V a) ≡ a)
  (interchange : (a b c d : V) →
    ((a +V b) +V (c +V d)) ≡ ((a +V c) +V (b +V d))) where

  -- a = approximate normalized mass; rho = signed relative
  -- mass defect; v = approximate value; d = signed value defect.
  Site : Set
  Site = S × (S × (V × V))

  base : V → Site → V
  base y (a , (rho , (v , d))) = scale a (v -V y)

  defect : V → Site → V
  defect y (a , (rho , (v , d))) =
    scale (a *S rho) (v -V y) +V scale (a *S (one +S rho)) d

  exact : V → Site → V
  exact y (a , (rho , (v , d))) =
    scale (a *S (one +S rho)) ((v +V d) -V y)

  siteExpansion : (y : V) (s : Site) → exact y s ≡ (base y s +V defect y s)
  siteExpansion y (a , (rho , (v , d)))
    rewrite centerPlus v d y
          | scaleAddV (a *S (one +S rho)) (v -V y) d
          | mulDist a one rho
          | mulOne a
          | scaleAddS a (a *S rho) (v -V y)
          | assoc (scale a (v -V y)) (scale (a *S rho) (v -V y))
                  (scale (a +S (a *S rho)) d) = refl

  fold : (Site → V) → List Site → V
  fold f [] = zeroV
  fold f (s ∷ ss) = f s +V fold f ss

  foldExpansion : (y : V) (ss : List Site) →
    fold (exact y) ss ≡ (fold (base y) ss +V fold (defect y) ss)
  foldExpansion y [] rewrite zeroLeft zeroV = refl
  foldExpansion y (s ∷ ss)
    rewrite siteExpansion y s | foldExpansion y ss =
    interchange (base y s) (defect y s) (fold (base y) ss) (fold (defect y) ss)

  -- A normalized coarse readout pays the centered base sum.
  -- The remaining numerator is exactly the signed relative defect.
  centeredDefect : (y : V) (ss : List Site) →
    fold (base y) ss ≡ zeroV →
    fold (exact y) ss ≡ fold (defect y) ss
  centeredDefect y ss paid
    rewrite foldExpansion y ss | paid = zeroLeft (fold (defect y) ss)

-- The native estimator uses a_i >= 0, sum a_i = 1,
-- |score error| <= delta_i, ||value error|| <= epsilon_i.
-- Z >= sum a_i exp(-delta_i); triangle applied to centeredDefect
-- yields numerator <= sum a_i[(exp(delta_i)-1)(||v_i||+||y||)
-- + exp(delta_i)epsilon_i]. Divide by the positive lower mass.
-- This analytic ordered-real step and its native interval rounding
-- interpretation are distinct obligations, not proved by this fold.
-- Common score gauge cancels, common value shift restored once.
-- Independent head addresses are retained by the existing
-- CoarseFineReopening and exact source transport owners.


-- Deferred observed-row action. The smaller solve is an input
-- equation, not a proof that a numerical factorization succeeds.
-- Works for arbitrary g, including its component outside row space.
module ObservedRowFisher
  (X Y : Set)
  (A : X → Y) (At : Y → X)
  (ridgeX : X → X) (ridgeY : Y → Y)
  (divideX : X → X)
  (_+X_ _-X_ : X → X → X)
  (_+Y_ _-Y_ : Y → Y → Y)
  (divideLaw : (x : X) → ridgeX (divideX x) ≡ x)
  (ridgeCommutes : (x : X) → A (ridgeX x) ≡ ridgeY (A x))
  (subCommutes : (x y : X) → A (x -X y) ≡ (A x -Y A y))
  (cancelRidge : {a b : Y} → ridgeY a ≡ ridgeY b → a ≡ b)
  (removeLeft : (a b : Y) → ((a +Y b) -Y a) ≡ b)
  (restoreLeft : (a b : X) → (a +X (b -X a)) ≡ b) where

  lift : X → Y → X
  lift g z = divideX (g -X At z)

  RowEquation : X → Y → Set
  RowEquation g z = (A (At z) +Y ridgeY z) ≡ A g

  trans : ∀ {B : Set} {a b c : B} → a ≡ b → b ≡ c → a ≡ c
  trans refl q = q

  sym : ∀ {B : Set} {a b : B} → a ≡ b → b ≡ a
  sym refl = refl

  imageCorrect : (g : X) (z : Y) → RowEquation g z →
    A (lift g z) ≡ z
  imageCorrect g z eq = cancelRidge
    (trans (sym (ridgeCommutes (lift g z)))
      (trans (Future.cong A (divideLaw (g -X At z)))
        (trans (subCommutes g (At z))
          (trans (Future.cong (λ b → b -Y A (At z)) (sym eq))
            (removeLeft (A (At z)) (ridgeY z))))))

  sourceEquation : (g : X) (z : Y) → RowEquation g z →
    (At (A (lift g z)) +X ridgeX (lift g z)) ≡ g
  sourceEquation g z eq =
    trans (Future.cong₂ _+X_
      (Future.cong At (imageCorrect g z eq))
      (divideLaw (g -X At z)))
      (restoreLeft (At z) g)
