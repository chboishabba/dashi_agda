module DASHI.Reasoning.QEFGCPEDProceduralRelayExact where

-- Source: DuPont, Redding and TritWise, supplied December 2026 X thread.
-- See QEFGCPEDSourceAtlasExact and Docs/roadmaps/QEFGCPEDProceduralRelay20261214.md.
-- DASHI extension: typed protocol, exact-view converse, procedural topology,
-- selected quote observation, and candidate decimal continuation.
-- No claim that the unpublished source predicates or operator have been recovered.

open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
import DASHI.Reasoning.QEFGCPEDSourceAtlasExact as Sources
import DASHI.Core.AttributedSourceCore as Attribution
import DASHI.Reasoning.TypedMemeCompiler as Meme
import DASHI.Reasoning.SFMVerifiedClaimPresentation as SFM
import DASHI.Core.ConsumerDescentMinimalObserverExact as Descent
import DASHI.Core.SequentialRelationalExperimentPlannerExact as Relational
import DASHI.Statistics.ConfidenceIntervalRegionEvidenceExact as CI
import DASHI.Reasoning.TypedHyperfabricCore as Hyper
import DASHI.Moonshine.OggSSPMonster3BSelectedGF729WeldExact as Field
import DASHI.Moonshine.Monster3BAtlasGF729LeanReceiptExact as FieldLean
import DASHI.Moonshine.Monster3BFiniteHeisenbergGeneratorsExact as G
import DASHI.Mathematics.Complexity.CodedFiniteStandardMachineExact as Coded
import DASHI.Mathematics.Complexity.PNotEqualsNPFiniteSelfSpecializingCodeExact as Code
import DASHI.Mathematics.Complexity.PNotEqualsNPCodedQuoteSensitiveKleeneExact as Quote
import DASHI.Mathematics.Complexity.PNotEqualsNPLiteralCookQuotationSelfInputNoGoExact
import DASHI.Foundations.CanonicalProvenancePromotion as Provenance
import DASHI.Interop.KantRuntimeObservationExact as Kant
import DASHI.Moonshine.Monster196884FibreInterferenceExact as Monster
import DASHI.Reasoning.TrialecticDirectedSourceTargetHyperfabricExact

------------------------------------------------------------------------
-- Eight slots, not eight invented predicates. One evaluator. Partial
-- evaluation is represented explicitly; failure is not a fixed point.
------------------------------------------------------------------------

data Slot : Set where
  c1 c2 c3 c4 c5 c6 c7 c8 : Slot

slots : List Slot
slots = c1 ∷ c2 ∷ c3 ∷ c4 ∷ c5 ∷ c6 ∷ c7 ∷ c8 ∷ []

record Challenge (Term Encoding : Set) : Set₁ where
  field
    evaluate : Term → Maybe Encoding
    encode : Term → Encoding
    constraint : Slot → Term → Set

record SelfEvaluation {Term Encoding : Set}
  (C : Challenge Term Encoding) (p : Term) : Set where
  field
    returnsEncoding : Challenge.evaluate C p ≡ just (Challenge.encode C p)

record Accepted {Term Encoding : Set}
  (C : Challenge Term Encoding) (p : Term) : Set where
  field
    selfEvaluation : SelfEvaluation C p
    everyConstraint : (i : Slot) → Challenge.constraint C i p

-- No assumption that an arbitrary program terminates or satisfies the slots.
nothingNotJust : ∀ {A : Set} {x : A} → nothing ≡ just x → ⊥
nothingNotJust ()

failedEvaluationCannotAccept : ∀ {Term Encoding}
  {C : Challenge Term Encoding} {p : Term} →
  Challenge.evaluate C p ≡ nothing → Accepted C p → ⊥
failedEvaluationCannotAccept failed accepted =
  nothingNotJust (trans (sym failed)
    (SelfEvaluation.returnsEncoding (Accepted.selfEvaluation accepted)))

-- Exact self-output is insufficient: one missing constraint blocks acceptance.
blockedSlots : Slot → ⊤ → Set
blockedSlots c1 _ = ⊤
blockedSlots c2 _ = ⊤
blockedSlots c3 _ = ⊤
blockedSlots c4 _ = ⊤
blockedSlots c5 _ = ⊤
blockedSlots c6 _ = ⊤
blockedSlots c7 _ = ⊤
blockedSlots c8 _ = ⊥

blockedChallenge : Challenge ⊤ ⊤
blockedChallenge = record
  { evaluate = λ _ → just tt ; encode = λ _ → tt ; constraint = blockedSlots }

blockedSelfEvaluation : SelfEvaluation blockedChallenge tt
blockedSelfEvaluation = record { returnsEncoding = refl }

blockedAcceptance : Accepted blockedChallenge tt → ⊥
blockedAcceptance accepted = Accepted.everyConstraint accepted c8

-- The actual source evaluator must be bound, not inferred from a donor.
record SourceBinding (Term Encoding : Set) : Set₁ where
  field
    challenge : Challenge Term Encoding
    evaluatorReference encodingReference : String
    constraintReference : Slot → String
    sourceSpecificationReceipt : Set
    receipt : sourceSpecificationReceipt

------------------------------------------------------------------------
-- Reuse actual quote-sensitive construction. This is an observation of
-- quotation, not a proof of literal full serialization or all eight slots.
------------------------------------------------------------------------

QuoteTerm : Set
QuoteTerm = Code.Program Coded.CodedFiniteStandardTM

quoteEval : QuoteTerm → Maybe Quote.CodedQuoteObservation
quoteEval p = Code.run1 Quote.codedQuoteSensitiveSemantics p tt

quoteEncode : QuoteTerm → Quote.CodedQuoteObservation
quoteEncode = Quote.observeQuotedProgram

quoteWitness : (machine : Coded.CodedFiniteStandardTM) →
  quoteEval (Quote.codedQuoteSensitiveFixedPoint machine) ≡
  just (quoteEncode (Quote.codedQuoteSensitiveFixedPoint machine))
quoteWitness = Quote.codedFixedPointObservesOwnQuotation

quoteChallenge : (Slot → QuoteTerm → Set) →
  Challenge QuoteTerm Quote.CodedQuoteObservation
quoteChallenge predicates = record
  { evaluate = quoteEval ; encode = quoteEncode ; constraint = predicates }

quoteCandidate : (predicates : Slot → QuoteTerm → Set) →
  (machine : Coded.CodedFiniteStandardTM) →
  SelfEvaluation (quoteChallenge predicates) (Quote.codedQuoteSensitiveFixedPoint machine)
quoteCandidate predicates machine = record { returnsEncoding = quoteWitness machine }

quoteAcceptsOnlyWithSlots : (predicates : Slot → QuoteTerm → Set) →
  (machine : Coded.CodedFiniteStandardTM) →
  ((i : Slot) → predicates i (Quote.codedQuoteSensitiveFixedPoint machine)) →
  Accepted (quoteChallenge predicates) (Quote.codedQuoteSensitiveFixedPoint machine)
quoteAcceptsOnlyWithSlots predicates machine allSlots = record
  { selfEvaluation = quoteCandidate predicates machine ; everyConstraint = allSlots }

------------------------------------------------------------------------
-- Five stages, exact labels and stage-indexed transitions. Reading observes
-- the result; canticle requires all slots and independent check evidence;
-- dismissal requires separate publication and next-challenge link evidence.
-- These are DASHI transition assignments, not asserted source definitions.
------------------------------------------------------------------------

data Stage : Set where
  invitation psalmody reading canticle dismissal : Stage

stageOrder : List Stage
stageOrder = invitation ∷ psalmody ∷ reading ∷ canticle ∷ dismissal ∷ []

stageLabel : Stage → String
stageLabel invitation = "I. INVITATION"
stageLabel psalmody = "II. PSALMODY - SIGN"
stageLabel reading = "III. READING - OBJECT"
stageLabel canticle = "IV. CANTICLE - INTERPRETANT"
stageLabel dismissal = "V. DISMISSAL - RELAY"

stageDescription : Stage → String
stageDescription invitation = "Call to participate"
stageDescription psalmody = "Poetic response as sign"
stageDescription reading = "Text / witness as object"
stageDescription canticle = "Communal song as living interpretant"
stageDescription dismissal = "Send forth as relay"

record RelayPolicy (Term Encoding : Set) : Set₁ where
  field
    IndependentlyChecked : Term → Encoding → Set
    Published : Term → Encoding → Set
    NextChallenge : Set
    NextLink : Term → Encoding → NextChallenge → Set

data Relay {Term Encoding : Set} (C : Challenge Term Encoding)
  (R : RelayPolicy Term Encoding) (p : Term) : Stage → Set where
  invite : Relay C R p invitation
  produce : Relay C R p invitation → Relay C R p psalmody
  readWitness : Relay C R p psalmody → SelfEvaluation C p → Relay C R p reading
  interpret : Relay C R p reading →
    ((i : Slot) → Challenge.constraint C i p) →
    RelayPolicy.IndependentlyChecked R p (Challenge.encode C p) →
    Relay C R p canticle
  sendForth : Relay C R p canticle →
    RelayPolicy.Published R p (Challenge.encode C p) →
    (next : RelayPolicy.NextChallenge R) →
    RelayPolicy.NextLink R p (Challenge.encode C p) next →
    Relay C R p dismissal

readingEvidence : ∀ {Term Encoding C R p} →
  Relay {Term} {Encoding} C R p reading → SelfEvaluation C p
readingEvidence (readWitness _ evidence) = evidence

canticleAccepted : ∀ {Term Encoding C R p} →
  Relay {Term} {Encoding} C R p canticle → Accepted C p
canticleAccepted (interpret readingState allSlots _) = record
  { selfEvaluation = readingEvidence readingState ; everyConstraint = allSlots }

dismissalAccepted : ∀ {Term Encoding C R p} →
  Relay {Term} {Encoding} C R p dismissal → Accepted C p
dismissalAccepted (sendForth canticleState _ _ _) = canticleAccepted canticleState

canticleIndependent : ∀ {Term Encoding C R p} →
  Relay {Term} {Encoding} C R p canticle →
  RelayPolicy.IndependentlyChecked R p (Challenge.encode C p)
canticleIndependent (interpret _ _ evidence) = evidence

dismissalIndependent : ∀ {Term Encoding C R p} →
  Relay {Term} {Encoding} C R p dismissal →
  RelayPolicy.IndependentlyChecked R p (Challenge.encode C p)
dismissalIndependent (sendForth canticleState _ _ _) = canticleIndependent canticleState

dismissalPublication : ∀ {Term Encoding C R p} →
  Relay {Term} {Encoding} C R p dismissal →
  RelayPolicy.Published R p (Challenge.encode C p)
dismissalPublication (sendForth _ publication _ _) = publication

dismissalNext : ∀ {Term Encoding C R p} →
  Relay {Term} {Encoding} C R p dismissal →
  Σ (RelayPolicy.NextChallenge R) (RelayPolicy.NextLink R p (Challenge.encode C p))
dismissalNext (sendForth _ _ next link) = next , link

-- Bind runtime and provenance donor receipts separately; do not infer one
-- from the other or from the symbolic stage transition.
record ObservedRelay : Set where
  field
    runtimeObservation : Kant.RelayObservationReceipt
    canonicalReceipt : Provenance.Receipt

------------------------------------------------------------------------
-- Procedural diagram: source forward triangle, proposed converse overlay.
-- Redding supplies the request for a converse; DASHI assigns the typed maps.
------------------------------------------------------------------------

data Role : Set where
  sign object interpretant : Role

data Orientation : Set where
  forward converse : Orientation

record Vertex : Set where
  constructor vertex
  field
    orientation : Orientation
    role : Role

flip : Orientation → Orientation
flip forward = converse
flip converse = forward

opposite : Vertex → Vertex
opposite (vertex side r) = vertex (flip side) r

oppositeTwice : ∀ v → opposite (opposite v) ≡ v
oppositeTwice (vertex forward r) = refl
oppositeTwice (vertex converse r) = refl

triangle : Orientation → List Vertex
triangle side = vertex side sign ∷ vertex side object ∷ vertex side interpretant ∷ []

-- Explicit endpoints permit procedural traversal rather than image inference.
nextRole : Role → Role
nextRole sign = object
nextRole object = interpretant
nextRole interpretant = sign

-- Redding Plate XIX (PR 1, b36d3f30): S -> I -> O -> S is
-- converse traversal, not merely the other drawing of S -> O -> I -> S.
-- Inversion here is of the role permutation, not arbitrary semantics.
previousRole : Role → Role
previousRole sign = interpretant
previousRole object = sign
previousRole interpretant = object

orientedNext : Orientation → Role → Role
orientedNext forward = nextRole
orientedNext converse = previousRole

converseAfterForward : ∀ r → orientedNext converse (orientedNext forward r) ≡ r
converseAfterForward sign = refl
converseAfterForward object = refl
converseAfterForward interpretant = refl

forwardAfterConverse : ∀ r → orientedNext forward (orientedNext converse r) ≡ r
forwardAfterConverse sign = refl
forwardAfterConverse object = refl
forwardAfterConverse interpretant = refl

data Edge : Set where
  triangleEdge : Orientation → Role → Edge
  conversePair : Role → Edge

edgeStart : Edge → Vertex
edgeStart (triangleEdge side r) = vertex side r
edgeStart (conversePair r) = vertex forward r

edgeEnd : Edge → Vertex
edgeEnd (triangleEdge side r) = vertex side (orientedNext side r)
edgeEnd (conversePair r) = vertex converse r

pairIsOpposite : ∀ r → edgeEnd (conversePair r) ≡ opposite (edgeStart (conversePair r))
pairIsOpposite r = refl

-- Actual TypedHyperfabric incidence: both endpoints must agree on the
-- shared evidence for an edge. This is a selected diagram carrier only;
-- it does not identify semantic roles or their entire stalks.
data DiagramIncidence : Vertex → Edge → Set where
  atStart : (e : Edge) → DiagramIncidence (edgeStart e) e
  atEnd : (e : Edge) → DiagramIncidence (edgeEnd e) e

diagramEdgeSources : Edge → List String
diagramEdgeSources (triangleEdge forward _) = Sources.imageLocator ∷ []
diagramEdgeSources (triangleEdge converse _) =
  Attribution.canonicalURL Sources.converseSource ∷ Attribution.canonicalURL Sources.proceduralSource ∷ []
diagramEdgeSources (conversePair _) =
  Attribution.canonicalURL Sources.converseSource ∷ Attribution.canonicalURL Sources.proceduralSource ∷ []

diagramFabric : (VS : Vertex → Set) → (ES : Edge → Set) →
  (∀ {v e} → DiagramIncidence v e → VS v → ES e) →
  Hyper.TypedHyperfabric Vertex Edge
diagramFabric VS ES restriction = record
  { vertexStalk = VS ; edgeStalk = ES ; incidence = DiagramIncidence
  ; restrict = restriction
  ; edgeProvenance = λ e → diagramEdgeSources e
  ; edgeSalience = λ _ → 1
  ; fabricLabel = "DASHI selected forward/converse triangle graph" }

-- A concrete global section on the selected incidence carrier: for any
-- edge-valued evidence family, each local row reads its own incident value.
-- This does not prove arbitrary independently supplied local rows compatible.
incidentFabric : (A : Set) → Hyper.TypedHyperfabric Vertex Edge
incidentFabric A = diagramFabric
  (λ v → (e : Edge) → DiagramIncidence v e → A)
  (λ _ → A)
  (λ {v} {e} membership row → row e membership)

sectionFromEdgeValues : ∀ {A : Set} → (Edge → A) → Hyper.GlobalSection (incidentFabric A)
sectionFromEdgeValues values = record
  { vertexValue = λ v e membership → values e
  ; edgeValue = values
  ; compatible = λ membership → refl
  ; sectionReceipt = "Selected incidence restrictions read the same supplied edge value." }

-- Exact reconstruction uses existing SFM views, including a retained
-- residual when a projected sign is insufficient. No invertibility is
-- attributed to Peirce's semiotic relation itself.
reconstruct : ∀ {Payload View} (codec : SFM.ExactView Payload View) (p : Payload) →
  SFM.ExactView.decode codec (SFM.ExactView.encode codec p) ≡ p
reconstruct = SFM.ExactView.decodeAfterEncode

record ConverseWeld (Vehicle Object Interpretant Context View Residual : Set) : Set₁ where
  field
    event : Meme.SignEvent Vehicle Object Interpretant Context
    exactView : SFM.ExactView Object (View × Residual)
    viewOfVehicle : Vehicle → View
    retained : Residual
    signAndResidualAreEncoding :
      SFM.ExactView.encode exactView (Meme.SignEvent.object event) ≡
      (viewOfVehicle (Meme.SignEvent.vehicle event) , retained)
    evidenceTheory : Meme.EvidenceTheoryAdjunction View Object

converseRecoversObject : ∀ {V O I C View Residual}
  (w : ConverseWeld V O I C View Residual) →
  SFM.ExactView.decode (ConverseWeld.exactView w)
    (SFM.ExactView.encode (ConverseWeld.exactView w)
      (Meme.SignEvent.object (ConverseWeld.event w))) ≡
  Meme.SignEvent.object (ConverseWeld.event w)
converseRecoversObject w = reconstruct (ConverseWeld.exactView w) (Meme.SignEvent.object (ConverseWeld.event w))

converseRecoversFromSignAndResidual : ∀ {V O I C View Residual}
  (w : ConverseWeld V O I C View Residual) →
  SFM.ExactView.decode (ConverseWeld.exactView w)
    (ConverseWeld.viewOfVehicle w (Meme.SignEvent.vehicle (ConverseWeld.event w)) ,
     ConverseWeld.retained w) ≡ Meme.SignEvent.object (ConverseWeld.event w)
converseRecoversFromSignAndResidual w =
  trans (cong (SFM.ExactView.decode (ConverseWeld.exactView w))
    (sym (ConverseWeld.signAndResidualAreEncoding w)))
    (converseRecoversObject w)

-- A closed reification is a special case, not a claim that every
-- interpretant must reproduce the current sign.
record ClosedReification {Vehicle Object Interpretant Context : Set}
  (event : Meme.SignEvent Vehicle Object Interpretant Context) : Set₁ where
  field
    step : Meme.SemiosisStep Vehicle Interpretant
    signBound : Meme.SemiosisStep.currentSign step ≡ Meme.SignEvent.vehicle event
    interpretantBound : Meme.SemiosisStep.currentInterpretant step ≡ Meme.SignEvent.interpretant event

-- Local/global geometry remains the actual Hyper.GlobalSection interface.
-- A drawing is not a global-section witness.
record DiagramSection {V E : Set} (fabric : Hyper.TypedHyperfabric V E) : Set₁ where
  field
    section : Hyper.GlobalSection fabric
    presentation : SFM.SchematicView String String

renderSection : ∀ {V E : Set} {fabric : Hyper.TypedHyperfabric V E} →
  DiagramSection fabric → String
renderSection d = SFM.SchematicView.render (DiagramSection.presentation d)
  (Hyper.GlobalSection.sectionReceipt (DiagramSection.section d))

------------------------------------------------------------------------
-- GF729: use actual signed-trit field coordinates and donor matrices;
-- preserve exact-executable versus kernel/source-only boundary.
------------------------------------------------------------------------

GF729Coordinates : Set
GF729Coordinates = G.X6

fieldCoordinateCount : Nat
fieldCoordinateCount = G.schrodingerBasisDimension

fieldCoordinateCountIs729 : fieldCoordinateCount ≡ 3 * 3 * 3 * 3 * 3 * 3
fieldCoordinateCountIs729 = refl

moonshineArithmetic : Monster.fibreInterferenceTotal ≡ 196884
moonshineArithmetic = Monster.fibreInterferenceTotalIs196884

moonshineBoundary : Monster.Monster196884Boundary
moonshineBoundary = Monster.canonicalMonster196884Boundary

selectedPrimitive : GF729Coordinates
selectedPrimitive = Field.selectedFieldDelta

selectedPrimitiveOrder : Nat
selectedPrimitiveOrder = Field.selectedDeltaMultiplicativeOrder

selectedPrimitiveOrderIs728 : selectedPrimitiveOrder ≡ 728
selectedPrimitiveOrderIs728 = refl

selectedOrbitReceipt : Field.SelectedGF729WeldBoundary
selectedOrbitReceipt = Field.canonicalBoundary

selectedLeanReceipt : FieldLean.Monster3BGF729LeanReceiptBoundary
selectedLeanReceipt = FieldLean.canonicalBoundary

-- Conventional S/K reading of visible glyphs, not a source-identified
-- untyped reducer. Classical combinatory logic: Schönfinkel (1924), Curry.
K : ∀ {A B : Set} → A → B → A
K a b = a

S : ∀ {A B C : Set} → (A → B → C) → (A → B) → A → C
S f g a = f a (g a)

K-law : ∀ {A B : Set} (a : A) (b : B) → K a b ≡ a
K-law a b = refl

S-law : ∀ {A B C : Set} (f : A → B → C) (g : A → B) (a : A) →
  S f g a ≡ f a (g a)
S-law f g a = refl

------------------------------------------------------------------------
-- TritWise: four source terms, exact finite matches. Triangular growth is
-- a DASHI candidate continuation, not an inference of authorial intention.
-- Decimal digit lists avoid huge unary natural numerals.
------------------------------------------------------------------------

zeroCount : Nat → Nat
zeroCount zero = zero
zeroCount (suc n) = suc n + zeroCount n

zeroTail : Nat → List Nat
zeroTail zero = 4 ∷ 3 ∷ []
zeroTail (suc n) = 0 ∷ zeroTail n

family : Nat → List Nat
family n = 4 ∷ 2 ∷ zeroTail (zeroCount n)

term0 : family 0 ≡ 4 ∷ 2 ∷ 4 ∷ 3 ∷ []
term0 = refl
term1 : family 1 ≡ 4 ∷ 2 ∷ 0 ∷ 4 ∷ 3 ∷ []
term1 = refl
term2 : family 2 ≡ 4 ∷ 2 ∷ 0 ∷ 0 ∷ 0 ∷ 4 ∷ 3 ∷ []
term2 = refl
term3 : family 3 ≡ 4 ∷ 2 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 4 ∷ 3 ∷ []
term3 = refl

interiorGrowth : ∀ n → zeroCount (suc n) ≡ suc n + zeroCount n
interiorGrowth n = refl

-- No source binding, execution, publication, Monster semantic action,
-- or kernel verification is asserted by this tranche.


------------------------------------------------------------------------
-- Recursive witness calculus: Johl Brown / DASHI extension, 14 Dec 2026.
-- DuPont's original relay and Redding's converse proposal retain the
-- attribution in Sources; TritWise's supplied numerical family remains
-- distinct. Reuse Relay, SFM.ExactView and the original NextLink gate.
-- A completed relay is not by itself a permission to enter another.
------------------------------------------------------------------------

module RecursiveWitness
    {Term Encoding Payload Residual Protected : Set}
    (C : Challenge Term Encoding)
    (R : RelayPolicy Term Encoding)
    (payloadOf : Term → Payload)
    (codec : SFM.ExactView Payload (Encoding × Residual))
    (protected : Payload → Protected)
    (InvitationMatches : RelayPolicy.NextChallenge R → Term → Set) where

  record Witness : Set where
    field
      term : Term
      completed : Relay C R term dismissal
      residual : Residual
      exactEncoding : SFM.ExactView.encode codec (payloadOf term) ≡
        (Challenge.encode C term , residual)

  reopen : Witness → Payload
  reopen w = SFM.ExactView.decode codec
    (Challenge.encode C (Witness.term w) , Witness.residual w)

  reopenExact : (w : Witness) → reopen w ≡ payloadOf (Witness.term w)
  reopenExact w = trans
    (cong (SFM.ExactView.decode codec) (sym (Witness.exactEncoding w)))
    (SFM.ExactView.decodeAfterEncode codec (payloadOf (Witness.term w)))

  accepted : (w : Witness) → Accepted C (Witness.term w)
  accepted w = dismissalAccepted (Witness.completed w)

  next : Witness → RelayPolicy.NextChallenge R
  next w = proj₁ (dismissalNext (Witness.completed w))

  source : Witness → Protected
  source w = protected (payloadOf (Witness.term w))

  sourceReopens : (w : Witness) → protected (reopen w) ≡ source w
  sourceReopens w = cong protected (reopenExact w)

  -- The parent already contains its original publication and NextLink
  -- witnesses. Match that very next invitation to the new actual term,
  -- while keeping the protected source read unchanged.
  record Link (parent child : Witness) : Set where
    field
      nextMatches : InvitationMatches (next parent) (Witness.term child)
      sourcePreserved : source parent ≡ source child

  Requirements : Witness → Witness → Set
  Requirements parent child =
    InvitationMatches (next parent) (Witness.term child) ×
    (source parent ≡ source child)

  forward : ∀ {parent child} → Requirements parent child → Link parent child
  forward (match , same) = record
    { nextMatches = match ; sourcePreserved = same }

  backward : ∀ {parent child} → Link parent child → Requirements parent child
  backward link = Link.nextMatches link , Link.sourcePreserved link

  backwardForward : ∀ {parent child} (r : Requirements parent child) →
    backward (forward r) ≡ r
  backwardForward (match , same) = refl

  forwardBackward : ∀ {parent child} (link : Link parent child) →
    forward (backward link) ≡ link
  forwardBackward link = refl

  -- Joint admission is a relation on the actual parent witnesses, not
  -- only on their final encodings. Neither branch is erased.
  Join : Witness → Witness → Witness → Set
  Join left right child = Link left child × Link right child

  joinSourcesAgree : ∀ {left right child} →
    Join left right child → source left ≡ source right
  joinSourcesAgree (l , r) =
    trans (Link.sourcePreserved l) (sym (Link.sourcePreserved r))

  incompatibleSourcesBlockJoin : ∀ {left right child} →
    (source left ≡ source right → ⊥) → Join left right child → ⊥
  incompatibleSourcesBlockJoin different j = different (joinSourcesAgree j)

  -- Finite continuation retains every actual link, including repeated
  -- encodings. The next invitation is a dependent requirement, not a
  -- clock advance. No infinite continuation is assumed.
  data Chain : Witness → Witness → Set where
    retain : ∀ {w} → Chain w w
    extend : ∀ {a b c} → Link a b → Chain b c → Chain a c

  compose : ∀ {a b c} → Chain a b → Chain b c → Chain a c
  compose retain right = right
  compose (extend l rest) right = extend l (compose rest right)

  chainSource : ∀ {a b} → Chain a b → source a ≡ source b
  chainSource retain = refl
  chainSource (extend l rest) = trans (Link.sourcePreserved l) (chainSource rest)


  -- The two seam receipts do not determine every possible collective
  -- relation. A face-sensitive consumer supplies its own proof on the
  -- actual triple. This is the higher-order (trialectic) admission gate.
  module WithCollective
      (FaceEvidence : Witness → Witness → Witness → Set) where

    CollectiveJoin : Witness → Witness → Witness → Set
    CollectiveJoin left right child =
      Join left right child × FaceEvidence left right child

    boundary : ∀ {left right child} →
      CollectiveJoin left right child → Join left right child
    boundary = proj₁

    face : ∀ {left right child} →
      CollectiveJoin left right child → FaceEvidence left right child
    face = proj₂

    noFaceNoJoin : ∀ {left right child} →
      (FaceEvidence left right child → ⊥) →
      CollectiveJoin left right child → ⊥
    noFaceNoJoin absent witness = absent (face witness)

  ----------------------------------------------------------------------
  -- Differentiated composition (DASHI, 14 Dec 2026).
  -- Whole-source equality above is the same-root specialization.
  -- Distinct sources may coexist: agree on shared original IDs and
  -- retain every inherited row. New constitutive evidence is separate.
  -- See the roadmap for Irigaray, Two-Eyed Seeing, Kant/Lacan/Zizek,
  -- and the epistemic-power and attached-face owners.
  ----------------------------------------------------------------------

  module WithSituatedComposition
      (Id : Set) (Value : Id → Set)
      (rows : Payload → (i : Id) → Maybe (Value i))
      (Scope : Set)
      (MayRelay : Witness → Witness → Scope → Set)
      (FaceEvidence : Witness → Witness → Witness → Scope → Set) where

    Rows : Set
    Rows = (i : Id) → Maybe (Value i)

    inherited : Witness → Rows
    inherited w = rows (reopen w)

    Retains : Rows → Rows → Set
    Retains a c = (i : Id) (v : Value i) → a i ≡ just v → c i ≡ just v

    Overlap : Rows → Rows → Set
    Overlap a b = (i : Id) (v w : Value i) →
      a i ≡ just v → b i ≡ just w → v ≡ w

    NoFabricated : Rows → Rows → Rows → Set
    NoFabricated a b c = (i : Id) (v : Value i) →
      c i ≡ just v → (a i ≡ just v) ⊎ (b i ≡ just v)

    justInjective : ∀ {A : Set} {a b : A} → just a ≡ just b → a ≡ b
    justInjective refl = refl

    retainsImplyOverlap : ∀ {a b c : Rows} →
      Retains a c → Retains b c → Overlap a b
    retainsImplyOverlap l r i v w av bw =
      justInjective (trans (sym (l i v av)) (r i w bw))

    mergeCell : ∀ {A : Set} → Maybe A → Maybe A → Maybe A
    mergeCell nothing b = b
    mergeCell (just a) b = just a

    mergeRows : Rows → Rows → Rows
    mergeRows a b i = mergeCell (a i) (b i)

    cellRetainsLeft : ∀ {A : Set} (a b : Maybe A) (v : A) →
      a ≡ just v → mergeCell a b ≡ just v
    cellRetainsLeft nothing b v ()
    cellRetainsLeft (just a) b v eq = eq

    cellRetainsRight : ∀ {A : Set} (a b : Maybe A) (v : A) →
      b ≡ just v →
      ((x y : A) → a ≡ just x → b ≡ just y → x ≡ y) →
      mergeCell a b ≡ just v
    cellRetainsRight nothing b v eq agree = eq
    cellRetainsRight (just a) b v eq agree =
      cong just (agree a v refl eq)

    cellNoFabricated : ∀ {A : Set} (a b : Maybe A) (v : A) →
      mergeCell a b ≡ just v → (a ≡ just v) ⊎ (b ≡ just v)
    cellNoFabricated nothing b v eq = inj₂ eq
    cellNoFabricated (just a) b v eq = inj₁ eq

    mergeRetainsLeft : (a b : Rows) → Retains a (mergeRows a b)
    mergeRetainsLeft a b i v = cellRetainsLeft (a i) (b i) v

    mergeRetainsRight : (a b : Rows) → Overlap a b →
      Retains b (mergeRows a b)
    mergeRetainsRight a b agree i v eq =
      cellRetainsRight (a i) (b i) v eq (agree i)

    mergeNoFabricated : (a b : Rows) → NoFabricated a b (mergeRows a b)
    mergeNoFabricated a b i v = cellNoFabricated (a i) (b i) v

    cellUnique : ∀ {A : Set} (a b c : Maybe A) →
      ((v : A) → a ≡ just v → c ≡ just v) →
      ((v : A) → b ≡ just v → c ≡ just v) →
      ((v : A) → c ≡ just v → (a ≡ just v) ⊎ (b ≡ just v)) →
      c ≡ mergeCell a b
    cellUnique (just a) b c l r exact = l a refl
    cellUnique nothing (just b) c l r exact = r b refl
    cellUnique nothing nothing nothing l r exact = refl
    cellUnique nothing nothing (just c) l r exact with exact c refl
    ... | inj₁ ()
    ... | inj₂ ()

    exactUnionUnique : ∀ {a b c : Rows} →
      Retains a c → Retains b c → NoFabricated a b c →
      (i : Id) → c i ≡ mergeRows a b i
    exactUnionUnique {a} {b} {c} l r exact i =
      cellUnique (a i) (b i) (c i) (l i) (r i) (exact i)

    -- This plan is an exact inherited source union, NOT a new accepted
    -- witness, permission to disclose, or proof of a domain-specific face.
    plan : (a b : Rows) → Overlap a b →
      Σ Rows (λ c → Retains a c × (Retains b c × NoFabricated a b c))
    plan a b agree = mergeRows a b ,
      (mergeRetainsLeft a b ,
        (mergeRetainsRight a b agree , mergeNoFabricated a b))

    record SituatedLink (parent child : Witness) (scope : Scope) : Set where
      field
        nextMatches : InvitationMatches (next parent) (Witness.term child)
        retained : Retains (inherited parent) (inherited child)
        permitted : MayRelay parent child scope

    record SituatedJoin (left right child : Witness) (scope : Scope) : Set where
      field
        leftLink : SituatedLink left child scope
        rightLink : SituatedLink right child scope
        noFabricatedInherited :
          NoFabricated (inherited left) (inherited right) (inherited child)
        collective : FaceEvidence left right child scope

    joinOverlap : ∀ {l r c scope} → SituatedJoin l r c scope →
      Overlap (inherited l) (inherited r)
    joinOverlap j = retainsImplyOverlap
      (SituatedLink.retained (SituatedJoin.leftLink j))
      (SituatedLink.retained (SituatedJoin.rightLink j))

    joinExactUnion : ∀ {l r c scope} → SituatedJoin l r c scope →
      (i : Id) → inherited c i ≡ mergeRows (inherited l) (inherited r) i
    joinExactUnion j = exactUnionUnique
      (SituatedLink.retained (SituatedJoin.leftLink j))
      (SituatedLink.retained (SituatedJoin.rightLink j))
      (SituatedJoin.noFabricatedInherited j)

    blockedOverlap : ∀ {l r c scope} →
      (Overlap (inherited l) (inherited r) → ⊥) →
      SituatedJoin l r c scope → ⊥
    blockedOverlap conflict j = conflict (joinOverlap j)

    blockedLeftUse : ∀ {l r c scope} →
      (MayRelay l c scope → ⊥) → SituatedJoin l r c scope → ⊥
    blockedLeftUse refused j =
      refused (SituatedLink.permitted (SituatedJoin.leftLink j))

    blockedRightUse : ∀ {l r c scope} →
      (MayRelay r c scope → ⊥) → SituatedJoin l r c scope → ⊥
    blockedRightUse refused j =
      refused (SituatedLink.permitted (SituatedJoin.rightLink j))

    blockedCollective : ∀ {l r c scope} →
      (FaceEvidence l r c scope → ⊥) → SituatedJoin l r c scope → ⊥
    blockedCollective refused j = refused (SituatedJoin.collective j)

    -- Every hop must pay its own scope; never derive permission by
    -- transitivity of source agreement. Missing evidence is not refusal.
    data SituatedChain : Witness → Witness → Set where
      stay : ∀ {w} → SituatedChain w w
      hop : ∀ {a b c} (scope : Scope) →
        SituatedLink a b scope → SituatedChain b c → SituatedChain a c

    chainRetains : ∀ {a b} → SituatedChain a b →
      Retains (inherited a) (inherited b)
    chainRetains stay i v eq = eq
    chainRetains (hop scope link rest) i v eq =
      chainRetains rest i v (SituatedLink.retained link i v eq)


  ----------------------------------------------------------------------
  -- Selective reopening (DASHI extension, 14 Dec 2026).
  -- Reuse the consumer kernel order; no cryptographic or external
  -- permission inference. The policy must include relevant side
  -- information, and the observed response includes its status.
  ----------------------------------------------------------------------

  module WithSelectiveReopening
      {Recipient Scope PolicyView Outcome : Set}
      (recipient : Recipient) (scope : Scope)
      (permittedView : Witness → PolicyView)
      (payloadQuery : Payload → Outcome)
      (MayObserve : Recipient → Scope → Witness → Set)
      (Checked : (w : Witness) → Outcome → Set) where

    demand : Witness → Outcome
    demand w = payloadQuery (reopen w)

    demandExact : (w : Witness) →
      demand w ≡ payloadQuery (payloadOf (Witness.term w))
    demandExact w = cong payloadQuery (reopenExact w)

    NoExtra : ∀ {Surface : Set} → (Witness → Surface) → Set
    NoExtra observe = Descent.ConsumerSufficient permittedView observe

    Permissible : Set
    Permissible = NoExtra demand

    record ReleasePlan (Surface : Set) : Set where
      field
        observe : Witness → Surface
        noExtra : NoExtra observe
        sufficient : Descent.ConsumerSufficient observe demand

    planRequiresPolicy : ∀ {Surface : Set} → ReleasePlan Surface → Permissible
    planRequiresPolicy p x y same =
      ReleasePlan.sufficient p x y (ReleasePlan.noExtra p x y same)

    minimumPlan : Permissible → ReleasePlan Outcome
    minimumPlan allowed = record
      { observe = demand ; noExtra = allowed
      ; sufficient = Descent.consumerObserverIsSufficient demand }

    minimumBelowEveryPlan : ∀ {Surface : Set} (p : ReleasePlan Surface) →
      Descent.ConsumerSufficient (ReleasePlan.observe p) demand
    minimumBelowEveryPlan p = ReleasePlan.sufficient p

    impossibleDemand : Descent.ConsumerNonDescentWitness permittedView demand →
      ∀ {Surface : Set} → ReleasePlan Surface → ⊥
    impossibleDemand collision p =
      Descent.nonDescentWitnessBlocksSufficiency collision (planRequiresPolicy p)

    -- A deterministic joint transcript must fit the SAME policy,
    -- including the prior disclosed history. Independent per-query
    -- policies cannot be silently combined into a stronger grant.
    pairSafe : ∀ {A B : Set} {a : Witness → A} {b : Witness → B} →
      NoExtra a → NoExtra b → NoExtra (λ w → a w , b w)
    pairSafe {a = a} {b = b} left right x y same =
      cong₂ _,_ (left x y same) (right x y same)

    pairSafeLeft : ∀ {A B : Set} {a : Witness → A} {b : Witness → B} →
      NoExtra (λ w → a w , b w) → NoExtra a
    pairSafeLeft safe x y same = cong proj₁ (safe x y same)

    pairSafeRight : ∀ {A B : Set} {a : Witness → A} {b : Witness → B} →
      NoExtra (λ w → a w , b w) → NoExtra b
    pairSafeRight safe x y same = cong proj₂ (safe x y same)

    adaptiveSafe : ∀ {A B : Set} (old : Witness → A)
      (new : A → Witness → B) → NoExtra old →
      ((h : A) → NoExtra (new h)) →
      NoExtra (λ w → old w , new (old w) w)
    adaptiveSafe old new oldSafe newSafe x y same =
      cong₂ _,_ oldEq
        (trans (newSafe (old x) x y same)
          (cong (λ h → new h y) oldEq))
      where
      oldEq : old x ≡ old y
      oldEq = oldSafe x y same

    -- Explicit response status is observable too; do not hide it
    -- from the policy by proving only the successful answer safe.
    response : (Witness → Bool) → Witness → Maybe Outcome
    response gate w with gate w
    ... | true = just (demand w)
    ... | false = nothing

    responseSafe : (gate : Witness → Bool) →
      NoExtra gate → Permissible → NoExtra (response gate)
    responseSafe gate gateSafe answerSafe x y same
      with gate x | gate y | gateSafe x y same
    ... | true | true | refl = cong just (answerSafe x y same)
    ... | false | false | refl = refl

    -- This receipt stays in the trusted reconstruction context.
    -- The returned value is not a public proof object or ZKP.
    -- Access, actual checking and information sufficiency are distinct.
    record AuthorizedAnswer (w : Witness) : Set where
      field
        grant : MayObserve recipient scope w
        actualCheck : Checked w (demand w)
        safePlan : Permissible

    disclose : (w : Witness) → AuthorizedAnswer w → Outcome
    disclose w receipt = demand w

    discloseExact : (w : Witness) (receipt : AuthorizedAnswer w) →
      disclose w receipt ≡ payloadQuery (payloadOf (Witness.term w))
    discloseExact w receipt = demandExact w

    blockedAccess : ∀ {w} → (MayObserve recipient scope w → ⊥) →
      AuthorizedAnswer w → ⊥
    blockedAccess refused receipt = refused (AuthorizedAnswer.grant receipt)

    blockedCheck : ∀ {w} → (Checked w (demand w) → ⊥) →
      AuthorizedAnswer w → ⊥
    blockedCheck refused receipt = refused (AuthorizedAnswer.actualCheck receipt)

    blockedPolicy : ∀ {w} → (Permissible → ⊥) →
      AuthorizedAnswer w → ⊥
    blockedPolicy refused receipt = refused (AuthorizedAnswer.safePlan receipt)


    -- Bind the observed success/failure gate to actual evidence.
    -- This is a conservative broker: the proposed demand and the
    -- complete optional response must both respect the fixed policy.
    record AuthorizedBroker : Set where
      field
        gate : Witness → Bool
        gateSafe : NoExtra gate
        answerSafe : Permissible
        sound : (w : Witness) → gate w ≡ true →
          MayObserve recipient scope w × Checked w (demand w)

    publish : AuthorizedBroker → Witness → Maybe Outcome
    publish broker = response (AuthorizedBroker.gate broker)

    publishSafe : (broker : AuthorizedBroker) → NoExtra (publish broker)
    publishSafe broker = responseSafe (AuthorizedBroker.gate broker)
      (AuthorizedBroker.gateSafe broker) (AuthorizedBroker.answerSafe broker)

    successGate : (gate : Witness → Bool) (w : Witness) (o : Outcome) →
      response gate w ≡ just o → gate w ≡ true
    successGate gate w o with gate w
    ... | true = λ _ → refl
    ... | false = λ ()

    successValue : (gate : Witness → Bool) (w : Witness) (o : Outcome) →
      response gate w ≡ just o → demand w ≡ o
    successValue gate w o with gate w
    ... | true = λ { refl → refl }
    ... | false = λ ()

    publishedAnswerRequiresEvidence :
      (broker : AuthorizedBroker) (w : Witness) (o : Outcome) →
      publish broker w ≡ just o →
      MayObserve recipient scope w × Checked w o
    publishedAnswerRequiresEvidence broker w o eq =
      proj₁ receipts , subst (Checked w) valueEq (proj₂ receipts)
      where
      receipts : MayObserve recipient scope w × Checked w (demand w)
      receipts = AuthorizedBroker.sound broker w
        (successGate (AuthorizedBroker.gate broker) w o eq)
      valueEq : demand w ≡ o
      valueEq = successValue (AuthorizedBroker.gate broker) w o eq

    -- Necessary status condition for ANY policy-safe optional response.
    present : Maybe Outcome → Bool
    present nothing = false
    present (just _) = true

    statusExact : (gate : Witness → Bool) (w : Witness) →
      present (response gate w) ≡ gate w
    statusExact gate w with gate w
    ... | true = refl
    ... | false = refl

    safeResponseRequiresSafeStatus : (gate : Witness → Bool) →
      NoExtra (response gate) → NoExtra gate
    safeResponseRequiresSafeStatus gate safe x y same =
      trans (sym (statusExact gate x))
        (trans (cong present (safe x y same)) (statusExact gate y))


    -- Paper 11 crosswalk: complete policy-fibre acquisition is stronger
    -- than checking one witness. A safe answer need not require the
    -- demand to descend globally on fibres that will never answer.
    FibreReady : Witness → Set
    FibreReady w = (v : Witness) → permittedView v ≡ permittedView w →
      MayObserve recipient scope v ×
      (Checked v (demand v) × (demand v ≡ demand w))

    readyTransport : ∀ {x y} → permittedView x ≡ permittedView y →
      FibreReady x → FibreReady y
    readyTransport {x} {y} same ready v eq =
      let r = ready v (trans eq (sym same))
          s = ready y (sym same)
      in proj₁ r , (proj₁ (proj₂ r) ,
        trans (proj₂ (proj₂ r)) (sym (proj₂ (proj₂ s))))

    record ConditionalBroker : Set where
      field
        result : Witness → Maybe Outcome
        safe : NoExtra result
        sound : (w : Witness) (o : Outcome) → result w ≡ just o →
          MayObserve recipient scope w × (Checked w o × (demand w ≡ o))

    conditionalSuccessRequiresFibre :
      (broker : ConditionalBroker) (w : Witness) (o : Outcome) →
      ConditionalBroker.result broker w ≡ just o → FibreReady w
    conditionalSuccessRequiresFibre broker w o success v same =
      let a = ConditionalBroker.sound broker w o success
          b = ConditionalBroker.sound broker v o
            (trans (ConditionalBroker.safe broker v w same) success)
      in proj₁ b ,
        (subst (Checked v) (sym (proj₂ (proj₂ b))) (proj₁ (proj₂ b)) ,
         trans (proj₂ (proj₂ b)) (sym (proj₂ (proj₂ a))))

    -- A total decision of the complete fibre is a supplied hypothesis,
    -- not a free or polynomial acquisition procedure. UNKNOWN must
    -- never be interpreted as the negative branch of this decision.
    module WithFibreDecision
      (decide : (w : Witness) → FibreReady w ⊎ (FibreReady w → ⊥)) where

      release : Witness → Maybe Outcome
      release w with decide w
      ... | inj₁ _ = just (demand w)
      ... | inj₂ _ = nothing

      releaseSafe : NoExtra release
      releaseSafe x y same with decide x | decide y
      ... | inj₁ a | inj₁ b =
        cong just (proj₂ (proj₂ (b x same)))
      ... | inj₁ a | inj₂ b = ⊥-elim (b (readyTransport same a))
      ... | inj₂ a | inj₁ b = ⊥-elim (a (readyTransport (sym same) b))
      ... | inj₂ a | inj₂ b = refl

      releaseSound : (w : Witness) (o : Outcome) → release w ≡ just o →
        MayObserve recipient scope w × (Checked w o × (demand w ≡ o))
      releaseSound w o with decide w
      ... | inj₁ a = λ { refl →
        let r = a w refl in proj₁ r , (proj₁ (proj₂ r) , refl) }
      ... | inj₂ _ = λ ()

      maximal : (w : Witness) → FibreReady w → release w ≡ just (demand w)
      maximal w ready with decide w
      ... | inj₁ _ = refl
      ... | inj₂ no = ⊥-elim (no ready)

      broker : ConditionalBroker
      broker = record { result = release ; safe = releaseSafe ; sound = releaseSound }

      dominates : (other : ConditionalBroker) (w : Witness) (o : Outcome) →
        ConditionalBroker.result other w ≡ just o → release w ≡ just o
      dominates other w o success =
        trans (maximal w (conditionalSuccessRequiresFibre other w o success))
          (cong just (proj₂ (proj₂ (ConditionalBroker.sound other w o success))))


    -- Existing relational world planner, specialized to retained relay
    -- witnesses. DASHI extension: public experiment planning and selective
    -- disclosure share the same declared policy and live-world fibre.
    -- This is a support-level statement, not probabilistic noninterference
    -- or authorization to perform a physical intervention.
    module WithRelationalExperiments {Experiment Observation : Set}
      (system : Relational.RelationalExperimentSystem Witness Experiment Observation)
      where

      Predicts : Witness → Experiment → Observation → Set
      Predicts = Relational.predicts system

      Closed : (Witness → Set) → Set
      Closed live = ∀ x y → live x → live y → demand x ≡ demand y

      Refined : (Witness → Set) → Experiment → Observation → Witness → Set
      Refined = Relational.RefineByOutcome system

      -- All realizable outcome fibres close iff no demand-disagreeing
      -- pair of live witnesses has a common predicted observation.
      OneShotCloses : (Witness → Set) → Experiment → Set
      OneShotCloses live e = (o : Observation) → Closed (Refined live e o)

      SharedOutcomeAgreement : (Witness → Set) → Experiment → Set
      SharedOutcomeAgreement live e =
        (x y : Witness) (o : Observation) →
        live x → live y → Predicts x e o → Predicts y e o →
        demand x ≡ demand y

      oneShotToAgreement : ∀ {live e} →
        OneShotCloses live e → SharedOutcomeAgreement live e
      oneShotToAgreement closes x y o lx ly px py =
        closes o x y (lx , px) (ly , py)

      agreementToOneShot : ∀ {live e} →
        SharedOutcomeAgreement live e → OneShotCloses live e
      agreementToOneShot agree o x y lx ly =
        agree x y o (proj₁ lx) (proj₁ ly) (proj₂ lx) (proj₂ ly)

      oneShotPlan : ∀ {live e} → OneShotCloses live e →
        Relational.SequentialRelationalPlan system demand live
      oneShotPlan {e = e} closes =
        Relational.runThen e (λ o possible →
          Relational.closeRelationalConsumer (closes o))

      -- A conclusion on a refined fibre needs an actual compatible
      -- witness to avoid vacuous closure on an impossible outcome.
      realisedConclusion : ∀ {live e o} →
        Relational.RelationalOutcomePossible system live e o →
        Closed (Refined live e o) →
        Σ Outcome (λ value → (w : Witness) →
          Refined live e o w → demand w ≡ value)
      realisedConclusion (w , receipt) closes =
        demand w , λ v lv → closes v w lv receipt

      -- Each declared public experiment has the same outcome support
      -- on policy-equivalent worlds. Real observations may be set-valued.
      Total : Set
      Total = (w : Witness) (e : Experiment) →
        Σ Observation (Predicts w e)

      PolicySupport : Set
      PolicySupport = (x y : Witness) (e : Experiment) (o : Observation) →
        permittedView x ≡ permittedView y →
        Predicts x e o → Predicts y e o

      -- An adaptive, guaranteed consumer-closing plan cannot separate a
      -- protected distinction using only policy-support-safe probes.
      -- The proof follows one common possible observation at every node.
      publicPlanRequiresDescent :
        Total → PolicySupport → ∀ {live} →
        Relational.SequentialRelationalPlan system demand live →
        (x y : Witness) → live x → live y →
        permittedView x ≡ permittedView y → demand x ≡ demand y
      publicPlanRequiresDescent total support
        (Relational.closeRelationalConsumer closes) x y lx ly same =
        closes x y lx ly
      publicPlanRequiresDescent total support
        (Relational.runThen e next) x y lx ly same
        with total x e
      ... | o , px =
        publicPlanRequiresDescent total support
          (next o (x , lx , px)) x y
          (lx , px) (ly , support x y e o same px) same

      blockedPublicPlan : Total → PolicySupport → ∀ {live} →
        (x y : Witness) → live x → live y →
        permittedView x ≡ permittedView y →
        (demand x ≡ demand y → ⊥) →
        Relational.SequentialRelationalPlan system demand live → ⊥
      blockedPublicPlan total support x y lx ly same different plan =
        different (publicPlanRequiresDescent total support plan x y lx ly same)


      -- Endpoint demand pull / forward outcome support, specialized from
      -- dashiRTX #6 and the original relational experiment planner.
      -- The predicate adjunction is possibilistic, not a probability law.
      PushSupport : (Witness → Set) → Experiment → Observation → Set
      PushSupport live e = Relational.RelationalOutcomePossible system live e

      PullAll : Experiment → (Observation → Set) → Witness → Set
      PullAll e target w = (o : Observation) → Predicts w e o → target o

      pushContainedToPull :
        ∀ {live e target} →
        ((o : Observation) → PushSupport live e o → target o) →
        (w : Witness) → live w → PullAll e target w
      pushContainedToPull contained w lw o predicted =
        contained o (w , (lw , predicted))

      pullContainedToPush :
        ∀ {live e target} →
        ((w : Witness) → live w → PullAll e target w) →
        (o : Observation) → PushSupport live e o → target o
      pullContainedToPush contained o (w , (lw , predicted)) =
        contained w lw o predicted

      -- Two readouts reuse the same original witness. A joint observation
      -- relation is supplied: marginal feasibility cannot fabricate joint
      -- feasibility, especially with shared nuisance or sample histories.
      module WithJointReadout (e f : Experiment)
        (Joint : Witness → Observation → Observation → Set)
        (leftSound : ∀ w a b → Joint w a b → Predicts w e a)
        (rightSound : ∀ w a b → Joint w a b → Predicts w f b) where

        JointFibre : (Witness → Set) → Observation → Observation → Witness → Set
        JointFibre live a b w = live w × Joint w a b

        jointRestrictsLeft : ∀ {live a b w} →
          JointFibre live a b w → Refined live e a w
        jointRestrictsLeft {a = a} {b = b} {w = w} (lw , j) =
          lw , leftSound w a b j

        jointRestrictsRight : ∀ {live a b w} →
          JointFibre live a b w → Refined live f b w
        jointRestrictsRight {a = a} {b = b} {w = w} (lw , j) =
          lw , rightSound w a b j

        jointConclusion : ∀ {live a b} →
          Σ Witness (JointFibre live a b) →
          Closed (JointFibre live a b) →
          Σ Outcome (λ value → (w : Witness) →
            JointFibre live a b w → demand w ≡ value)
        jointConclusion (w , lw) closes =
          demand w , λ v lv → closes v w lv lw

    -- Reuse the original CI region geometry, with sampling validity
    -- supplied separately. This theorem transports containment, NOT a
    -- confidence level, truth of a hypothesis, or probability coverage.
    module WithIntervalFibre {Parameter : Set}
      (order : CI.OrderedIntervalGeometry Parameter)
      (estimand : Witness → Parameter) where

      IntervalFibre : CI.ConfidenceInterval order →
        (Witness → Set) → Witness → Set
      IntervalFibre interval live w = live w × CI.Within interval (estimand w)

      intervalRestricts : ∀ {interval live w} →
        IntervalFibre interval live w → live w
      intervalRestricts = proj₁

      pullRegion : ∀ {interval live} {region : Parameter → Set} →
        CI.IntervalContainedIn interval region →
        (w : Witness) → IntervalFibre interval live w → region (estimand w)
      pullRegion contained w refined = contained (proj₂ refined)

      -- Same source for all estimands; no multiplication of marginal
      -- confidence levels. Joint sampling coverage is a separate receipt.
      jointIntervalRegion : ∀ {a b live} {left right : Parameter → Set} →
        CI.IntervalContainedIn a left → CI.IntervalContainedIn b right →
        (w : Witness) →
        IntervalFibre a (IntervalFibre b live) w →
        left (estimand w) × right (estimand w)
      jointIntervalRegion left right w ((lw , bw) , aw) =
        left aw , right bw
