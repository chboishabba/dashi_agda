module DASHI.Philosophy.GeneratedRelationalCompletionExact where

-- Johl Brown / DASHI, ChatGPT-assisted, 2026-12-13.
-- Native extension of the existing retained packet, dialectic XY/Z,
-- reflection/trace, pants and trialectic owners. See the accompanying
-- GeneratedRelationalCompletion20261213 ledger for source boundaries.
-- Lacan / Žižek: the freely adjoined guarantee is a comparison with the
-- fantasy of a complete Other, NOT the definition of the symbolic Other.
-- Irigaray, This Sex Which Is Not One (1985 English ed., ISBN 9780801493317).
-- Bartlett, Marshall & Marshall (2012), DOI 10.1007/s13412-012-0086-8;
-- Kimmerer, Braiding Sweetgrass (2013); Jungić, DOI 10.5206/mt.v2i1.15186.
-- Cokwe Sona tradition; Rambane & Mashige pp.194–195 fig.3;
-- Gerdes, Drawings from Angola (2007), p.10, as in existing Sona owner.
-- Crenshaw, Mapping the Margins (1991), DOI 10.2307/1229039;
-- McCall, The Complexity of Intersectionality (2005), DOI 10.1086/426800.
-- No cultural authority, permission or historical mathematical theorem is
-- inferred from these synthetic formal constructions.

open import DASHI.Core.Prelude
open import Agda.Primitive using (Level; _⊔_)
import DASHI.Reasoning.CoherentUniversalInhabitationExact as U
import DASHI.Philosophy.CoherentExistentialCompletionExact as E
import DASHI.Reasoning.CoherentRetainedPacketExact as Packet
import DASHI.Reasoning.DialecticXYInteractionZTransportExact as XY
import DASHI.Reasoning.TrialecticReflectionSynthesisTransportExact as Step
import DASHI.Reasoning.TrialecticKernel5ReflectionCodecExact as R
import DASHI.Reasoning.Trialectic369DyadicLocalComplementFactorizationExact as L
import DASHI.Codec.TriadicPAdicCodec as K
import DASHI.Reasoning.TypedHyperfabricPantsGluingBridgeExact as Pants
import DASHI.Reasoning.TypedHyperfabricCore as H
import DASHI.Reasoning.TrialecticProductiveJoinDescentExact as Trial
import DASHI.Reasoning.TrialecticNativeSeamCompositionExact as Weld
import DASHI.Reasoning.RelationalBranchCobordismGeometry as Branch
import DASHI.Philosophy.ConditionalPredicationTrialecticAcquisitionExact as Pred
import DASHI.Core.QueryFactorisationSufficiency as Query
import DASHI.Core.IrigarayLabialRelationalCarrierExact as I
import DASHI.Core.IrigarayContactRelationalRechartExact as Contact
import DASHI.Core.BinaryInteractionNonseparabilityExact as Interaction
import DASHI.Culture.KimmererTwoEyedSeeingInterpretationBoundaryExact as Two
import DASHI.Culture.IndigenousKnowledgeStoryTwoEyedSeeingBidiExact as IK
import DASHI.Culture.KimmererBraidingAcknowledgement as Kimmerer
import DASHI.Combinatorics.Sona369RecurrenceReciprocityExact as Sona
import DASHI.Combinatorics.Sona369SituatedDialecticWeldExact as SonaW
import DASHI.Combinatorics.Sona369TransitionFibreExact as SonaT
import DASHI.Combinatorics.Sona369RabbitNarrativeExact as Rabbit
import DASHI.Reasoning.LacanZizekIdeologyBridge as LZ
import DASHI.Core.CoarseFineRelativeFibreExact as CF
import DASHI.Core.IntersectionalNonFactorability as NF
import DASHI.Core.McCallCategoryStrategyBoundaryExact as McCall
import DASHI.Reasoning.KantZizekTranscendentalIllusionBridge as KantZ
import DASHI.Reasoning.LacanSignifierSubjectCore as Lacan
import DASHI.Philosophy.JustifiedRefusal as Refusal

------------------------------------------------------------------------
-- A positive-arity, evidence-indexed grammar. The operations are
-- RELATIONS with witnesses, not an arbitrary total selector.
-- Excluding nullary operations alone is insufficient: a unary constant
-- can still fabricate a star. The invariant theorem is the actual guard.
------------------------------------------------------------------------
module Grammar {l : Level} (X : Set l)
    (Seed : X → Set l) (Unary : X → X → Set l)
    (Binary : X → X → X → Set l) where

  data Generated : X → Set l where
    origin : ∀ {x} → Seed x → Generated x
    transform : ∀ {x y} → Unary x y → Generated x → Generated y
    combine : ∀ {x y z} → Binary x y z →
      Generated x → Generated y → Generated z

  sourceAncestor : ∀ {x} → Generated x → Σ X Seed
  sourceAncestor (origin {x} evidence) = x , evidence
  sourceAncestor (transform op g) = sourceAncestor g
  sourceAncestor (combine op g h) = sourceAncestor g

  invariant : (P : X → Set l) →
    (∀ {x} → Seed x → P x) →
    (∀ {x y} → Unary x y → P x → P y) →
    (∀ {x y z} → Binary x y z → P x → P y → P z) →
    ∀ {x} → Generated x → P x
  invariant P s u b (origin evidence) = s evidence
  invariant P s u b (transform op g) = u op (invariant P s u b g)
  invariant P s u b (combine op g h) =
    b op (invariant P s u b g) (invariant P s u b h)

  -- Existing induction principle already proves least closure under
  -- the supplied grammar. Expose the actual closure predicate, not a
  -- second generation calculus.
  record Closed (P : X → Set l) : Set l where
    field
      includesSeed : ∀ {x} → Seed x → P x
      underUnary : ∀ {x y} → Unary x y → P x → P y
      underBinary : ∀ {x y z} → Binary x y z → P x → P y → P z

  generatedClosed : Closed Generated
  generatedClosed = record
    { includesSeed = origin ; underUnary = transform ; underBinary = combine }

  leastClosed : (P : X → Set l) → Closed P → ∀ {x} → Generated x → P x
  leastClosed P c = invariant P (Closed.includesSeed c)
    (Closed.underUnary c) (Closed.underBinary c)

------------------------------------------------------------------------
-- Exact surrogate guarantee theorem, using the original completion API.
-- Root reachability suffices (strong connectivity is not needed).
------------------------------------------------------------------------
module Surrogate {Context : Set} {Arrow : Context → Context → Set}
    {F : Context → Set} (D : U.ContextDiagram Context Arrow F) where
  module A = E.AdjoinOne D

  starPath : ∀ {c d} (p : U.TransportPath Arrow c d) →
    U.pathMap A.liftedDiagram p (inj₂ tt) ≡ inj₂ tt
  starPath U.stay = refl
  starPath (U.step a p) = starPath p

  rootMustBeStar : (absent : U.UniversalExists D → ⊥)
    (s : U.UniversalExists A.liftedDiagram) (root : Context)
    (paths : (c : Context) → U.TransportPath Arrow root c) →
    U.choose s root ≡ inj₂ tt
  rootMustBeStar absent s root paths with U.choose s root in eq
  ... | inj₁ x = ⊥-elim
    (A.M.rootNovelty A.oldEmbedding absent s root paths x (sym eq))
  ... | inj₂ tt = refl

  onlySurrogateAt : (absent : U.UniversalExists D → ⊥)
    (s : U.UniversalExists A.liftedDiagram) (root : Context)
    (paths : (c : Context) → U.TransportPath Arrow root c)
    (c : Context) → U.choose s c ≡ inj₂ tt
  onlySurrogateAt absent s root paths c =
    trans (sym (U.pathCoherence s (paths c)))
      (trans (cong (U.pathMap A.liftedDiagram (paths c))
        (rootMustBeStar absent s root paths)) (starPath (paths c)))

------------------------------------------------------------------------
-- Concrete generated packet versus unrelated star. Existing Sign is a
-- codec of nonempty binary subsets, not a newly invented truth semantics.
------------------------------------------------------------------------
Candidate : Set
Candidate = U.Sign ⊎ ⊤

data SignSeed : Candidate → Set where
  originalMinus : SignSeed (inj₁ U.negative)
  originalPlus : SignSeed (inj₁ U.positive)

data SignUnary : Candidate → Candidate → Set where
  reflectSign : (s : U.Sign) →
    SignUnary (inj₁ s) (inj₁ (U.reverseSign s))

data SignBinary : Candidate → Candidate → Candidate → Set where
  joinOpposition : SignBinary (inj₁ U.negative) (inj₁ U.positive)
    (inj₁ U.neutral)
  joinReversed : SignBinary (inj₁ U.positive) (inj₁ U.negative)
    (inj₁ U.neutral)

module G = Grammar Candidate SignSeed SignUnary SignBinary

generatedNeutral : G.Generated (inj₁ U.neutral)
generatedNeutral = G.combine joinOpposition
  (G.origin originalMinus) (G.origin originalPlus)

HasSourcePacket : Candidate → Set
HasSourcePacket (inj₁ s) = Σ Bool (Packet.signMember s)
HasSourcePacket (inj₂ tt) = ⊥

sourceSeed : ∀ {x} → SignSeed x → HasSourcePacket x
sourceSeed originalMinus = Packet.signNonempty U.negative
sourceSeed originalPlus = Packet.signNonempty U.positive

sourceUnary : ∀ {x y} → SignUnary x y →
  HasSourcePacket x → HasSourcePacket y
sourceUnary (reflectSign s) (x , p) =
  U.flip x , Packet.signForward U.ca s x p

sourceBinary : ∀ {x y z} → SignBinary x y z →
  HasSourcePacket x → HasSourcePacket y → HasSourcePacket z
sourceBinary joinOpposition p q = Packet.signNonempty U.neutral
sourceBinary joinReversed p q = Packet.signNonempty U.neutral

generatedHasSource : ∀ {x} → G.Generated x → HasSourcePacket x
generatedHasSource = G.invariant HasSourcePacket sourceSeed sourceUnary sourceBinary

starNotGenerated : G.Generated (inj₂ tt) → ⊥
starNotGenerated = generatedHasSource

-- Not merely nonempty: the exact compound retains both oppositions,
-- and its coherent packet admits no globally coherent atomic choice.
generatedCompound : Packet.B.CoherentPacket
generatedCompound = Packet.binaryCompound

compoundNoAtomicChoice : Packet.B.CoherentSelector generatedCompound → ⊥
compoundNoAtomicChoice = Packet.binaryCompoundNoSelector

------------------------------------------------------------------------
-- Existing synthesis geometry: a declared XY interaction rule plus
-- exact trace, not a forced universal Z or an overwritten residual.
------------------------------------------------------------------------
record NativeStep (rule : XY.DialecticInteractionRule)
    (before : L.Kernel5) : Set where
  field
    result : L.Kernel5 × K.Kernel 3
    generatedByRule : result ≡ Step.stepWithTrace rule before
    exactReopening : Step.reopen result ≡ before
    directedPreserved :
      R.ReflectionChart.residual (R.encode (proj₁ result)) ≡
      R.ReflectionChart.residual (R.encode before)

nativeStep : (rule : XY.DialecticInteractionRule) (k : L.Kernel5) →
  NativeStep rule k
nativeStep rule k = record
  { result = Step.stepWithTrace rule k
  ; generatedByRule = refl
  ; exactReopening = Step.reopenExact rule k
  ; directedPreserved =
      trans (cong R.ReflectionChart.residual (Step.ruleCommutes rule k))
        (Step.ruleKeepsDirected rule (R.encode k))
  }

-- A seam can only be attached with the original full InterfaceMatch,
-- and the independent face is an input witness, never derived from
-- three edges or from the existence of a seam.
record NativeEncounter {Vertex Edge View : Set}
    {fabric : H.TypedHyperfabric Vertex Edge}
    (section : H.GlobalSection fabric)
    (rule : XY.DialecticInteractionRule) (before : L.Kernel5)
    (face : Trial.TrialecticDescentState View) : Set₁ where
  field
    stepReceipt : NativeStep rule before
    seamReceipt : Pants.HyperfabricPantsGluing {fabric = fabric} section
    retainedFace : Trial.TrialecticDescentState View
    exactFace : retainedFace ≡ face

assembleEncounter : ∀ {Vertex Edge View : Set}
  {fabric : H.TypedHyperfabric Vertex Edge}
  {section : H.GlobalSection fabric} →
  (rule : XY.DialecticInteractionRule) (before : L.Kernel5)
  (face : Trial.TrialecticDescentState View) →
  Pants.HyperfabricPantsGluing {fabric = fabric} section →
  NativeEncounter section rule before face
assembleEncounter rule before face seam = record
  { stepReceipt = nativeStep rule before
  ; seamReceipt = seam
  ; retainedFace = face
  ; exactFace = refl
  }

-- The old assembly accepts independently supplied receipts. This stronger
-- constructor instead builds the actual incidence-compatible section from
-- the native source and the ENTIRE productive trialectic state.
module SameObject (View : Set) where
  module W = Weld.Productive View

  build : (rule : XY.DialecticInteractionRule) (k : L.Kernel5)
    (face : Trial.TrialecticDescentState View)
    (channel : W.Payload → Branch.BranchChannel) →
    NativeEncounter (W.section rule (k , face)) rule k face
  build rule k face channel =
    assembleEncounter rule k face (W.glueSection (W.section rule (k , face)) channel)

  -- This relates the old receipt to the actual output of the new section,
  -- rather than relying on equality of receipt names or types alone.
  resultIsActual : (rule : XY.DialecticInteractionRule) (k : L.Kernel5)
    (face : Trial.TrialecticDescentState View)
    (channel : W.Payload → Branch.BranchChannel) →
    NativeStep.result (NativeEncounter.stepReceipt (build rule k face channel)) ≡
    proj₁ (H.vertexValue (W.section rule (k , face)) W.output)
  resultIsActual rule k face channel = refl

  faceIsActual : (rule : XY.DialecticInteractionRule) (k : L.Kernel5)
    (face : Trial.TrialecticDescentState View)
    (channel : W.Payload → Branch.BranchChannel) →
    NativeEncounter.retainedFace (build rule k face channel) ≡
    proj₂ (H.vertexValue (W.section rule (k , face)) W.output)
  faceIsActual rule k face channel = refl

noEdgeOnlyFace :
  Query.FactorsThrough Pred.faceQuestions Pred.edges Pred.faceQuestion → ⊥
noEdgeOnlyFace = Pred.edgesDoNotDetermineFace

------------------------------------------------------------------------
-- A shared observation does not acquire authority to erase residuals.
-- Actual earlier witnesses, not merely names of authors.
------------------------------------------------------------------------
contactIsNotEndpointSum :
  Interaction.NonseparableAdditiveInteraction I.labialContactSurface
contactIsNotEndpointSum = Contact.contactNonseparability

reciprocalContact : I.Contact I.lipB I.lipA
reciprocalContact = Contact.contactReversesReciprocally

irigarayNeitherNotForcedOne :
  I.forcedReadingAdmitted I.neitherOneNorTwo I.forceAsOne ≡ false
irigarayNeitherNotForcedOne = I.neitherRejectsForcedOne

irigarayNeitherNotForcedTwo :
  I.forcedReadingAdmitted I.neitherOneNorTwo I.forceAsTwo ≡ false
irigarayNeitherNotForcedTwo = I.neitherRejectsForcedTwo

twoEyedProvenanceNotFused :
  NF.FactorsThrough Two.observeKnowledgeHistory Two.provenance → ⊥
twoEyedProvenanceNotFused = Two.sharedObservationDoesNotRecoverProvenance

-- The existing synthetic pair retains place, history, custodial/research
-- authority, permission and obligation as separate coordinates.
coordinatedKnowledge : IK.TwoEyedCoordination
coordinatedKnowledge = IK.canonicalTwoEyedMedicinalCoordination

contentCannotAuthorize :
  NF.FactorsThrough IK.extractedProposition IK.authority → ⊥
contentCannotAuthorize = IK.propositionCannotRecoverAuthority

contentCannotGrantPermission :
  NF.FactorsThrough IK.extractedProposition IK.permission → ⊥
contentCannotGrantPermission = IK.propositionCannotRecoverPermission

contentCannotEraseObligation :
  NF.FactorsThrough IK.extractedProposition IK.obligation → ⊥
contentCannotEraseObligation = IK.propositionCannotRecoverObligation

braidingAcknowledgement : Kimmerer.KimmererBraidingAcknowledgement
braidingAcknowledgement = Kimmerer.canonicalKimmererBraidingAcknowledgement

-- Sona recurrence and directed reciprocity: same gift or unordered pair
-- is insufficient for a return/outcome consumer.
giftNotReturn : CF.FineSensitiveConsumer Sona.giftReopening Sona.returnMode
giftNotReturn = Sona.sameGiftDifferentReturn

pairNotOutcome : CF.FineSensitiveConsumer Sona.requestReopening Sona.outcome
pairNotOutcome = Sona.pairDoesNotDetermineOutcome

intersectionalResidual :
  NF.NonFactorabilityWitness NF.flatProjection NF.relationalOutcome
intersectionalResidual = NF.canonicalIntersectionalNonFactorability

-- Any post-map, including a constant guarantee, preserves the collision.
guaranteeCannotRecoverIntersection :
  NF.FactorsThrough (λ (s : NF.SituatedState) → tt) NF.relationalOutcome → ⊥
guaranteeCannotRecoverIntersection =
  NF.canonicalRechartingCannotRepairMissingRelation (λ _ → tt)

categoryChangeRequiresReceipt : McCall.CategoryStrategyBoundary
categoryChangeRequiresReceipt = McCall.canonicalCategoryStrategyBoundary

regulativeNotGuarantor : KantZ.BigOtherRegulativeBridge.omniscientGuarantorConstituted
  KantZ.canonicalBigOtherRegulativeBridge ≡ false
regulativeNotGuarantor = refl

noOmniscientPerson : Lacan.LacanSignifierSubjectAuthorityBoundary.bigOtherIsOmniscientPerson
  Lacan.canonicalLacanSignifierSubjectAuthorityBoundary ≡ false
noOmniscientPerson = refl

noCompulsoryCompletion : Refusal.everyRelationMustContinue
  Refusal.canonicalRefusalBoundary ≡ false
noCompulsoryCompletion = Refusal.canonicalNoCompulsoryReconciliation

-- Mathematical generation is distinct from the right to use, disclose,
-- interpret or change a relation. No generic inhabitant manufactures
-- Permission, Authority, Obligation or Adequacy; domains supply them.
record AdmittedUse {l : Level} {X : Set l}
    (Generated : X → Set l) (x : X)
    (Permission Authority Obligation Adequacy : Set l) : Set l where
  field
    derivation : Generated x
    permitted : Permission
    authorized : Authority
    reciprocalObligation : Obligation
    adequateForConsumer : Adequacy

-- Refusal or a genuinely unresolved residual is a legitimate result.
-- This is a sum of explicit evidence, not a Boolean completion switch.
data CompletionDisposition (Completed Residual RefusalEvidence : Set) : Set where
  completed : Completed → CompletionDisposition Completed Residual RefusalEvidence
  retainedUnresolved : Residual → CompletionDisposition Completed Residual RefusalEvidence
  refused : RefusalEvidence → CompletionDisposition Completed Residual RefusalEvidence

------------------------------------------------------------------------
-- Iterate the ACTUAL native transition with a source-admitted rule at
-- each step. A history is indexed by its final kernel; each constructor
-- retains the earlier history, and exposes the exact reopening trace.
------------------------------------------------------------------------
module NativeHistory (Source : L.Kernel5 → Set)
    (Allowed : XY.DialecticInteractionRule → L.Kernel5 → Set) where

  data History : L.Kernel5 → Set where
    initial : ∀ {k} → Source k → History k
    advance : ∀ {k} (rule : XY.DialecticInteractionRule) →
      Allowed rule k → History k → History (Step.stepKernel rule k)

  sourceOf : ∀ {k} → History k → Σ L.Kernel5 Source
  sourceOf (initial {k} p) = k , p
  sourceOf (advance rule permission h) = sourceOf h

  lastReceipt : ∀ {k} (rule : XY.DialecticInteractionRule) →
    Allowed rule k → History k → NativeStep rule k
  lastReceipt {k} rule permission h = nativeStep rule k

  -- Reversibility of the transition WITH its retained trace; no claim
  -- that the visible kernel alone is invertible.
  advanceReopens : ∀ {k} (rule : XY.DialecticInteractionRule) →
    (p : Allowed rule k) (h : History k) →
    Step.reopen (NativeStep.result (lastReceipt rule p h)) ≡ k
  advanceReopens {k} rule p h = Step.reopenExact rule k

  record GeneratedEncounter {Vertex Edge View : Set}
      {fabric : H.TypedHyperfabric Vertex Edge}
      (section : H.GlobalSection fabric)
      (rule : XY.DialecticInteractionRule) (k : L.Kernel5)
      (face : Trial.TrialecticDescentState View) : Set₁ where
    field
      priorHistory : History k
      ruleAdmissibility : Allowed rule k
      encounter : NativeEncounter section rule k face

  generateEncounter : ∀ {Vertex Edge View : Set}
    {fabric : H.TypedHyperfabric Vertex Edge}
    {section : H.GlobalSection fabric} {k : L.Kernel5} →
    (rule : XY.DialecticInteractionRule) → Allowed rule k →
    History k → (face : Trial.TrialecticDescentState View) →
    Pants.HyperfabricPantsGluing {fabric = fabric} section →
    GeneratedEncounter section rule k face
  generateEncounter {k = k} rule p h face seam = record
    { priorHistory = h
    ; ruleAdmissibility = p
    ; encounter = assembleEncounter rule k face seam
    }

  -- The history and permission are now tied to the SAME initial value
  -- used in the derived incidence section. No independently supplied
  -- seam or output kernel is needed.
  module SameObjectHistory (View : Set) where
    module W = Weld.Productive View
    module SO = SameObject View

    generate : ∀ {k} (rule : XY.DialecticInteractionRule) →
      Allowed rule k → History k →
      (face : Trial.TrialecticDescentState View) →
      (channel : W.Payload → Branch.BranchChannel) →
      GeneratedEncounter (W.section rule (k , face)) rule k face
    generate {k} rule allowed history face channel = record
      { priorHistory = history
      ; ruleAdmissibility = allowed
      ; encounter = SO.build rule k face channel
      }

    nextHistory : ∀ {k} (rule : XY.DialecticInteractionRule) →
      (face : Trial.TrialecticDescentState View) →
      GeneratedEncounter (W.section rule (k , face)) rule k face →
      History (Step.stepKernel rule k)
    nextHistory rule face e =
      advance rule (GeneratedEncounter.ruleAdmissibility e)
        (GeneratedEncounter.priorHistory e)

-- Use the actual situated Sona schematic non-descent, not an analogy
-- inferred merely from two signs or a numerical correspondence.
sonaFaceNonDescent :
  CF.FineSensitiveConsumer SonaW.collectiveReopening SonaW.collectiveFine
sonaFaceNonDescent = SonaW.collectiveNonDescent

sonaRoleExchangeNotAntipode :
  SonaW.swapRoles Rabbit.rabbit ≡ SonaW.antipode Rabbit.rabbit → ⊥
sonaRoleExchangeNotAntipode = SonaW.roleExchangeNotAntipode

sonaNoFixedPort : (t : SonaT.T) (p : SonaT.Port) →
  SonaT.mate t p ≡ p → ⊥
sonaNoFixedPort = SonaT.mateFixedPointFree

-- A relation may be invariant as a matching even though no individual
-- port is fixed. This actual Sona transition has reciprocal reopening.
sonaReciprocalPort : (t : SonaT.T) (p : SonaT.Port) →
  SonaT.mate t (SonaT.mate t p) ≡ p
sonaReciprocalPort = SonaT.mateInvolution

-- The existing ideological bridge remains a distinct source-bound
-- interpretive carrier, not a consequence of the surrogate theorem.
symbolicCoordinationReceipt : LZ.BigOtherIdeologyBridge → Bool
symbolicCoordinationReceipt = LZ.BigOtherIdeologyBridge.symbolicCoordinationOperative
