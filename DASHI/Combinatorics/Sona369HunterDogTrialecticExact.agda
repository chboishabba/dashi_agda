module DASHI.Combinatorics.Sona369HunterDogTrialecticExact where

open import DASHI.Core.Prelude
open import Agda.Builtin.String using (String)
open import Data.Maybe using (Maybe; just; nothing)
import DASHI.Core.AttributedSourceCore as Source
import DASHI.Core.TypedProvenanceDependencyGraphExact as Dep
import DASHI.Core.CoarseFineRelativeFibreExact as CF
import DASHI.Core.ArgumentResponseNonGeometricOppositeBidiExact as Response
import DASHI.Core.ExperimentalOutcomeOrientationBackpropagationBidiExact as Outcome
import DASHI.Reasoning.TrialecticObserverMatrix369Exact as Matrix
import DASHI.Reasoning.TrialecticAttachedTwoCellExact as Cell
import DASHI.Core.DialecticalMaterialRevisionExact as Material
import DASHI.Combinatorics.Sona369RabbitNarrativeExact as Rabbit

-- Cultural authorship: Cokwe Sona practitioners; published account:
-- Paulus Gerdes, Drawings from Angola: Living Mathematics (2007), p.11.
-- DASHI owns only the finite relation/observation and counterfactual models.

gerdesHunter : Source.AttributedSource
gerdesHunter = Source.mkNoDOISource
  "Paulus Gerdes" "Drawings from Angola: Living Mathematics"
  "Living Mathematics, p.11, ISBN 9781430323136" "2007"
  "https://books.google.com/books/about/Drawings_from_Angola.html?id=rRDbdeWoZEMC"
  Source.academicBookSource
  "Published retelling and explicit hunter/dog point annotation; not original cultural authorship"
  Source.publicAttribution

data Actor : Set where hunter dog owner : Actor
data NamedPoint : Set where centralPoint leftPoint : NamedPoint

-- Nothing means no alignment in the inspected source, not absence from drawing.
pointOf : Actor → Maybe NamedPoint
pointOf hunter = just centralPoint
pointOf dog = just leftPoint
pointOf owner = nothing

data Event : Set where
  ownsDog jointHunt goatCaptured meatShared bonesReceived
    laterRequest refusal suggestedSubstitute : Event

-- This is a source-derived sequence of mentions. Ownership is a background
-- relation, not an inferred timestamp; no absent participant is inferred.
attested : List Event
attested = ownsDog ∷ jointHunt ∷ goatCaptured ∷ meatShared ∷
  bonesReceived ∷ laterRequest ∷ refusal ∷ suggestedSubstitute ∷ []

-- Coarse event incidence can represent different histories.
data Order : Set where requestFirst refusalFirst : Order

orderedTail : Order → List Event
orderedTail requestFirst = laterRequest ∷ refusal ∷ suggestedSubstitute ∷ []
orderedTail refusalFirst = refusal ∷ laterRequest ∷ suggestedSubstitute ∷ []

-- A deliberately coarse presence observer, not the complete event graph.
data Presence : Set where requestAndRefusal : Presence

presence : Order → Presence
presence _ = requestAndRefusal

orderReopening : CF.CoarseFineReopening Order
orderReopening = CF.coarseFineReopening Presence Order presence
  (λ x → x) (λ _ x → x) (λ x → refl)

orderNecessary : CF.FineSensitiveConsumer orderReopening orderedTail
orderNecessary = CF.fineSensitiveConsumer requestFirst refusalFirst refl
  (λ ()) "synthetic reordered trace: same event presence, different order"

-- Unknown facts are not negative facts. The alternative compensation and
-- substitute hunt are unobserved. No causal rule is manufactured.
record Completion : Set where
  constructor completion
  field
    ownerParticipated : Bool
    alternativeAllocationAccepted : Bool
    substituteHuntSucceeded : Bool

observed : Completion → List Event
observed _ = attested

completionReopening : CF.CoarseFineReopening Completion
completionReopening = CF.coarseFineReopening (List Event) Completion
  observed (λ x → x) (λ _ x → x) (λ x → refl)

alternativeUnknown : CF.FineSensitiveConsumer completionReopening Completion.alternativeAllocationAccepted
alternativeUnknown = CF.fineSensitiveConsumer
  (completion false false false) (completion false true false) refl (λ ())
  "same attested history; counterfactual compensation outcome not attested"

ownerParticipationUnknown : CF.FineSensitiveConsumer completionReopening Completion.ownerParticipated
ownerParticipationUnknown = CF.fineSensitiveConsumer
  (completion false false false) (completion true false false) refl (λ ())
  "owner's hunt participation not explicitly stated"

-- Relational surface uses the actual 3x3 owner; entries are evidence of
-- relations, NOT inferred first-person mental states.
data Relation : Set where
  noViewClaim jointHuntAndLaterRequest refusalAndSubstitution
    sharedMeat ownsDogRelation : Relation

evidenceMatrix : Matrix.ObserverMatrix3 Relation
evidenceMatrix = Matrix.observerMatrix3
  noViewClaim jointHuntAndLaterRequest sharedMeat
  refusalAndSubstitution noViewClaim noViewClaim
  sharedMeat ownsDogRelation noViewClaim

-- A contextual response can change the proposal while preserving its source.
-- This classifies a proposed analytic response, not Kawa's inferred psychology.
substituteResponse : Response.ResponseKind
substituteResponse = Response.alternativeExplanation

substituteDiagnostic : Response.responseReopens substituteResponse ≡ Outcome.reopenModel
substituteDiagnostic = refl

-- Preserve original trialectic non-descent and material-revision boundaries,
-- rather than classify the actual fable as a coercive or reciprocal face.
collectiveBoundaryInsufficient = Cell.attachedFaceDoesNotFactorThroughBoundary
materialRevisionBoundary = Material.canonicalDialecticalMaterialRevisionBoundary

target : Dep.DependencyNode
target = Dep.dependencyNode "N02 finite narrative model" Dep.dashiFormal
  "Derived event/role and observation model; not cultural interpretation authority" false

sourceDependency : Dep.AttributedDependency
sourceDependency = Dep.attributedDependency gerdesHunter target Dep.evidenceRole true
  "p.11 source of story and two named point alignments"

traditionDependency : Dep.AttributedDependency
traditionDependency = Dep.attributedDependency Rabbit.tradition target
  Dep.historicalMotivationRole true "Original cultural ownership stays with Sona communities"
