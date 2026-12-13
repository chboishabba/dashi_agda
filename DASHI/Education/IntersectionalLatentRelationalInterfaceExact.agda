module DASHI.Education.IntersectionalLatentRelationalInterfaceExact where

-- Johl Brown / DASHI, candidate relational interface recovery.
-- Source: Getenet, Burke, Fanshawe & Brown, Supporting online learning
-- in teacher education: student-identified strategies and social
-- constructivist implications, Distance Education (2026),
-- DOI 10.1080/01587919.2026.2669288; discussion of assessed forums.
-- Existing ledger is authored candidate accounting, not participant data.
-- Sophontic, Inc., https://sophontic.ai/ (Methodology: perturbation
-- paradigm, paired load-bearing changes); methodological inspiration,
-- not attribution of DASHI proofs, benchmark acceptance or social effects.
-- Existing PNF, counterexample-guided refinement, trialectic, hypervoxel
-- and future-language owners remain authoritative for their own objects.

open import DASHI.Core.Prelude using
  (List; []; _∷_; Nat; _≡_; refl; sym; trans; cong; _×_; _,_; ⊥; String)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Core.ObserverFactorizedRefinementExact as FR
import DASHI.Core.ReopenableConsumerInterventionKernelExact as K
import DASHI.Core.CounterexampleGuidedConsumerRefinementExact as C
import DASHI.Core.AttributedSourceCore as Attr
import DASHI.Reasoning.SemanticInterventionEquivarianceExact as S
import DASHI.Reasoning.GeometricReasoningCandidateSelectionExact as G
import DASHI.Reasoning.GeometricReasoningSurfaceResidualExact as Residual
import DASHI.Reasoning.PredicateNormalFormEvidenceAuditExact as PNF
import DASHI.Reasoning.PredicateNormalFormLogicalCalculusExact as Logic
import DASHI.Reasoning.TrialecticAttachedTwoCellExact as Trial
import DASHI.Education.DigitalESDGetenetSourcePartCandidateExact as E
import DASHI.Education.IntersectionalIndexedConsumerResidualCubeExact as Cube
import DASHI.Education.IntersectionalPrincipleFutureLanguageExact as Future
import DASHI.Education.IntersectionalEmergentRadixTransportExact as Radix

sophontic : Attr.AttributedSource
sophontic = Attr.mkNoDOISource "Sophontic, Inc."
  "Sophontic — Geometric Reasoning; Methodology: The perturbation paradigm"
  "Author project website; consulted 13 December 2026" "2026"
  "https://sophontic.ai/" Attr.practitionerSource
  "Paired perturbation method calibration; performance claims not independently evaluated"
  Attr.publicAttribution

-- A contextual interface is recovered from all responses of a declared
-- consumer, not from semantic names assigned to the operands.
module Signature {X Context Outcome : Set}
    (query : X → Context → Outcome) where

  encode : List Context → X → List Outcome
  encode [] x = []
  encode (c ∷ cs) x = query x c ∷ encode cs x

  -- Read a coordinate at the supplied membership position. The fallback
  -- covers malformed *uninhabited-image* codes; it is never used on encode.
  readAt : (cs : List Context) (c : Context) →
    c ∈ cs → Outcome → List Outcome → Outcome
  readAt [] c () fallback values
  readAt (h ∷ cs) c (here refl) fallback [] = fallback
  readAt (h ∷ cs) c (here refl) fallback (v ∷ vs) = v
  readAt (h ∷ cs) c (there member) fallback [] = fallback
  readAt (h ∷ cs) c (there member) fallback (v ∷ vs) =
    readAt cs c member fallback vs

  readEncode : (cs : List Context) (c : Context) (member : c ∈ cs) →
    (fallback : Outcome) (x : X) →
    readAt cs c member fallback (encode cs x) ≡ query x c
  readEncode [] c () fallback x
  readEncode (h ∷ cs) c (here refl) fallback x = refl
  readEncode (h ∷ cs) c (there member) fallback x =
    readEncode cs c member fallback x

  factor : (cs : List Context) (c : Context) →
    c ∈ cs → Outcome → D.FactorsThrough (encode cs) (λ x → query x c)
  factor cs c member fallback =
    FR.factorizedRefinement (readAt cs c member fallback)
      (λ x → sym (readEncode cs c member fallback x))

  codeSufficient : (cs : List Context) (c : Context) →
    c ∈ cs → Outcome → D.ConsumerSufficient (encode cs) (λ x → query x c)
  codeSufficient cs c member fallback =
    D.factorsThroughImpliesFibreConstant (factor cs c member fallback)

  -- Every observer sufficient for every listed query is at least as
  -- informative as the whole signature. No function extensionality used.
  least : ∀ {Surface : Set} (observe : X → Surface) (cs : List Context) →
    ((c : Context) → c ∈ cs → D.ConsumerSufficient observe (λ x → query x c)) →
    D.ConsumerSufficient observe (encode cs)
  least observe [] adequate x y eq = refl
  least observe (c ∷ cs) adequate x y eq
    rewrite adequate c (here refl) x y eq
          | least observe cs (λ a member → adequate a (there member)) x y eq = refl

-- If a binary relation is separately constant on each recovered role
-- interface, joint recomposition is exact. Neither role must encode the
-- other; neither must reconstruct the entire original state.
module TwoRoles {A B Outcome : Set} (rel : A → B → Outcome) where
  joint : ∀ {SA SB : Set} (ra : A → SA) (rb : B → SB) →
    ((b : B) → D.ConsumerSufficient ra (λ a → rel a b)) →
    ((a : A) → D.ConsumerSufficient rb (rel a)) →
    ∀ a a' b b' → ra a ≡ ra a' → rb b ≡ rb b' →
    rel a b ≡ rel a' b'
  joint ra rb left right a a' b b' ea eb =
    trans (left b a a' ea) (right a' b b' eb)

Part : Set
Part = E.StudyPart E.getenetStudy

Axis : Set
Axis = E.CandidateAxis

status : Part → Axis → Cube.AccountStatus
status p a = Cube.addressStatus (Cube.address p a)

module Parts = Signature status
module Axes = Signature (λ a p → status p a)
module Relation = TwoRoles status

partCode : Part → List Cube.AccountStatus
partCode = Parts.encode E.allCandidateAxes

axisCode : Axis → List Cube.AccountStatus
axisCode = Axes.encode E.allStudyParts

partSufficient : (a : Axis) → D.ConsumerSufficient partCode (λ p → status p a)
partSufficient a = Parts.codeSufficient E.allCandidateAxes a (E.axisListed a) Cube.notAssessed

axisSufficient : (p : Part) → D.ConsumerSufficient axisCode (status p)
axisSufficient p = Axes.codeSufficient E.allStudyParts p
  (E.partListed E.getenetStudy p) Cube.notAssessed

jointRecomposition : ∀ p q a b →
  partCode p ≡ partCode q → axisCode a ≡ axisCode b →
  status p a ≡ status q b
jointRecomposition = Relation.joint partCode axisCode partSufficient axisSufficient

partLeast : ∀ {Surface : Set} (observe : Part → Surface) →
  ((a : Axis) → D.ConsumerSufficient observe (λ p → status p a)) →
  D.ConsumerSufficient observe partCode
partLeast observe adequate = Parts.least observe E.allCandidateAxes (λ a _ → adequate a)

axisLeast : ∀ {Surface : Set} (observe : Axis → Surface) →
  ((p : Part) → D.ConsumerSufficient observe (λ a → status p a)) →
  D.ConsumerSufficient observe axisCode
axisLeast observe adequate = Axes.least observe E.allStudyParts (λ p _ → adequate p)

-- Actual collision: entirely unassessed columns coincide in the current
-- ledger, not in semantics. Their exact axis identity remains separate.
sameUnknownColumns :
  axisCode E.materialEcologicalBurden ≡ axisCode E.temporalInstitutionalDurability
sameUnknownColumns = refl

identityConsumer : Axis → Axis
identityConsumer a = a

unknownColumnIdentityDefect : D.ConsumerNonDescentWitness axisCode identityConsumer
unknownColumnIdentityDefect = D.consumerNonDescentWitness
  E.materialEcologicalBurden E.temporalInstitutionalDurability
  sameUnknownColumns (λ ())

identityNotRecovered : D.ConsumerSufficient axisCode identityConsumer → ⊥
identityNotRecovered = D.nonDescentWitnessBlocksSufficiency unknownColumnIdentityDefect

-- Repair against a specific, independently identified exact question.
-- The pair is a candidate refinement, not an instruction to collect data.
axisRetained : Axis → List Cube.AccountStatus × Axis
axisRetained a = axisCode a , a

identityDefect : K.ConsumerDescentDefect axisCode identityConsumer
identityDefect = K.consumerDescentDefect E.materialEcologicalBurden
  E.temporalInstitutionalDurability sameUnknownColumns (λ ())

retainedSplits : C.WitnessSplit identityDefect axisRetained
retainedSplits = C.witnessSplit (λ ())

repair : C.CounterexampleGuidedRefinement
  {Refined = List Cube.AccountStatus × Axis} axisCode identityConsumer
repair = record { defect = identityDefect ; refined = axisRetained ; split = retainedSplits }

-- PNF role-binding candidate from a directly located discussion passage.
-- Source reports assessment alignment; it does not establish voluntariness,
-- consequential authority or causal effect. No verbatim passage reproduction.
forumAssertion : PNF.PredicateNormalAssertion
forumAssertion = PNF.predicateNormalAssertion
  "getenet2026-assessed-forums"
  "Forum posts counted toward assessment for the surveyed students."
  PNF.studyPopulationQ PNF.descriptiveF
  (PNF.assertionScope "surveyed pre-service teachers" "online teacher education"
    "assessed forum participation" "none identified in this assertion"
    "assessment status of forum posts" "offerings in the study")
  (PNF.predicateAtom "participates" PNF.contextPredicate "student × forum × course"
    "student forum participation is situated in the course"
   ∷ PNF.predicateAtom "counts-toward" PNF.interventionPredicate
      "forum post × assessment × course" "assessment structure applies to forum posts"
   ∷ [])
  "Getenet et al., DOI 10.1080/01587919.2026.2669288, publisher discussion; candidate extraction; exact span/reviewer receipt unpaid"

forumAuthorityQuestion : Cube.EducationAddress
forumAuthorityQuestion = Cube.forumAuthority

authorityStillPending : Cube.addressStatus forumAuthorityQuestion ≡ Cube.reported
authorityStillPending = refl

-- The exact original assessment scope is not a causal/authority conclusion.
causalPromotionRequiresEvidence :
  Logic.promotionAuthority PNF.strengthensCausalForce ≡ Logic.requiresAdditionalEmpiricalEvidence
causalPromotionRequiresEvidence = refl

-- Retain the existing irreducible attached-face obstruction. A role
-- signature on pairwise boundaries does not synthesize the face.
attachedFaceObstruction = Trial.attachedFaceDoesNotFactorThroughBoundary

-- Source-aware candidate interface acceptance, NOT a supplied real action
-- system. The domain must fix all predicates externally before admission.
record InterfaceAdmission {X Y Z : Set} (model : X → Y)
  (intervention : S.SemanticIntervention X Y)
  (Relevant : X → Set) : Set₁ where
  field
    law : S.RepresentationEquivariance {X} {Y} {Z} model intervention
    relevantInputs : (x : X) → Relevant x
    -- This field does not turn fit into source or participant authority.
    sourceAndScopeReference : String


-- Generic acquisition law: to discard a coordinate, all pairs identified
-- by the proposed retained interface need a connecting path of already
-- justified nuisance changes. This avoids assuming an arbitrary social
-- product carrier or an intervention outside its admissible domain.
module Acquisition {X Surface Y : Set}
    (observe : X → Surface) (consumer : X → Y)
    (Nuisance : X → X → Set) where

  data Path : X → X → Set where
    done : ∀ {x} → Path x x
    step : ∀ {x y z} → Nuisance x y → Path y z → Path x z

  pathInvariant : (∀ {x y} → Nuisance x y → consumer x ≡ consumer y) →
    ∀ {x y} → Path x y → consumer x ≡ consumer y
  pathInvariant invariant done = refl
  pathInvariant invariant (step edge rest) =
    trans (invariant edge) (pathInvariant invariant rest)

  sufficientFromConnectedFibres :
    (∀ {x y} → Nuisance x y → consumer x ≡ consumer y) →
    (∀ x y → observe x ≡ observe y → Path x y) →
    D.ConsumerSufficient observe consumer
  sufficientFromConnectedFibres invariant connected x y eq =
    pathInvariant invariant (connected x y eq)

  -- A single load-bearing intervention in an observed fibre blocks
  -- sufficiency of that interface. No extra ontology is needed.
  loadBearingObstruction : (x y : X) → observe x ≡ observe y →
    (consumer x ≡ consumer y → ⊥) →
    D.ConsumerSufficient observe consumer → ⊥
  loadBearingObstruction x y same different =
    D.nonDescentWitnessBlocksSufficiency
      (D.consumerNonDescentWitness x y same different)

-- A checked candidate action needs full representation equivariance, not
-- merely output pair accuracy. Use the original implication theorem.
modelLawFromRepresentation : ∀ {X Y Z : Set} {model : X → Y}
  {intervention : S.SemanticIntervention X Y} →
  S.RepresentationEquivariance {X} {Y} {Z} model intervention →
  S.ModelEquivariance model intervention
modelLawFromRepresentation = S.representationEquivarianceImpliesModelEquivariance

-- Unresolved axis equivalence may be reopened; source identity and original
-- accounting are retained outside the compressed planning interface.
-- No completed reviewed predicate or empirical transfer asserted.
