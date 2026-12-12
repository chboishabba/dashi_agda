module DASHI.Education.IntersectionalSituatedResearchRefinementExact where

-- Johl Brown / DASHI mathematical synthesis, not a theorem of the
-- attributed educational, religious-formation or intersectionality sources.
-- Crenshaw (1989, 1991); McCall (2005), doi:10.1086/426800;
-- Rodo-de-Zarate and Jorba (2012), Humana.Mente 22, 189-197.
-- Intra/intercategorical compatibility motivates a joint observer, not
-- presumed complete observation or automatic empirical admission.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans)
import DASHI.Core.IntersectionalNonFactorability as F
import DASHI.Education.DigitalESDOpenAxisStudyPartWorldExact as W
import DASHI.Biology.AliceBrownCorpusLoom as Alice
import DASHI.Culture.JohnAnthonyBrownChildReligiousPowerBidiExact as Formation
import DASHI.Culture.JohnAnthonyBrownPaperSectionHypothesisManifestExact as Manifest

-- A refinement preserves the old view, not necessarily the reverse.
refinementPreservesFactorability :
  ∀ {X Fine Coarse Q : Set}
    {fine : X → Fine} {coarse : X → Coarse} {q : X → Q} →
    (restrict : Fine → Coarse) →
    ((x : X) → coarse x ≡ restrict (fine x)) →
    F.FactorsThrough coarse q →
    F.FactorsThrough fine q
refinementPreservesFactorability restrict commute f =
  F.factorsThrough
    (λ y → F.interpretFlat f (restrict y))
    (λ x → trans (F.factorisation f x)
                  (cong (F.interpretFlat f) (commute x)))

-- A collision in the finer view survives every certified coarsening.
fineCollisionSurvivesCoarsening :
  ∀ {X Fine Coarse Q : Set}
    {fine : X → Fine} {coarse : X → Coarse} {q : X → Q} →
    (restrict : Fine → Coarse) →
    ((x : X) → coarse x ≡ restrict (fine x)) →
    F.NonFactorabilityWitness fine q →
    F.NonFactorabilityWitness coarse q
fineCollisionSurvivesCoarsening restrict commute w =
  F.nonFactorabilityWitness (F.left w) (F.right w)
    (trans (commute (F.left w))
      (trans (cong restrict (F.sameFlatProjection w))
             (sym (commute (F.right w)))))
    (F.situatedOutcomesDiffer w)

-- Combine situated evidence and comparative structural evidence. No
-- independence, product-realizability or causal identification assumed.
record JointView (Local Structural : Set) : Set where
  constructor joint-view
  field
    local : Local
    structural : Structural

open JointView public

jointObserver :
  ∀ {X L S : Set} → (X → L) → (X → S) → X → JointView L S
jointObserver l s x = joint-view (l x) (s x)

localAdequacySurvivesJoin :
  ∀ {X L S Q : Set} {l : X → L} {s : X → S} {q : X → Q} →
  F.FactorsThrough l q → F.FactorsThrough (jointObserver l s) q
localAdequacySurvivesJoin = refinementPreservesFactorability local (λ _ → refl)

structuralAdequacySurvivesJoin :
  ∀ {X L S Q : Set} {l : X → L} {s : X → S} {q : X → Q} →
  F.FactorsThrough s q → F.FactorsThrough (jointObserver l s) q
structuralAdequacySurvivesJoin =
  refinementPreservesFactorability structural (λ _ → refl)

-- This is a deliberately synthetic common carrier. Neither participation
-- nor even participation + a local report certifies effective agency.
data Participation : Set where participating : Participation
data Report : Set where reportsAgreement : Report
data RefusalContext : Set where refusalPermitted refusalPenalised : RefusalContext
data AgencyQuestion : Set where refusalAvailable refusalConstrained : AgencyQuestion

record SituatedExample : Set where
  constructor situation
  field
    report : Report
    context : RefusalContext

open SituatedExample public

supportive constrained : SituatedExample
supportive = situation reportsAgreement refusalPermitted
constrained = situation reportsAgreement refusalPenalised

participationView : SituatedExample → Participation
participationView _ = participating

refusalQuestion : SituatedExample → AgencyQuestion
refusalQuestion (situation _ refusalPermitted) = refusalAvailable
refusalQuestion (situation _ refusalPenalised) = refusalConstrained

differentRefusal : refusalAvailable ≡ refusalConstrained → ⊥
differentRefusal ()

participationCollision : F.NonFactorabilityWitness participationView refusalQuestion
participationCollision =
  F.nonFactorabilityWitness supportive constrained refl differentRefusal

localReportCollision : F.NonFactorabilityWitness report refusalQuestion
localReportCollision =
  F.nonFactorabilityWitness supportive constrained refl differentRefusal

refusalFromContext : RefusalContext → AgencyQuestion
refusalFromContext refusalPermitted = refusalAvailable
refusalFromContext refusalPenalised = refusalConstrained

contextAdequacy : F.FactorsThrough context refusalQuestion
contextAdequacy = F.factorsThrough refusalFromContext proof
  where
  proof : (x : SituatedExample) → refusalQuestion x ≡ refusalFromContext (context x)
  proof (situation _ refusalPermitted) = refl
  proof (situation _ refusalPenalised) = refl

jointAdequacy : F.FactorsThrough (jointObserver report context) refusalQuestion
jointAdequacy = structuralAdequacySurvivesJoin contextAdequacy

participationInsufficient : F.FactorsThrough participationView refusalQuestion → ⊥
participationInsufficient = F.witnessRulesOutEveryFlatFactorisation participationCollision

localReportInsufficient : F.FactorsThrough report refusalQuestion → ⊥
localReportInsufficient = F.witnessRulesOutEveryFlatFactorisation localReportCollision

-- Existing per-study/part/axis accounting is reused, never replaced by
-- a fixed category checklist. The projection verdict is still question-
-- specific; a joint view does not guarantee a sufficient answer.
record AccountedResearchQuestion
  (scope : W.StudyWorldScope) {X View Q : Set}
  (observe : X → View) (question : X → Q) : Set₂ where
  constructor accounted-research-question
  field
    accountedWorld : W.AccountedStudyWorld scope
    projectionVerdict : W.ConsumerProjectionVerdict observe question

-- These links pin source-specific donors, not empirical validity.
aliceDonor : Alice.AliceBrownCorpusLoom
aliceDonor = Alice.canonicalAliceBrownCorpusLoom

formationDonor : Formation.BrownPaperSource
formationDonor = Formation.johnAnthonyBrownPaper
