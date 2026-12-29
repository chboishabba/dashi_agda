module DASHI.Biology.AliceBrownUnderReviewIdentifiedExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String)

import DASHI.Biology.AliceBrownTranche1TenSourcesExact as T
import DASHI.Biology.CrossPaperDialecticalDevelopment as Development

data ReviewStatus : Set where
  underReview : ReviewStatus

record UnderReviewSource : Set₁ where
  constructor under-review-source
  field
    sourceKey : String
    sourceTitle : String
    sourceAuthors : List String
    sourceVenue : String
    sourceYear : Nat
    sourceIdentifier : String
    reviewStatus : ReviewStatus
    possibleVersionOverlap : Bool
    sourceContribution : String
    sourceBoundary : String
    priorArtAnchor : T.PriorArtAnchor
    claimRegister : Development.ClaimRegister
    sourceRecordIsNotCrossPaperInference : Bool
    sourceRecordIsNotCrossPaperInferenceIsTrue :
      sourceRecordIsNotCrossPaperInference ≡ true

open UnderReviewSource public

wideningDoorsHE : UnderReviewSource
wideningDoorsHE = under-review-source
  "under-review-widening-doors-he"
  "Widening the doors in HE – Implications to online student engagement and teaching"
  ("Alice Brown" ∷ "P. Sinnaya" ∷ "N. Parange" ∷ "J. Cohen" ∷ "R. Martin" ∷ "C. Fisher" ∷ "J. Lawrence" ∷ "M. Kimber" ∷ "C. Stone" ∷ [])
  "Higher Education"
  2026
  ""
  underReview
  false
  "Addresses widening participation and implications for online student engagement and teaching."
  "The CV supplies a title and venue but no accepted version, DOI or results; no effect claim is generated."
  T.studentVoiceAgencyAnchor
  Development.sourcePaperClaim
  true refl

fiveCsFormula : UnderReviewSource
fiveCsFormula = under-review-source
  "under-review-five-cs-formula"
  "The 5C’s Formula for Enabling and Explicating Scholarship Research in Higher Education"
  ("Alice Brown" ∷ "Olga Kozar" ∷ [])
  "Higher Education Research and Development"
  2026
  ""
  underReview
  false
  "Presents a proposed 5C framework for enabling and explicating scholarship research."
  "The CV supplies a working title and target venue; framework status is not treated as accepted publication or outcome evidence."
  T.oerFrameworkAnchor
  Development.sourcePaperClaim
  true refl

onlineEngagementFrameworkUnderReview : UnderReviewSource
onlineEngagementFrameworkUnderReview = under-review-source
  "under-review-online-engagement-framework"
  "An online engagement framework for higher education: Putting theory into practice"
  ("Alice Brown" ∷ "M. Kimber" ∷ "J. Lawrence" ∷ "P. Redmond" ∷ "J. Cohen" ∷ "C. Collis" ∷ [])
  "Technology, Pedagogy and Education"
  2026
  ""
  underReview
  false
  "Develops an online-engagement framework intended to connect theory with practice."
  "The CV does not supply a publication decision or DOI; the framework remains a review-stage source claim."
  T.oerFrameworkAnchor
  Development.sourcePaperClaim
  true refl

onlineStrategiesUnderReview : UnderReviewSource
onlineStrategiesUnderReview = under-review-source
  "under-review-online-strategies-instructors"
  "Online strategies instructors employ to support and enhance student engagement and learning in higher education"
  ("Alice Brown" ∷ "J. Cohen" ∷ "J. Lawrence" ∷ "P. Redmond" ∷ "S. M. Foote" ∷ "M. Kimber" ∷ [])
  "Online Learning Journal"
  2026
  ""
  underReview
  true
  "Records a review-stage version of the instructor-strategies study also listed in the CV’s refereed-article section."
  "Possible version overlap is retained; it must not be counted as a second unique publication without version resolution."
  T.engagementObservationAnchor
  Development.sourcePaperClaim
  true refl

humourUnderReview : UnderReviewSource
humourUnderReview = under-review-source
  "under-review-humour-online-engagement"
  "Key considerations for incorporating humour as a strategy to support student online learning and engagement in higher education: An emerging framework"
  ("A. Pabel" ∷ "Alice Brown" ∷ "J. Pryce" ∷ [])
  "Online Learning Journal"
  2026
  ""
  underReview
  true
  "Records a review-stage version of the humour/online-engagement framework also listed in the CV’s refereed-article section."
  "Possible version overlap is retained; review status is not converted into a second accepted publication."
  T.engagementObservationAnchor
  Development.sourcePaperClaim
  true refl

eLearningModelEarlyChildhood : UnderReviewSource
eLearningModelEarlyChildhood = under-review-source
  "under-review-elearning-model-early-childhood"
  "An eLearning model for early childhood in years prior to school"
  ("Alice Brown" ∷ "M. Turner" ∷ "N. Green" ∷ "V. Christopher" ∷ [])
  "European Journal of Education"
  2026
  ""
  underReview
  false
  "Proposes an eLearning model for early childhood education in the years prior to school."
  "The CV supplies a title and target journal but no publication decision or outcome evidence."
  T.ecologyOfDataAnchor
  Development.sourcePaperClaim
  true refl

underReviewSources : List UnderReviewSource
underReviewSources =
  wideningDoorsHE
  ∷ fiveCsFormula
  ∷ onlineEngagementFrameworkUnderReview
  ∷ onlineStrategiesUnderReview
  ∷ humourUnderReview
  ∷ eLearningModelEarlyChildhood
  ∷ []

identifiedUnderReviewCount : Nat
identifiedUnderReviewCount = 6

identifiedUnderReviewCountIsSix : identifiedUnderReviewCount ≡ 6
identifiedUnderReviewCountIsSix = refl

possibleVersionOverlapCount : Nat
possibleVersionOverlapCount = 2

possibleVersionOverlapCountIsTwo : possibleVersionOverlapCount ≡ 2
possibleVersionOverlapCountIsTwo = refl

underReviewBoundary : String
underReviewBoundary =
  "Six under-review entries are named in the CV. Two have possible overlap with published/versioned entries and are retained as version candidates, not new unique outputs."
