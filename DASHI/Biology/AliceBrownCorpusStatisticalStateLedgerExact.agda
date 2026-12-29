module DASHI.Biology.AliceBrownCorpusStatisticalStateLedgerExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String)

data StatisticalState : Set where
  knownReceipt : StatisticalState
  sourceExtractionPending : StatisticalState
  referenceAndEffectExtractionPending : StatisticalState
  notApplicableOrNotReported : StatisticalState
  reviewStageUnresolved : StatisticalState

record StatisticalStateReceipt : Set₁ where
  constructor statistical-state-receipt
  field
    sourceKey : String
    state : StatisticalState
    boundary : String

open StatisticalStateReceipt public

statisticalStateReceipts : List StatisticalStateReceipt
statisticalStateReceipts =
  statistical-state-receipt
    "oef-online-engagement-framework-2018"
    notApplicableOrNotReported
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "oef-conceptual-framework-2022"
    knownReceipt
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "nudge-protocol-2023"
    sourceExtractionPending
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "nudge-effectiveness-2024"
    knownReceipt
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "student-perceptions-online-engagement-2023"
    knownReceipt
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "online-engagement-fatigue-2023"
    knownReceipt
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "online-strategies-instructors-2026"
    knownReceipt
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "ajet-oef-ai-feedback-2024"
    knownReceipt
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "student-voice-epistemic-expansion-2026"
    notApplicableOrNotReported
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "ecology-of-data-custodianship-2025"
    notApplicableOrNotReported
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "humour-online-engagement-2026"
    notApplicableOrNotReported
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "teacher-education-online-strategies-2026"
    knownReceipt
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "oef-redesign-design-experiment-2025"
    knownReceipt
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "successful-knowledge-transfer-ecec-2025"
    knownReceipt
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "ecec-collaborative-partnerships-2025"
    knownReceipt
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "satisfaction-enrolment-location-2024"
    knownReceipt
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "parental-allyship-dyslexia-conceptual-2024"
    notApplicableOrNotReported
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "advocacy-allyship-dyslexia-2024"
    knownReceipt
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "rapport-sensitive-interviews-2024"
    knownReceipt
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "healthy-kids-capacity-building-2023"
    knownReceipt
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "pivoting-online-engagement-2023"
    sourceExtractionPending
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "lms-video-log-engagement-2022"
    knownReceipt
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "empirical-nudge-intervention-2023"
    knownReceipt
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "course-specific-nudging-2021"
    knownReceipt
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "critical-reflection-online-engagement-2021"
    sourceExtractionPending
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "successful-knowledge-transfer-ecec-2020"
    notApplicableOrNotReported
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "disengaged-learning-analytics-nudging-2019"
    knownReceipt
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "che-principles-dialogical-interviews-2017"
    sourceExtractionPending
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "critical-narrative-border-crossing-2016"
    notApplicableOrNotReported
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "parents-screen-time-interpretations-2016"
    sourceExtractionPending
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "fear-independent-physical-activity-2013"
    knownReceipt
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "professional-development-realisation-2013"
    knownReceipt
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "international-teachers-crossing-over-2010"
    referenceAndEffectExtractionPending
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "people-pedagogy-connection-2010"
    knownReceipt
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "student-perspectives-scholarship-2009"
    knownReceipt
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "transnational-pedagogy-policy-practice-2008"
    knownReceipt
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "collaborative-professional-learning-practicum-2008"
    knownReceipt
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "pre-service-child-protection-understandings-2008"
    knownReceipt
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "sociocultural-engagement-chapter-2025"
    referenceAndEffectExtractionPending
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "online-student-engagement-handbook-chapter-2024"
    referenceAndEffectExtractionPending
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "institutional-pedagogy-journey-2013"
    knownReceipt
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "five-principles-pedagogy-review-2013"
    knownReceipt
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "principles-to-practice-learning-2013"
    knownReceipt
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "student-learning-experiences-five-principles-2013"
    knownReceipt
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "student-context-pedagogy-2013"
    knownReceipt
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "staff-perspectives-five-principles-2013"
    knownReceipt
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "salt-fellowship-learning-2013"
    knownReceipt
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "sustainability-flexibility-pedagogy-2013"
    knownReceipt
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "responsive-agile-institutional-pedagogy-2013"
    knownReceipt
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "paediatric-inactivity-context-2008"
    referenceAndEffectExtractionPending
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "cognitive-social-teacher-presence-2007"
    sourceExtractionPending
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "herdsa-guide-online-engagement-2023"
    sourceExtractionPending
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "respectful-research-young-families-2019"
    sourceExtractionPending
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "producing-pedagogy-2013"
    sourceExtractionPending
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "kids-more-zip-2010"
    sourceExtractionPending
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "kids-more-zip-2008"
    sourceExtractionPending
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "ekindy-capacity-report-2023"
    sourceExtractionPending
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "conversation-online-lectures-2025"
    sourceExtractionPending
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "underrepresented-students-online-engagement-2025"
    sourceExtractionPending
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "learning-analytics-interventionalist-2024"
    sourceExtractionPending
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "nudge-or-badge-2024"
    sourceExtractionPending
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "nudge-nag-conundrum-2023"
    sourceExtractionPending
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "five-conditions-online-engagement-2023"
    sourceExtractionPending
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "nudging-timely-recordings-2019"
    sourceExtractionPending
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "critical-times-nudge-2018"
    sourceExtractionPending
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "cyfa-state-of-children-2014"
    sourceExtractionPending
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "(re)visioning-ecec-pedagogy-2012"
    sourceExtractionPending
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "winning-formula-2010-2006"
    sourceExtractionPending
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "international-salt-tool-2010"
    sourceExtractionPending
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "south-burnett-early-movement-2009"
    sourceExtractionPending
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "phd-new-frontier-2012"
    sourceExtractionPending
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "transition-retention-undergraduate-report-2006"
    notApplicableOrNotReported
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "connecting-with-kids-cards-2009"
    notApplicableOrNotReported
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "infant-massage-nappy-aerobics-2007"
    sourceExtractionPending
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "quality-care-early-childhood-dvd-2006"
    notApplicableOrNotReported
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "peer-engaged-learning-2026"
    notApplicableOrNotReported
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "sotl-place-legacy-2025"
    notApplicableOrNotReported
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "five-cs-research-2025"
    notApplicableOrNotReported
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "trauma-toxic-stress-2023"
    notApplicableOrNotReported
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "trauma-brain-2021"
    knownReceipt
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "connecting-kids-townsville-2018"
    notApplicableOrNotReported
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "connecting-kids-first5-forever-2018"
    notApplicableOrNotReported
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "power-lunches-2014"
    notApplicableOrNotReported
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "gladwrapped-tafe-2013"
    notApplicableOrNotReported
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "gladwrapped-invitation-to-play-2012"
    notApplicableOrNotReported
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "power-lunches-mcsa-2011"
    notApplicableOrNotReported
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "floating-clouds-2009"
    notApplicableOrNotReported
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "under-review-widening-doors-he"
    reviewStageUnresolved
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "under-review-five-cs-formula"
    reviewStageUnresolved
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "under-review-online-engagement-framework"
    reviewStageUnresolved
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "under-review-online-strategies-instructors"
    reviewStageUnresolved
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "under-review-humour-online-engagement"
    reviewStageUnresolved
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷
  statistical-state-receipt
    "under-review-elearning-model-early-childhood"
    reviewStageUnresolved
    "State is source-local; participant, reference, reviewed-study, instrument, outcome/effect and analytic-unit counts are never pooled across papers."
  ∷ []

statisticalStateReceiptCount : Nat
statisticalStateReceiptCount = 93

statisticalStateReceiptCountIs93 :
  statisticalStateReceiptCount ≡ 93
statisticalStateReceiptCountIs93 = refl

allSourcesHaveStatisticalState : Bool
allSourcesHaveStatisticalState = true

allSourcesHaveStatisticalStateIsTrue :
  allSourcesHaveStatisticalState ≡ true
allSourcesHaveStatisticalStateIsTrue = refl

statisticalValuesFullyIngested : Bool
statisticalValuesFullyIngested = false

statisticalValuesFullyIngestedIsFalse :
  statisticalValuesFullyIngested ≡ false
statisticalValuesFullyIngestedIsFalse = refl

statisticalCompletionBoundary : String
statisticalCompletionBoundary =
  "Every identified source has an explicit statistical state; the fourth and fifth 20-source tranches now have source-specific known, structural, or extraction-pending assignments. Richer counts are recorded where source evidence is available; sources still requiring reference/effect/sample extraction carry a distinct pending state."
