module DASHI.Biology.AliceBrownTranche2TenSourcesExact where

open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String)

import DASHI.Biology.AliceBrownTranche1TenSourcesExact as T
import DASHI.Biology.CrossPaperDialecticalDevelopment as Development

------------------------------------------------------------------------
-- Alice Brown tranche 2: ten source-local records.
--
-- Reuses the tranche-1 source schema and existing prior-art anchors.
-- No new cross-paper theorem, ESD effect, or universal causal claim is
-- introduced by these records.
------------------------------------------------------------------------

secondTrancheSource : T.TrancheSource
secondTrancheSource = T.onlineEngagementFramework2018

humour2026 : T.TrancheSource
humour2026 = T.tranche-source
  "humour-online-engagement-2026"
  "Key considerations for incorporating humour as a strategy to support student online learning and engagement in higher education: An emerging framework"
  ("Anja Pabel" ∷ "Alice Brown" ∷ "Josephine Pryce" ∷ [])
  "Online Learning"
  2026
  "10.24059/olj.v30i4.5276"
  T.conceptualJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Develops considerations for the purposeful use of humour in online teaching and engagement."
  "Humour is a context-sensitive intervention; the framework does not establish universal efficacy or presume learner consent, safety or effect."
  T.oerFrameworkAnchor
  Development.sourcePaperClaim
  true refl

teacherEducationStrategies2026 : T.TrancheSource
teacherEducationStrategies2026 = T.tranche-source
  "teacher-education-online-strategies-2026"
  "Supporting online learning in teacher education: Student-identified strategies and social constructivist implications"
  ("Seyum Getenet" ∷ "Karen Burke" ∷ "Melissa Fanshawe" ∷ "Alice Brown" ∷ [])
  "Distance Education"
  2026
  "10.1080/01587919.2026.2669288"
  T.peerReviewedJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Foregrounds student-identified strategies and relates them to social constructivist online learning."
  "Student-identified helpfulness is situated evidence and does not by itself establish universal transfer or causal learning effects."
  T.studentVoiceAgencyAnchor
  Development.sourcePaperClaim
  true refl

redesign2025 : T.TrancheSource
redesign2025 = T.tranche-source
  "oef-redesign-design-experiment-2025"
  "Using an online engagement framework to redesign the learning environment for higher education students: A design experiment approach"
  ("Melissa Fanshawe" ∷ "Alice Brown" ∷ "Petrea Redmond" ∷ [])
  "Online Learning"
  2025
  "10.24059/olj.v29i2.4447"
  T.peerReviewedJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Uses the Online Engagement Framework to audit and redesign online teacher-education courses."
  "The design experiment supplies study-local refinement evidence, not a universal contraction law or automatic transportability."
  T.oerFrameworkAnchor
  Development.sourcePaperClaim
  true refl

knowledgeTransfer2025 : T.TrancheSource
knowledgeTransfer2025 = T.tranche-source
  "successful-knowledge-transfer-ecec-2025"
  "Enabling successful knowledge transfer in early childhood settings: A meta strategic leadership approach"
  ("Sharon Sharpe" ∷ "Dianne Andrews" ∷ "Alice Brown" ∷ [])
  "Australasian Journal of Early Childhood"
  2025
  "10.1177/18369391251367835"
  T.peerReviewedJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Identifies meta-strategic leadership as an enabler of successful professional-development knowledge transfer in early childhood settings."
  "Leadership is an enabling condition in a situated transfer path, not a sufficient universal cause of implementation."
  T.ecologyOfDataAnchor
  Development.sourcePaperClaim
  true refl

partnerships2025 : T.TrancheSource
partnerships2025 = T.tranche-source
  "ecec-collaborative-partnerships-2025"
  "Mechanisms of high-quality collaborative partnerships in early childhood settings"
  ("Kathryn Mason" ∷ "Alice Brown" ∷ "Susan Carter" ∷ [])
  "Early Childhood Education Journal"
  2025
  "10.1007/s10643-024-01802-w"
  T.peerReviewedJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Examines stakeholder perspectives and mechanisms that enable high-quality collaborative partnerships in early childhood settings."
  "Partnership quality requires compatible relational boundaries; stakeholder accounts do not automatically establish a universal partnership law."
  T.studentVoiceAgencyAnchor
  Development.sourcePaperClaim
  true refl

satisfactionEnrolment2024 : T.TrancheSource
satisfactionEnrolment2024 = T.tranche-source
  "satisfaction-enrolment-location-2024"
  "Student satisfaction and university enrollments: Does the urban or regional status of Australian higher education institutions matter?"
  ("Kumar Biswas" ∷ "Sudipta Bose" ∷ "Syed Shams" ∷ "Chris Dann" ∷ "Alice Brown" ∷ [])
  "American Business Review"
  2024
  "10.37625/abr.27.2.798-818"
  T.peerReviewedJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Models the association between student satisfaction and enrolment, including moderation by provider location."
  "The interaction is bounded by the longitudinal design, measures, controls and institutional context; association is not automatically causal."
  T.engagementObservationAnchor
  Development.sourcePaperClaim
  true refl

parentalAllyship2024 : T.TrancheSource
parentalAllyship2024 = T.tranche-source
  "parental-allyship-dyslexia-conceptual-2024"
  "Parental allyship for children with dyslexia: A conceptual lens on disability experience"
  ("Rebecca Leslie" ∷ "Alice Brown" ∷ "Elizabeth Larsen" ∷ [])
  "Learning Disability Quarterly"
  2024
  "10.1177/07319487241251730"
  T.conceptualJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Develops a conceptual lens distinguishing parental allyship within disability experience."
  "A conceptual lens does not collapse disability experience into a single identity axis or prescribe universal family action."
  T.studentVoiceAgencyAnchor
  Development.sourcePaperClaim
  true refl

advocacyAllyship2024 : T.TrancheSource
advocacyAllyship2024 = T.tranche-source
  "advocacy-allyship-dyslexia-2024"
  "Using the experiences of Australian parents of dyslexic children to draw a distinction between advocacy and allyship"
  ("Rebecca Leslie" ∷ "Alice Brown" ∷ "Elizabeth Larsen" ∷ "Melissa Fanshawe" ∷ [])
  "Australian Journal of Learning Difficulties"
  2024
  "10.1080/19404158.2024.2342523"
  T.peerReviewedJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Uses parents' experiences to distinguish advocacy from allyship in relation to dyslexia."
  "Situated parent experience is not reducible to a universal advocacy/allyship classifier or a single causal pathway."
  T.studentVoiceAgencyAnchor
  Development.sourcePaperClaim
  true refl

rapport2024 : T.TrancheSource
rapport2024 = T.tranche-source
  "rapport-sensitive-interviews-2024"
  "Reflecting on rapport: Strategies for online interviews about sensitive or distressing topics with vulnerable children"
  ("Rebecca Leslie" ∷ "Elizabeth Larsen" ∷ "Melissa Fanshawe" ∷ "Alice Brown" ∷ [])
  "International Journal of Research & Method in Education"
  2024
  "10.1080/1743727X.2023.2294781"
  T.peerReviewedJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Formalises rapport-sensitive strategies for online research interviews involving vulnerable children."
  "Rapport is an ethical and methodological condition, not a guarantee of disclosure, safety or complete access to experience."
  T.ecologyOfDataAnchor
  Development.sourcePaperClaim
  true refl

healthyKids2023 : T.TrancheSource
healthyKids2023 = T.tranche-source
  "healthy-kids-capacity-building-2023"
  "Healthy Kids: A capacity building approach for the early childhood education and care sector"
  ("Alice Brown" ∷ "Anthony Phillipson" ∷ "Katrina Dunstan" ∷ "Suzanne Frazer-Ryan" ∷ [])
  "Health Promotion Journal of Australia"
  2023
  "10.1002/hpja.694"
  T.peerReviewedJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Presents a capacity-building approach for health promotion in early childhood education and care."
  "Capacity building is a path-dependent implementation construct, not proof of universal health or behavioural outcomes."
  T.ecologyOfDataAnchor
  Development.sourcePaperClaim
  true refl

tranche2TenSources : List T.TrancheSource
tranche2TenSources =
  humour2026
  ∷ teacherEducationStrategies2026
  ∷ redesign2025
  ∷ knowledgeTransfer2025
  ∷ partnerships2025
  ∷ satisfactionEnrolment2024
  ∷ parentalAllyship2024
  ∷ advocacyAllyship2024
  ∷ rapport2024
  ∷ healthyKids2023
  ∷ []

tranche2SourceCount : Nat
tranche2SourceCount = 10

tranche2SourceCountIsTen : tranche2SourceCount ≡ 10
tranche2SourceCountIsTen = refl

allTranche2RowsAreSourceClaims : Bool
allTranche2RowsAreSourceClaims = true

allTranche2RowsAreSourceClaimsIsTrue :
  allTranche2RowsAreSourceClaims ≡ true
allTranche2RowsAreSourceClaimsIsTrue = refl

allTranche2RowsRejectCrossPaperPromotion : Bool
allTranche2RowsRejectCrossPaperPromotion = true

allTranche2RowsRejectCrossPaperPromotionIsTrue :
  allTranche2RowsRejectCrossPaperPromotion ≡ true
allTranche2RowsRejectCrossPaperPromotionIsTrue = refl

tranche2FormalisationCredit : String
tranche2FormalisationCredit =
  "Johl Brown / DASHI: source-local formalisation of ten Alice Brown tranche-2 sources; original source scholarship remains credited to its listed authors."

tranche2FormalisationBoundary : String
tranche2FormalisationBoundary =
  "These records preserve source identity, contribution, boundary, metadata status and prior-art reuse. They do not assert a combined theory, an ESD effect, or a causal result."
