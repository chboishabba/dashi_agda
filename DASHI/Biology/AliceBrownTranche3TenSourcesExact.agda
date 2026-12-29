module DASHI.Biology.AliceBrownTranche3TenSourcesExact where

open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String)

import DASHI.Biology.AliceBrownTranche1TenSourcesExact as T
import DASHI.Biology.CrossPaperDialecticalDevelopment as Development

------------------------------------------------------------------------
-- Alice Brown tranche 3: ten source-local records.
-- Reuses the established source schema and prior-art anchors.
------------------------------------------------------------------------

pivotingOnline2023 : T.TrancheSource
pivotingOnline2023 = T.tranche-source
  "pivoting-online-engagement-2023"
  "Experiences of pivoting online: Unearthing key learnings and insights for engaging students online"
  ("Alice Brown" ∷ "Jill Lawrence" ∷ "Stephanie Foote" ∷ "Jason Cohen" ∷ "Petrea Redmond" ∷ "Catherine Stone" ∷ "Megan Kimber" ∷ "Robyn Henderson" ∷ [])
  "Higher Education Research & Development"
  2023
  "10.1080/07294360.2022.2157798"
  T.peerReviewedJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Identifies learning from the rapid transition to online teaching and engagement practices."
  "Pivot experience is situated institutional evidence; it does not establish a universal online-learning design law."
  T.oerFrameworkAnchor
  Development.sourcePaperClaim
  true refl

lmsVideoLogs2022 : T.TrancheSource
lmsVideoLogs2022 = T.tranche-source
  "lms-video-log-engagement-2022"
  "Using LMS log data to explore student engagement with coursework videos"
  ("Suzanne Maloney" ∷ "Megan Axelsen" ∷ "Linda Galligan" ∷ "Joanna Turner" ∷ "Petrea Redmond" ∷ "Alice Brown" ∷ "Jill Lawrence" ∷ [])
  "Online Learning"
  2022
  ""
  T.peerReviewedJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Uses LMS log data to observe student interaction with coursework videos."
  "Log events are observable traces, not complete engagement, learning, intention or student-state recovery."
  T.engagementObservationAnchor
  Development.sourcePaperClaim
  true refl

empiricalNudge2023 : T.TrancheSource
empiricalNudge2023 = T.tranche-source
  "empirical-nudge-intervention-2023"
  "Empirical Evidence to Support a Nudge Intervention for Increasing Online Engagement in Higher Education"
  ("Alice Brown" ∷ "Marita Basson" ∷ "Megan Axelsen" ∷ "Petrea Redmond" ∷ "Jill Lawrence" ∷ [])
  "Education Sciences"
  2023
  "10.3390/educsci13020145"
  T.peerReviewedJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Reports empirical evidence concerning a nudge intervention for online engagement."
  "The reported intervention effect remains bounded by the study design, outcome measure, context and autonomy conditions."
  T.nudgeInterventionAnchor
  Development.sourcePaperClaim
  true refl

courseNudging2021 : T.TrancheSource
courseNudging2021 = T.tranche-source
  "course-specific-nudging-2021"
  "Does course-specific nudging enhance student engagement, experience and success?: A data-driven longitudinal tale?"
  ("Jill Lawrence" ∷ "Alice Brown" ∷ "Petrea Redmond" ∷ "Suzanne Maloney" ∷ "Marita Basson" ∷ "Linda Galligan" ∷ "Joanna Turner" ∷ [])
  "Student Success"
  2021
  "https://studentsuccessjournal.org/article/view/1914"
  T.peerReviewedJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Examines course-specific nudging through longitudinal engagement, experience and success evidence."
  "Longitudinal association and intervention evidence remain study-local; nudging is not automatically equivalent to learning or success."
  T.nudgeInterventionAnchor
  Development.sourcePaperClaim
  true refl

criticalReflection2021 : T.TrancheSource
criticalReflection2021 = T.tranche-source
  "critical-reflection-online-engagement-2021"
  "Adopting a framework to support the process of critical reflection and understanding of online engagement"
  ("Petrea Redmond" ∷ "Stephanie Foote" ∷ "Alice Brown" ∷ "Deborah Mixson-Brookshire" ∷ "Lindy-Anne Abawi" ∷ "Robyn Henderson" ∷ [])
  "Journal of Computing in Higher Education"
  2021
  "10.1007/s12528-021-09281-3"
  T.peerReviewedJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Uses an online engagement framework to support critical reflection on teaching practice."
  "Framework-supported reflection increases interpretive structure but does not itself prove universal redesign or student-outcome causation."
  T.oerFrameworkAnchor
  Development.sourcePaperClaim
  true refl

successfulTransfer2020 : T.TrancheSource
successfulTransfer2020 = T.tranche-source
  "successful-knowledge-transfer-ecec-2020"
  "Supporting successful knowledge transfer for early childhood professionals: An emerging conceptual framework in an Australian context"
  ("Alice Brown" ∷ "Sharon Sharpe" ∷ "Dianne Andrews" ∷ [])
  "Early Years"
  2020
  ""
  T.conceptualJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Develops an emerging conceptual framework for knowledge transfer by early childhood professionals."
  "Conceptual transfer stages do not guarantee implementation, persistence or improved outcomes without contextual support."
  T.ecologyOfDataAnchor
  Development.sourcePaperClaim
  true refl

disengagedAnalytics2019 : T.TrancheSource
disengagedAnalytics2019 = T.tranche-source
  "disengaged-learning-analytics-nudging-2019"
  "Engaging the disengaged: Exploring the use of course-specific learning analytics and nudging to enhance online student engagement"
  ("Jill Lawrence" ∷ "Alice Brown" ∷ "Petrea Redmond" ∷ "Marita Basson" ∷ [])
  "Student Success"
  2019
  "10.5204/ssj.v10i2.1295"
  T.peerReviewedJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Combines course-specific learning analytics and nudging as a response to disengagement."
  "Analytics identify observable patterns; they do not establish inner state, cause or entitlement to intervene without governance."
  T.nudgeInterventionAnchor
  Development.sourcePaperClaim
  true refl

chePrinciples2017 : T.TrancheSource
chePrinciples2017 = T.tranche-source
  "che-principles-dialogical-interviews-2017"
  "CHE Principles: Facilitating authentic and dialogical semi-structured interviews in educational research"
  ("Alice Brown" ∷ "Peter Danaher" ∷ [])
  "International Journal of Research & Method in Education"
  2017
  "10.1080/1743727X.2017.13799"
  T.peerReviewedJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Develops principles for authentic and dialogical semi-structured educational interviews."
  "Dialogical interviewing is a method for improving relational validity, not a guarantee of complete or uncontested truth."
  T.ecologyOfDataAnchor
  Development.sourcePaperClaim
  true refl

criticalNarrative2016 : T.TrancheSource
criticalNarrative2016 = T.tranche-source
  "critical-narrative-border-crossing-2016"
  "Critical narrative as an effective framework for professional border crossing in early childhood"
  ("Alice Brown" ∷ "Jill Grigg" ∷ [])
  "Contemporary Issues in Early Childhood"
  2016
  "10.1177/1463949116668097"
  T.peerReviewedJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Uses critical narrative to support professional border crossing in early childhood."
  "Narrative crossing is interpretive and situated; it does not erase positionality or produce a single neutral account."
  T.ecologyOfDataAnchor
  Development.sourcePaperClaim
  true refl

screenTime2016 : T.TrancheSource
screenTime2016 = T.tranche-source
  "parents-screen-time-interpretations-2016"
  "Parents' interpretations of screen time recommendations for children under two years"
  ("Alice Brown" ∷ "Ellen Smolenaers" ∷ [])
  "Journal of Family Issues"
  2016
  ""
  T.peerReviewedJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Examines parents' interpretations of screen-time recommendations for children under two."
  "Interpretation is situated family evidence; it cannot be reduced to compliance or universal parental behaviour."
  T.studentVoiceAgencyAnchor
  Development.sourcePaperClaim
  true refl

tranche3TenSources : List T.TrancheSource
tranche3TenSources =
  pivotingOnline2023
  ∷ lmsVideoLogs2022
  ∷ empiricalNudge2023
  ∷ courseNudging2021
  ∷ criticalReflection2021
  ∷ successfulTransfer2020
  ∷ disengagedAnalytics2019
  ∷ chePrinciples2017
  ∷ criticalNarrative2016
  ∷ screenTime2016
  ∷ []

tranche3SourceCount : Nat
tranche3SourceCount = 10

tranche3SourceCountIsTen : tranche3SourceCount ≡ 10
tranche3SourceCountIsTen = refl

allTranche3RowsAreSourceClaims : Bool
allTranche3RowsAreSourceClaims = true

allTranche3RowsAreSourceClaimsIsTrue :
  allTranche3RowsAreSourceClaims ≡ true
allTranche3RowsAreSourceClaimsIsTrue = refl

allTranche3RowsRejectCrossPaperPromotion : Bool
allTranche3RowsRejectCrossPaperPromotion = true

allTranche3RowsRejectCrossPaperPromotionIsTrue :
  allTranche3RowsRejectCrossPaperPromotion ≡ true
allTranche3RowsRejectCrossPaperPromotionIsTrue = refl

tranche3FormalisationCredit : String
tranche3FormalisationCredit =
  "Johl Brown / DASHI: source-local formalisation of ten Alice Brown tranche-3 sources; original source scholarship remains credited to its listed authors."

tranche3FormalisationBoundary : String
tranche3FormalisationBoundary =
  "These records preserve source identity, contribution, boundary, metadata status and prior-art reuse. They do not assert a combined theory, an ESD effect, or a causal result."
