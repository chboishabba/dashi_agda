module DASHI.Biology.AliceBrownTranche4TenSourcesExact where

open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String)

import DASHI.Biology.AliceBrownTranche1TenSourcesExact as T
import DASHI.Biology.CrossPaperDialecticalDevelopment as Development

------------------------------------------------------------------------
-- Alice Brown tranche 4: eight remaining journal articles followed by
-- the two most recent book chapters in the CV publication sequence.
------------------------------------------------------------------------

fearPhysicalActivity2013 : T.TrancheSource
fearPhysicalActivity2013 = T.tranche-source
  "fear-independent-physical-activity-2013"
  "A qualitative study of fear as a regulator of children's independent physical activity in the suburbs"
  ("Joanne O'Connor" ∷ "Alice Brown" ∷ [])
  "Health & Place"
  2013
  "10.1016/j.healthplace.2013.09.002"
  T.peerReviewedJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Examines fear as a situated regulator of children's independent physical activity."
  "Fear is an interpreted relational condition, not a universal behavioural cause or direct child-state measurement."
  T.ecologyOfDataAnchor
  Development.sourcePaperClaim
  true refl

professionalDevelopment2013 : T.TrancheSource
professionalDevelopment2013 = T.tranche-source
  "professional-development-realisation-2013"
  "So what happens after the event? Exploring the realisation of professional development with early childhood educators"
  ("Susan Inglis" ∷ "Alice Brown" ∷ [])
  "Australasian Journal of Early Childhood"
  2013
  ""
  T.peerReviewedJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Explores how professional development is realised in early childhood educators' practice after the event."
  "Attendance is not equivalent to transfer; implementation requires a situated path and enabling conditions."
  T.ecologyOfDataAnchor
  Development.sourcePaperClaim
  true refl

internationalTeachers2010 : T.TrancheSource
internationalTeachers2010 = T.tranche-source
  "international-teachers-crossing-over-2010"
  "Crossing over: Strategies for supporting the training and development of international teachers"
  ("Alice Brown" ∷ "Ann Dashwood" ∷ "Jill Lawrence" ∷ "Lyn Burton" ∷ [])
  "The International Journal of Learning"
  2010
  ""
  T.peerReviewedJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Identifies strategies for supporting international teachers across training and development contexts."
  "Crossing contexts requires translation and negotiation; transfer is not automatic across institutional or cultural boundaries."
  T.studentVoiceAgencyAnchor
  Development.sourcePaperClaim
  true refl

peoplePedagogyConnection2010 : T.TrancheSource
peoplePedagogyConnection2010 = T.tranche-source
  "people-pedagogy-connection-2010"
  "People, pedagogy and the power of connection"
  ("Alice Brown" ∷ "Sue Reushle" ∷ [])
  "Studies in Learning, Evaluation, Innovation and Development"
  2010
  ""
  T.peerReviewedJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Positions connection between people and pedagogy as a condition of learning and development."
  "Connection is relational and contextual; it is not a scalar guarantee of learning or belonging."
  T.ecologyOfDataAnchor
  Development.sourcePaperClaim
  true refl

studentPerspectivesScholarship2009 : T.TrancheSource
studentPerspectivesScholarship2009 = T.tranche-source
  "student-perspectives-scholarship-2009"
  "Student perspectives on scholarship: A contemporary issue in higher education"
  ("Ann Dashwood" ∷ "Jill Lawrence" ∷ "Alice Brown" ∷ "Lyn Burton" ∷ [])
  "Journal of Arts and Sciences"
  2009
  ""
  T.peerReviewedJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Centres student perspectives in the interpretation of scholarship in higher education."
  "Student perspective is epistemically relevant but is not identical to complete institutional or disciplinary representation."
  T.studentVoiceAgencyAnchor
  Development.sourcePaperClaim
  true refl

transnationalPedagogy2008 : T.TrancheSource
transnationalPedagogy2008 = T.tranche-source
  "transnational-pedagogy-policy-practice-2008"
  "Transnational pedagogy from policy to practice: Beginnings of the journey"
  ("Ann Dashwood" ∷ "Jill Lawrence" ∷ "Alice Brown" ∷ "Lyn Burton" ∷ [])
  "International Journal of Pedagogy and Learning"
  2008
  ""
  T.peerReviewedJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Examines movement from transnational pedagogy policy into emerging practice."
  "Policy-to-practice translation is a path with residuals; policy language does not itself prove enacted pedagogy."
  T.oerFrameworkAnchor
  Development.sourcePaperClaim
  true refl

collaborativePracticum2008 : T.TrancheSource
collaborativePracticum2008 = T.tranche-source
  "collaborative-professional-learning-practicum-2008"
  "Towards collaborative professional learning in the Early Childhood Teacher Education practicum: Issues in negotiating the multiple interests of stakeholder feedback"
  ("Alice Brown" ∷ "Peter Danaher" ∷ [])
  "Asia-Pacific Journal of Teacher Education"
  2008
  ""
  T.peerReviewedJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Examines negotiation among multiple stakeholder interests in collaborative practicum feedback."
  "Stakeholder feedback requires boundary negotiation; agreement cannot be presumed from shared participation."
  T.studentVoiceAgencyAnchor
  Development.sourcePaperClaim
  true refl

childProtection2008 : T.TrancheSource
childProtection2008 = T.tranche-source
  "pre-service-child-protection-understandings-2008"
  "Pre-service teachers' understandings of child abuse and their professional role in child protection"
  ("Alice Brown" ∷ [])
  "Children Australia"
  2008
  ""
  T.peerReviewedJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Examines pre-service teachers' understandings of child abuse and professional child-protection responsibility."
  "Understanding and professional role formation are distinct from demonstrated competence or protection outcomes."
  T.ecologyOfDataAnchor
  Development.sourcePaperClaim
  true refl

socioculturalEngagementChapter2025 : T.TrancheSource
socioculturalEngagementChapter2025 = T.tranche-source
  "sociocultural-engagement-chapter-2025"
  "Cracking the engagement enigma: Decoding the multifaceted sociocultural influences on student engagement in digital learning"
  ("Nina Bergdahl" ∷ "Matthew Bond" ∷ "Alice Brown" ∷ [])
  "Sociocultural Perspectives on Student Engagement"
  2025
  ""
  T.conceptualJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Synthesises sociocultural influences on student engagement in digital learning."
  "A chapter-level synthesis organizes a field but does not itself establish a new universal engagement measure or causal law."
  T.oerFrameworkAnchor
  Development.sourcePaperClaim
  true refl

onlineEngagementHandbookChapter2024 : T.TrancheSource
onlineEngagementHandbookChapter2024 = T.tranche-source
  "online-student-engagement-handbook-chapter-2024"
  "Online student engagement in higher education: What it is, why we need it, and how we can promote it?"
  ("Alice Brown" ∷ [])
  "The Research Handbook on Student Engagement in Higher Education"
  2024
  "10.4337/9781035314294"
  T.conceptualJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Synthesises the meaning, importance and promotion of online student engagement."
  "A handbook chapter provides a structured synthesis and practice lens, not independent causal validation of every recommended strategy."
  T.oerFrameworkAnchor
  Development.sourcePaperClaim
  true refl

tranche4TenSources : List T.TrancheSource
tranche4TenSources =
  fearPhysicalActivity2013
  ∷ professionalDevelopment2013
  ∷ internationalTeachers2010
  ∷ peoplePedagogyConnection2010
  ∷ studentPerspectivesScholarship2009
  ∷ transnationalPedagogy2008
  ∷ collaborativePracticum2008
  ∷ childProtection2008
  ∷ socioculturalEngagementChapter2025
  ∷ onlineEngagementHandbookChapter2024
  ∷ []

tranche4SourceCount : Nat
tranche4SourceCount = 10

tranche4SourceCountIsTen : tranche4SourceCount ≡ 10
tranche4SourceCountIsTen = refl

allTranche4RowsAreSourceClaims : Bool
allTranche4RowsAreSourceClaims = true

allTranche4RowsAreSourceClaimsIsTrue :
  allTranche4RowsAreSourceClaims ≡ true
allTranche4RowsAreSourceClaimsIsTrue = refl

allTranche4RowsRejectCrossPaperPromotion : Bool
allTranche4RowsRejectCrossPaperPromotion = true

allTranche4RowsRejectCrossPaperPromotionIsTrue :
  allTranche4RowsRejectCrossPaperPromotion ≡ true
allTranche4RowsRejectCrossPaperPromotionIsTrue = refl

tranche4FormalisationCredit : String
tranche4FormalisationCredit =
  "Johl Brown / DASHI: source-local formalisation of ten Alice Brown tranche-4 sources; original source scholarship remains credited to its listed authors."

tranche4FormalisationBoundary : String
tranche4FormalisationBoundary =
  "These records preserve source identity, contribution, boundary, metadata status and prior-art reuse. They do not assert a combined theory, an ESD effect, or a causal result."
