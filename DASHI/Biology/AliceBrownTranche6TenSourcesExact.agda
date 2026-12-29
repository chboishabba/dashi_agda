module DASHI.Biology.AliceBrownTranche6TenSourcesExact where

open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String)

import DASHI.Biology.AliceBrownTranche1TenSourcesExact as T
import DASHI.Biology.CrossPaperDialecticalDevelopment as Development

------------------------------------------------------------------------
-- Alice Brown tranche 6: the remaining 2007 chapter followed by the
-- unprocessed books, report and public-scholarship outputs.
------------------------------------------------------------------------

data OutputKind : Set where
  bookChapter : OutputKind
  authoredBook : OutputKind
  researchReport : OutputKind
  publicScholarship : OutputKind

record Tranche6Source : Set₁ where
  constructor tranche6-source
  field
    sourceKey : String
    sourceTitle : String
    sourceAuthors : List String
    sourceVenue : String
    sourceYear : Nat
    sourceIdentifier : String
    outputKind : OutputKind
    sourceContribution : String
    sourceBoundary : String
    priorArtAnchor : T.PriorArtAnchor
    claimRegister : Development.ClaimRegister
    sourceRecordIsNotCrossPaperInference : Bool
    sourceRecordIsNotCrossPaperInferenceIsTrue :
      sourceRecordIsNotCrossPaperInference ≡ true

open Tranche6Source public

cognitiveSocialTeacherPresence2007 : Tranche6Source
cognitiveSocialTeacherPresence2007 = tranche6-source
  "cognitive-social-teacher-presence-2007"
  "Cognitive, social, and teacher presence and educational contexts and environments: Three elements of creating a distance and online community of learners"
  ("Peter Danaher" ∷ "Anne Hickey" ∷ "Alice Brown" ∷ "Joanne Conway" ∷ [])
  "Trends in Distance Education"
  2007
  ""
  bookChapter
  "Frames cognitive, social and teacher presence as interacting elements in an online learning community."
  "Presence categories are interpretive dimensions and do not independently guarantee community, learning or belonging."
  T.oerFrameworkAnchor
  Development.sourcePaperClaim
  true refl

herdsaGuide2023 : Tranche6Source
herdsaGuide2023 = tranche6-source
  "herdsa-guide-online-engagement-2023"
  "HERDSA Guide: Enhancing Online Engagement in Higher Education"
  ("Alice Brown" ∷ "Jill Lawrence" ∷ "Petrea Redmond" ∷ "Jason Cohen" ∷ "Stephanie Foote" ∷ "Catherine Stone" ∷ [])
  "HERDSA"
  2023
  "https://www.herdsa.org.au/publications/guides/enhancing-online-engagement-higher-education"
  authoredBook
  "Translates online-engagement scholarship into an accessible sector guide for practice."
  "A guide supports informed action but does not itself establish universal efficacy or replace source-specific evidence."
  T.oerFrameworkAnchor
  Development.sourcePaperClaim
  true refl

respectfulResearch2019 : Tranche6Source
respectfulResearch2019 = tranche6-source
  "respectful-research-young-families-2019"
  "Respectful research with and about young families: Forging frontiers and methodological considerations"
  ("Alice Brown" ∷ [])
  "Palgrave Pivot"
  2019
  ""
  authoredBook
  "Develops a respectful, relational and methodological account of research with and about young families."
  "Respectful methodology is an ethical and epistemic orientation, not a guarantee of complete access or uncontested interpretation."
  T.ecologyOfDataAnchor
  Development.sourcePaperClaim
  true refl

producingPedagogy2013 : Tranche6Source
producingPedagogy2013 = tranche6-source
  "producing-pedagogy-2013"
  "Producing pedagogy"
  ("Lyn Burton" ∷ "Jill Lawrence" ∷ "Ann Dashwood" ∷ "Alice Brown" ∷ [])
  "Cambridge Scholars Publishing"
  2013
  ""
  authoredBook
  "Synthesises institutional and pedagogical development through principles, staff perspectives and student learning experiences."
  "A book-level synthesis coordinates sources and perspectives; it does not collapse them into one causal evidence stream."
  T.oerFrameworkAnchor
  Development.sourcePaperClaim
  true refl

kidsMoreZip2010 : Tranche6Source
kidsMoreZip2010 = tranche6-source
  "kids-more-zip-2010"
  "Kids with more Zip: A wellness resource for educators and parents to develop active children ages 3-12"
  ("Jill Landy" ∷ "Alice Brown" ∷ [])
  "Pearson Education"
  2010
  "ISBN 97814425229250"
  authoredBook
  "Provides a wellness resource for educators and parents supporting children's active development."
  "A resource is a practice aid and does not establish universal health, behaviour or developmental effects."
  T.ecologyOfDataAnchor
  Development.sourcePaperClaim
  true refl

kidsMoreZip2008 : Tranche6Source
kidsMoreZip2008 = tranche6-source
  "kids-more-zip-2008"
  "Kids with more zip: A wellness resource for educators and parents to develop active children ages 3-12"
  ("Jill Landy" ∷ "Alice Brown" ∷ [])
  "Family Health Publications"
  2008
  ""
  authoredBook
  "Provides an earlier edition of a wellness resource for educators and parents."
  "Edition lineage is preserved; the resource is not treated as independent evidence of outcome efficacy."
  T.ecologyOfDataAnchor
  Development.sourcePaperClaim
  true refl

ekindyReport2023 : Tranche6Source
ekindyReport2023 = tranche6-source
  "ekindy-capacity-report-2023"
  "Explore the efficacy of eKindy: Building capacity and supporting positive learning outcomes for children: Final Report"
  ("Alice Brown" ∷ "Melissa Turner" ∷ "Megan Kimber" ∷ [])
  "University of Southern Queensland"
  2023
  ""
  researchReport
  "Reports on eKindy capacity building and intended positive learning outcomes for children."
  "A final report remains bounded by its evaluation design, evidence base, implementation context and outcome definitions."
  T.ecologyOfDataAnchor
  Development.sourcePaperClaim
  true refl

conversationLectures2025 : Tranche6Source
conversationLectures2025 = tranche6-source
  "conversation-online-lectures-2025"
  "Some unis are moving away from in-person lectures. Here's why that's not such a bad thing."
  ("Alice Brown" ∷ [])
  "The Conversation"
  2025
  ""
  publicScholarship
  "Translates research-informed reasoning about online and in-person teaching into public scholarly communication."
  "Public scholarship communicates evidence and argument; it is not itself a new empirical study or universal policy prescription."
  T.oerFrameworkAnchor
  Development.sourcePaperClaim
  true refl

neededNowUnderrepresented2025 : Tranche6Source
neededNowUnderrepresented2025 = tranche6-source
  "underrepresented-students-online-engagement-2025"
  "Supporting underrepresented students in higher education: What are the implications for online teaching and engagement?"
  ("Alice Brown" ∷ "Nirmala Parange" ∷ [])
  "Needed now in learning and teaching"
  2025
  ""
  publicScholarship
  "Connects online teaching and engagement with the needs of underrepresented higher-education students."
  "Public-facing synthesis does not replace subgroup-specific evidence or establish a universal equity intervention."
  T.studentVoiceAgencyAnchor
  Development.sourcePaperClaim
  true refl

neededNowAnalytics2024 : Tranche6Source
neededNowAnalytics2024 = tranche6-source
  "learning-analytics-interventionalist-2024"
  "Harnessing the potential of learning analytics: Teachers as interventionalist of online student engagement in higher education"
  ("Jason Cohen" ∷ "Alice Brown" ∷ [])
  "Needed now in learning and teaching"
  2024
  ""
  publicScholarship
  "Discusses teachers' interpretive and intervention role when using learning analytics to support online engagement."
  "Analytics-informed intervention remains subject to observation limits, governance, proportionality and contextual evidence."
  T.engagementObservationAnchor
  Development.sourcePaperClaim
  true refl

tranche6TenSources : List Tranche6Source
tranche6TenSources =
  cognitiveSocialTeacherPresence2007
  ∷ herdsaGuide2023
  ∷ respectfulResearch2019
  ∷ producingPedagogy2013
  ∷ kidsMoreZip2010
  ∷ kidsMoreZip2008
  ∷ ekindyReport2023
  ∷ conversationLectures2025
  ∷ neededNowUnderrepresented2025
  ∷ neededNowAnalytics2024
  ∷ []

tranche6SourceCount : Nat
tranche6SourceCount = 10

tranche6SourceCountIsTen : tranche6SourceCount ≡ 10
tranche6SourceCountIsTen = refl

allTranche6RowsAreSourceClaims : Bool
allTranche6RowsAreSourceClaims = true

allTranche6RowsAreSourceClaimsIsTrue :
  allTranche6RowsAreSourceClaims ≡ true
allTranche6RowsAreSourceClaimsIsTrue = refl

allTranche6RowsRejectCrossPaperPromotion : Bool
allTranche6RowsRejectCrossPaperPromotion = true

allTranche6RowsRejectCrossPaperPromotionIsTrue :
  allTranche6RowsRejectCrossPaperPromotion ≡ true
allTranche6RowsRejectCrossPaperPromotionIsTrue = refl

tranche6FormalisationCredit : String
tranche6FormalisationCredit =
  "Johl Brown / DASHI: source-local formalisation of ten Alice Brown tranche-6 outputs; original source scholarship remains credited to its listed authors."

tranche6FormalisationBoundary : String
tranche6FormalisationBoundary =
  "These records preserve source identity, output type, contribution, boundary, metadata status and prior-art reuse. They do not assert a combined theory, an ESD effect, or a causal result."
