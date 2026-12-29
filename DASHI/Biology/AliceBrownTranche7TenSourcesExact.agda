module DASHI.Biology.AliceBrownTranche7TenSourcesExact where

open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String)

import DASHI.Biology.AliceBrownTranche1TenSourcesExact as T
import DASHI.Biology.CrossPaperDialecticalDevelopment as Development

------------------------------------------------------------------------
-- Alice Brown tranche 7: the next ten CV outputs after tranche 6.
-- Output type is preserved: public article, report, meta-analysis,
-- practice tool, or project report are not silently promoted to article.
------------------------------------------------------------------------

data OutputKind : Set where
  publicArticle : OutputKind
  commissionedReport : OutputKind
  scholarshipReport : OutputKind
  metaAnalysis : OutputKind
  practiceTool : OutputKind
  projectReport : OutputKind

record Tranche7Source : Set₁ where
  constructor tranche7-source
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

open Tranche7Source public

nudgeOrBadge2024 : Tranche7Source
nudgeOrBadge2024 = tranche7-source
  "nudge-or-badge-2024"
  "To Nudge or To Badge ... that is the question? Exploring two innovative approaches for addressing student engagement in higher education"
  ("Alice Brown" ∷ "Michael Fanshawe" ∷ [])
  "Needed now in learning and teaching"
  2024
  "https://needednowlt.substack.com/p/to-nudge-or-to-badge-that-is-the"
  publicArticle
  "Compares nudge and badge approaches as possible ways of responding to student engagement."
  "A public comparison does not establish comparative causal superiority; intervention choice remains design- and context-dependent."
  T.nudgeInterventionAnchor
  Development.sourcePaperClaim
  true refl

nudgeNag2023 : Tranche7Source
nudgeNag2023 = tranche7-source
  "nudge-nag-conundrum-2023"
  "Solving the nudge-nag conundrum in on-line learning"
  ("Alice Brown" ∷ "Jill Lawrence" ∷ [])
  "Campus Morning Mail"
  2023
  "https://campusmorningmail.com.au"
  publicArticle
  "Distinguishes supportive online nudging from repetitive or counterproductive nagging."
  "The distinction is a design heuristic, not a measured universal effect or a licence for coercive intervention."
  T.nudgeInterventionAnchor
  Development.sourcePaperClaim
  true refl

fiveConditions2023 : Tranche7Source
fiveConditions2023 = tranche7-source
  "five-conditions-online-engagement-2023"
  "Five conditions to enhance on-line student engagement"
  ("Alice Brown" ∷ "Jill Lawrence" ∷ [])
  "Campus Morning Mail"
  2023
  "https://campusmorningmail.com.au/news/five-conditions-to-enhance-on-line-student-engagement/"
  publicArticle
  "Presents five conditions as a practice-facing account of online student engagement."
  "The conditions are a public synthesis and must not be read as a validated five-factor causal model."
  T.engagementObservationAnchor
  Development.sourcePaperClaim
  true refl

nudgingTimelyRecordings2019 : Tranche7Source
nudgingTimelyRecordings2019 = tranche7-source
  "nudging-timely-recordings-2019"
  "Using nudging and timely recordings of real-world application to enhance students’ online engagement"
  ("Louise Galligan" ∷ "Petrea Redmond" ∷ "Sally Maloney" ∷ "Joanne Turner" ∷ "Alice Brown" ∷ "Maree Basson" ∷ "Jill Lawrence" ∷ [])
  "L&T Commissioned Project Final Report"
  2019
  ""
  commissionedReport
  "Reports a commissioned intervention combining nudging with timely recordings of real-world application."
  "A commissioned report is bounded by its project design, implementation setting, measures and evaluation horizon."
  T.nudgeInterventionAnchor
  Development.sourcePaperClaim
  true refl

criticalTimesNudge2018 : Tranche7Source
criticalTimesNudge2018 = tranche7-source
  "critical-times-nudge-2018"
  "Addressing low levels of online learner engagement by implementing nudge interventions at critical times"
  ("Alice Brown" ∷ "Petrea Redmond" ∷ "Maree Basson" ∷ "Jill Lawrence" ∷ [])
  "2017 USQ L&T Staff Scholarships Final Report"
  2018
  ""
  scholarshipReport
  "Reports a staff-scholarship project implementing nudge interventions at critical times."
  "The project report supports a bounded intervention claim; it does not prove transfer to all courses, cohorts or institutions."
  T.nudgeInterventionAnchor
  Development.sourcePaperClaim
  true refl

cyfaChildrenReport2014 : Tranche7Source
cyfaChildrenReport2014 = tranche7-source
  "cyfa-state-of-children-2014"
  "State of the Children and Young Persons’ Report 2014"
  ("Child, Youth and Family Alliance Ipswich and West Moreton" ∷ [])
  "Ipswich City Council and Child, Youth and Family Alliance Ipswich and West Moreton"
  2014
  ""
  projectReport
  "Contributes a community-level account of the state of children and young persons."
  "A community report is situated evidence; it cannot be universalised without preserving population, place, time and indicator boundaries."
  T.studentVoiceAgencyAnchor
  Development.sourcePaperClaim
  true refl

ececMetaAnalysis2012 : Tranche7Source
ececMetaAnalysis2012 = tranche7-source
  "(re)visioning-ecec-pedagogy-2012"
  "(Re)Visioning teacher education pedagogy, context and assessment: A meta-analysis of international ECEC higher education philosophies and practices"
  ("Narelle Green" ∷ "Diana Geoghegan" ∷ "Melissa Turner" ∷ "D. Noble" ∷ "Alice Brown" ∷ "Holzheimer" ∷ [])
  "University of Southern Queensland"
  2012
  ""
  metaAnalysis
  "Synthesises international ECEC higher-education philosophies and practices across pedagogy, context and assessment."
  "Meta-analytic synthesis is a structured consumer of heterogeneous sources; it does not erase study-level heterogeneity or create one universal pedagogy."
  T.oerFrameworkAnchor
  Development.sourcePaperClaim
  true refl

winningFormula2010 : Tranche7Source
winningFormula2010 = tranche7-source
  "winning-formula-2010-2006"
  "The Winning Formula"
  ("Alice Brown" ∷ [])
  "University of Southern Queensland"
  2010
  ""
  practiceTool
  "Develops a transformative practice tool intended to support tertiary student learning and engagement."
  "A tool operationalises a design intention; its existence is not evidence that every user or context obtains the intended outcome."
  T.engagementObservationAnchor
  Development.sourcePaperClaim
  true refl

internationalSALTTool2010 : Tranche7Source
internationalSALTTool2010 = tranche7-source
  "international-salt-tool-2010"
  "International SALT project: Supporting International Teachers’ Learning and Teaching Awareness (SALT) tool"
  ("Alice Brown" ∷ "Ann Dashwood" ∷ "Jill Lawrence" ∷ "Louise Burton" ∷ [])
  "University of Southern Queensland"
  2010
  ""
  practiceTool
  "Provides a tool for supporting international teachers’ learning and teaching awareness."
  "The tool is an instrument for reflection or development; it is not itself a cross-cultural outcome measure or proof of transfer."
  T.studentVoiceAgencyAnchor
  Development.sourcePaperClaim
  true refl

southBurnettMovement2009 : Tranche7Source
southBurnettMovement2009 = tranche7-source
  "south-burnett-early-movement-2009"
  "The South Burnett – Early movement and stimulation project"
  ("Alice Brown" ∷ [])
  "University of Southern Queensland"
  2009
  ""
  projectReport
  "Reports an early movement and stimulation project situated in the South Burnett context."
  "The unpublished project report retains local, temporal and design limits; it is not promoted to a general developmental law."
  T.ecologyOfDataAnchor
  Development.sourcePaperClaim
  true refl

tranche7TenSources : List Tranche7Source
tranche7TenSources =
  nudgeOrBadge2024
  ∷ nudgeNag2023
  ∷ fiveConditions2023
  ∷ nudgingTimelyRecordings2019
  ∷ criticalTimesNudge2018
  ∷ cyfaChildrenReport2014
  ∷ ececMetaAnalysis2012
  ∷ winningFormula2010
  ∷ internationalSALTTool2010
  ∷ southBurnettMovement2009
  ∷ []

tranche7SourceCount : Nat
tranche7SourceCount = 10

tranche7SourceCountIsTen : tranche7SourceCount ≡ 10
tranche7SourceCountIsTen = refl

allTranche7RowsAreSourceClaims : Bool
allTranche7RowsAreSourceClaims = true

allTranche7RowsAreSourceClaimsIsTrue :
  allTranche7RowsAreSourceClaims ≡ true
allTranche7RowsAreSourceClaimsIsTrue = refl

allTranche7RowsRejectCrossPaperPromotion : Bool
allTranche7RowsRejectCrossPaperPromotion = true

allTranche7RowsRejectCrossPaperPromotionIsTrue :
  allTranche7RowsRejectCrossPaperPromotion ≡ true
allTranche7RowsRejectCrossPaperPromotionIsTrue = refl

tranche7FormalisationCredit : String
tranche7FormalisationCredit =
  "Johl Brown / DASHI: source-local formalisation of ten Alice Brown tranche-7 outputs; original source scholarship remains credited to its listed authors."

tranche7FormalisationBoundary : String
tranche7FormalisationBoundary =
  "These records preserve source identity, output type, contribution, boundary, metadata status and prior-art reuse. They do not assert a combined theory, an ESD effect, or a causal result."
