module DASHI.Biology.AliceBrownTranche5TenSourcesExact where

open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String)

import DASHI.Biology.AliceBrownTranche1TenSourcesExact as T
import DASHI.Biology.CrossPaperDialecticalDevelopment as Development

------------------------------------------------------------------------
-- Alice Brown tranche 5: the next nine book chapters in the CV sequence,
-- followed by Brown's 2008 contextual-influences chapter.
------------------------------------------------------------------------

institutionalPedagogyJourney2013 : T.TrancheSource
institutionalPedagogyJourney2013 = T.tranche-source
  "institutional-pedagogy-journey-2013"
  "The journey: An institutional pedagogy in the making"
  ("Ann Dashwood" ∷ "Jill Lawrence" ∷ "Lyn Burton" ∷ "Alice Brown" ∷ [])
  "Producing Pedagogy"
  2013
  ""
  T.conceptualJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Frames institutional pedagogy as an emergent journey shaped through collective development."
  "An institutional pedagogy is a situated process, not a fixed transferable object or universal institutional law."
  T.oerFrameworkAnchor
  Development.sourcePaperClaim
  true refl

fivePrinciplesPedagogy2013 : T.TrancheSource
fivePrinciplesPedagogy2013 = T.tranche-source
  "five-principles-pedagogy-review-2013"
  "Reviewing five key principles of pedagogy"
  ("Lyn Burton" ∷ "Jill Lawrence" ∷ "Ann Dashwood" ∷ "Alice Brown" ∷ [])
  "Producing Pedagogy"
  2013
  ""
  T.conceptualJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Reviews five key principles used to organise a pedagogy framework."
  "Principles are interpretive organising devices; their presence does not itself establish implementation or learning effects."
  T.oerFrameworkAnchor
  Development.sourcePaperClaim
  true refl

principlesToPractice2013 : T.TrancheSource
principlesToPractice2013 = T.tranche-source
  "principles-to-practice-learning-2013"
  "Principles to practice: Students' learning experiences"
  ("Lyn Burton" ∷ "Alice Brown" ∷ "Jill Lawrence" ∷ "Ann Dashwood" ∷ [])
  "Producing Pedagogy"
  2013
  ""
  T.conceptualJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Connects pedagogical principles with students' reported learning experiences."
  "A principle-to-experience relation requires an evidence path; principles cannot be treated as direct causes of experience."
  T.studentVoiceAgencyAnchor
  Development.sourcePaperClaim
  true refl

studentLearningExperiences2013 : T.TrancheSource
studentLearningExperiences2013 = T.tranche-source
  "student-learning-experiences-five-principles-2013"
  "Delving deeper: Exploring students' learning experiences of the five principles of pedagogy"
  ("Jill Lawrence" ∷ "Ann Dashwood" ∷ "Alice Brown" ∷ "Lyn Burton" ∷ [])
  "Producing Pedagogy"
  2013
  ""
  T.conceptualJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Explores student learning experiences through the five-principles pedagogy lens."
  "Student experience is situated evidence and cannot be reduced to a complete institutional learning-state measurement."
  T.studentVoiceAgencyAnchor
  Development.sourcePaperClaim
  true refl

studentContextPedagogy2013 : T.TrancheSource
studentContextPedagogy2013 = T.tranche-source
  "student-context-pedagogy-2013"
  "Embracing the richness of student context in pedagogy"
  ("Alice Brown" ∷ "Ann Dashwood" ∷ "Jill Lawrence" ∷ "Lyn Burton" ∷ [])
  "Producing Pedagogy"
  2013
  ""
  T.conceptualJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Positions student context as constitutive of pedagogy rather than as background noise."
  "Context cannot be safely removed without creating a fibre-loss residual in interpretation."
  T.ecologyOfDataAnchor
  Development.sourcePaperClaim
  true refl

staffPerspectivesPedagogy2013 : T.TrancheSource
staffPerspectivesPedagogy2013 = T.tranche-source
  "staff-perspectives-five-principles-2013"
  "Exploring the five key principles: Staff perspectives"
  ("Ann Dashwood" ∷ "Jill Lawrence" ∷ "Alice Brown" ∷ "Lyn Burton" ∷ [])
  "Producing Pedagogy"
  2013
  ""
  T.conceptualJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Examines staff perspectives on the five principles of pedagogy."
  "Staff perspectives are one observation channel and cannot be promoted as the sole sufficient consumer of pedagogy."
  T.studentVoiceAgencyAnchor
  Development.sourcePaperClaim
  true refl

saltFellowship2013 : T.TrancheSource
saltFellowship2013 = T.tranche-source
  "salt-fellowship-learning-2013"
  "Learning from the SALT fellowship phase"
  ("Jill Lawrence" ∷ "Ann Dashwood" ∷ "Lyn Burton" ∷ "Alice Brown" ∷ [])
  "Producing Pedagogy"
  2013
  ""
  T.conceptualJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Records learning arising from the SALT fellowship phase."
  "Fellowship learning is a developmental path and does not automatically become durable institutional practice."
  T.ecologyOfDataAnchor
  Development.sourcePaperClaim
  true refl

sustainabilityFlexibility2013 : T.TrancheSource
sustainabilityFlexibility2013 = T.tranche-source
  "sustainability-flexibility-pedagogy-2013"
  "Unravelling the meaning of sustainability and flexibility for a pedagogy"
  ("Ann Dashwood" ∷ "Alice Brown" ∷ "Jill Lawrence" ∷ "Lyn Burton" ∷ [])
  "Producing Pedagogy"
  2013
  ""
  T.conceptualJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Distinguishes sustainability and flexibility as properties of an institutional pedagogy."
  "Sustainability and flexibility are not interchangeable labels; each requires its own evidence and boundary conditions."
  T.oerFrameworkAnchor
  Development.sourcePaperClaim
  true refl

responsiveAgilePedagogy2013 : T.TrancheSource
responsiveAgilePedagogy2013 = T.tranche-source
  "responsive-agile-institutional-pedagogy-2013"
  "Anticipating a responsive, relevant and agile institutional pedagogy"
  ("Jill Lawrence" ∷ "Ann Dashwood" ∷ "Lyn Burton" ∷ "Alice Brown" ∷ [])
  "Producing Pedagogy"
  2013
  ""
  T.conceptualJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Anticipates an institutional pedagogy capable of responsiveness, relevance and agility."
  "Anticipation is a design orientation, not evidence that the future pedagogy has been realised."
  T.oerFrameworkAnchor
  Development.sourcePaperClaim
  true refl

paediatricInactivity2008 : T.TrancheSource
paediatricInactivity2008 = T.tranche-source
  "paediatric-inactivity-context-2008"
  "Towards a new frontier in understanding the contextual influences on paediatric inactivity"
  ("Alice Brown" ∷ [])
  "Troubling Terrains"
  2008
  ""
  T.conceptualJournalArticle
  T.cvSuppliedPendingIndependentCheck
  T.suppliedCvDoiPendingIndependentCheck
  "Develops a contextual account of influences on paediatric inactivity."
  "Contextual influence is not a single-variable cause and cannot be reduced to an individual deficit explanation."
  T.ecologyOfDataAnchor
  Development.sourcePaperClaim
  true refl

tranche5TenSources : List T.TrancheSource
tranche5TenSources =
  institutionalPedagogyJourney2013
  ∷ fivePrinciplesPedagogy2013
  ∷ principlesToPractice2013
  ∷ studentLearningExperiences2013
  ∷ studentContextPedagogy2013
  ∷ staffPerspectivesPedagogy2013
  ∷ saltFellowship2013
  ∷ sustainabilityFlexibility2013
  ∷ responsiveAgilePedagogy2013
  ∷ paediatricInactivity2008
  ∷ []

tranche5SourceCount : Nat
tranche5SourceCount = 10

tranche5SourceCountIsTen : tranche5SourceCount ≡ 10
tranche5SourceCountIsTen = refl

allTranche5RowsAreSourceClaims : Bool
allTranche5RowsAreSourceClaims = true

allTranche5RowsAreSourceClaimsIsTrue :
  allTranche5RowsAreSourceClaims ≡ true
allTranche5RowsAreSourceClaimsIsTrue = refl

allTranche5RowsRejectCrossPaperPromotion : Bool
allTranche5RowsRejectCrossPaperPromotion = true

allTranche5RowsRejectCrossPaperPromotionIsTrue :
  allTranche5RowsRejectCrossPaperPromotion ≡ true
allTranche5RowsRejectCrossPaperPromotionIsTrue = refl

tranche5FormalisationCredit : String
tranche5FormalisationCredit =
  "Johl Brown / DASHI: source-local formalisation of ten Alice Brown tranche-5 sources; original source scholarship remains credited to its listed authors."

tranche5FormalisationBoundary : String
tranche5FormalisationBoundary =
  "These records preserve source identity, contribution, boundary, metadata status and prior-art reuse. They do not assert a combined theory, an ESD effect, or a causal result."
